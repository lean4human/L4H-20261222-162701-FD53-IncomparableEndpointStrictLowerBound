import Mathlib
import Target

namespace FD53Bridge

open Function

noncomputable def transport {α β : Type} [PartialOrder α] [PartialOrder β]
    {s : Finset α} {t : Finset β} (e : s ≃o t) (c : Fin s.card ≃o Fin t.card)
    (g : LinExt s) : LinExt t :=
  ⟨e.symm.toEquiv.trans (g.1.trans c.toEquiv),
    fun i j h => c.strictMono (g.2 (e.symm i) (e.symm j) (e.symm.strictMono h))⟩

theorem countCongr {α β : Type} [PartialOrder α] [PartialOrder β]
    {s : Finset α} {t : Finset β} (e : s ≃o t) : numLE s = numLE t := by
  classical
  have hcard : s.card = t.card := by simpa using Fintype.card_congr e.toEquiv
  let c := Fin.castOrderIso hcard
  apply Nat.card_congr
  refine ⟨transport e c, transport e.symm c.symm, ?_, ?_⟩
  · intro g
    apply Subtype.ext
    ext i
    simp [transport]
  · intro g
    apply Subtype.ext
    ext i
    simp [transport]

noncomputable def liftSet {α : Type} (s t : Finset α) : Finset s := by
  classical
  exact Finset.univ.filter (fun i => (i : α) ∈ t)

theorem liftAll {α : Type} (s : Finset α) : liftSet s s = Finset.univ := by
  classical
  ext i
  simp [liftSet]

theorem liftErase {α : Type} [DecidableEq α] (s t : Finset α) (x : s) :
    liftSet s (t.erase (x : α)) = (liftSet s t).erase x := by
  classical
  ext i
  simp only [liftSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  exact and_congr (not_congr (⟨Subtype.ext, congrArg Subtype.val⟩)) Iff.rfl

noncomputable def liftIso {α : Type} [PartialOrder α] {s t : Finset α} (ht : t ⊆ s) :
    t ≃o (liftSet s t : Finset s) := by
  classical
  refine { toEquiv := ⟨fun i => ⟨⟨i, ht i.property⟩, by simp [liftSet, i.property]⟩,
    fun j => ⟨(j.1 : α), (Finset.mem_filter.mp j.property).2⟩,
    fun i => by ext; rfl, fun j => by ext; rfl⟩, map_rel_iff' := ?_ }
  intro i j
  rfl

theorem countPos {α : Type} [PartialOrder α] (s : Finset α) : 0 < numLE s := by
  classical
  let _ : Fintype (LinearExtension s) := inferInstanceAs (Fintype s)
  have hcard : Fintype.card (LinearExtension s) = s.card := by
    change Fintype.card s = s.card
    simp
  let rank := (Fintype.orderIsoFinOfCardEq (LinearExtension s) hcard).symm
  let lift : s ≃ LinearExtension s := Equiv.refl s
  have hm : StrictMono (toLinearExtension : s →o LinearExtension s) :=
    toLinearExtension.monotone.strictMono_of_injective lift.injective
  exact Nat.card_pos_iff.mpr ⟨⟨⟨lift.trans rank.toEquiv, fun i j h =>
    rank.strictMono (hm h)⟩⟩, by unfold LinExt; infer_instance⟩

/-- The remaining premise is the strict numerator inequality for an entire finite carrier.
This lemma transports it to the frozen statement on a finite subset of any partial order. -/
theorem target_of_finite
    (finiteStrict : ∀ (β : Type) [Fintype β] [DecidableEq β] [PartialOrder β] (x y : β),
      x ≠ y → (∀ z : β, ¬ z < x) → (∀ z : β, ¬ y < z) → Incomp x y →
      (Fintype.card β : ℝ) / (2 * ((Fintype.card β : ℝ) - 1)) *
          ((numLE (Finset.univ.erase x) : ℝ) * numLE (Finset.univ.erase y)) <
        (numLE (Finset.univ : Finset β) : ℝ) * numLE (sQ Finset.univ x y)) :
    (∀ (α : Type) [DecidableEq α] [PartialOrder α] (s : Finset α) (x y : α),
      Endpoints s x y → Incomp x y →
      R s x y > (s.card : ℝ) / (2 * ((s.card : ℝ) - 1)) ∧ r s x y > 1 / 2) := by
  classical
  intro α _ _ s x y ⟨hx, hy, hxy, hmin, hmax⟩ hinc
  let sx : s := ⟨x, hx⟩
  let sy : s := ⟨y, hy⟩
  have hn : 2 ≤ s.card := by
    rw [← Finset.card_pair hxy]
    apply Finset.card_le_card
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · obtain rfl := Finset.mem_singleton.mp hz
      exact hy
  have hxpos : (0 : ℝ) < numLE (s.erase x) := by exact_mod_cast countPos (s.erase x)
  have hypos : (0 : ℝ) < numLE (s.erase y) := by exact_mod_cast countPos (s.erase y)
  have hstrict := finiteStrict s sx sy (fun h => hxy (congrArg Subtype.val h))
    (fun z => hmin z z.property) (fun z => hmax z z.property) hinc
  have he := countCongr (liftIso (Finset.Subset.refl s))
  rw [liftAll] at he
  have hex := countCongr (liftIso (Finset.erase_subset x s))
  have hey := countCongr (liftIso (Finset.erase_subset y s))
  change numLE (s.erase (sx : α)) = _ at hex
  change numLE (s.erase (sy : α)) = _ at hey
  rw [liftErase s s sx, liftAll] at hex
  rw [liftErase s s sy, liftAll] at hey
  have hexy := countCongr (liftIso ((Finset.erase_subset y (s.erase x)).trans
    (Finset.erase_subset x s)))
  change numLE (sQ s x y) = numLE (liftSet s ((s.erase (sx : α)).erase (sy : α))) at hexy
  rw [liftErase s (s.erase x) sy, liftErase s s sx, liftAll] at hexy
  have htwo : numLE (sQ s x y) = numLE (sQ Finset.univ sx sy) := hexy
  rw [← he, ← hex, ← hey, ← htwo, Fintype.card_coe] at hstrict
  have hR : (s.card : ℝ) / (2 * ((s.card : ℝ) - 1)) < R s x y :=
    (lt_div_iff₀ (mul_pos hxpos hypos)).mpr hstrict
  have hnR : (2 : ℝ) ≤ s.card := by exact_mod_cast hn
  have hp : 0 < (s.card : ℝ) - 1 := by linarith
  have hpos : (0 : ℝ) < s.card := by linarith
  refine ⟨hR, ?_⟩
  unfold r
  have hlt := mul_lt_mul_of_pos_left hR (div_pos hp hpos)
  convert hlt using 1
  field_simp

end FD53Bridge
