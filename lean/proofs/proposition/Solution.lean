import Target
import FD53Bridge
import CP.Equality

/-- Vignali's inequality and equality characterization imply the strict bound on the
frozen target, after transporting the finite subset to its own finite carrier. -/
theorem wishpool_solution : wishpool_target_prop := by
  apply FD53Bridge.target_of_finite
  intro β _ _ _ x y hxy hmin hmax hinc
  have hle := CP.chan_pak_8_1_unconditional hxy hmin hmax
  have hne := fun h => hinc.1 ((CP.chan_pak_8_1_eq_iff hxy hmin hmax).mp h).1.le
  exact lt_of_le_of_ne hle hne
