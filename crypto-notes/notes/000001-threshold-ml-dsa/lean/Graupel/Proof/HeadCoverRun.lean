import Graupel.Proof.HeadCoverGrid
open Graupel.Rejection
namespace Graupel.Proof.Head.Cov
open Real
theorem run_near : run rowsA rowsB 5418 4 3 = true := by decide +kernel
theorem run_one : run rowsA rowsB 2196 7 340 = true := by decide +kernel
theorem run_two : run rowsA rowsB 2196 347 340 = true := by decide +kernel
theorem run_three : run rowsA rowsB 2196 687 339 = true := by decide +kernel

theorem grid_far (j : ℕ) (h1 : 7 ≤ j) (h2 : j ≤ 1025) : |unitTransform (π * j / 1024)| ≤ 2196 / 10000 := by
  refine okAt_sound (num := 2196) ?_
  rcases lt_or_ge j 347 with a | a
  · exact run_sound run_one j h1 a
  rcases lt_or_ge j 687 with b | b
  · exact run_sound run_two j a b
  · exact run_sound run_three j b (by omega)
theorem grid_near (j : ℕ) (h1 : 4 ≤ j) (h2 : j ≤ 1025) : |unitTransform (π * j / 1024)| ≤ 5418 / 10000 := by
  rcases lt_or_ge j 7 with a | a
  · exact okAt_sound (num := 5418) (run_sound run_near j h1 a)
  · exact (grid_far j a h2).trans (by norm_num)
end Graupel.Proof.Head.Cov
