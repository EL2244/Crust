import Graupel.Keygen.Program.Statement.Gives
import Graupel.Keygen.Program.Proof.Blocks
/-! # The numbers of the values in the long row -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
open Common Whole

theorem place_lt (p : Place) : p.no < 222784 := by cases p <;> rw [Place.no] <;> omega
theorem bare_lt (x : Bare) : x.no < 34188 := by
  rcases x with i | i | i | d | i <;> simp only [Bare.no] <;> first | omega | (have := digit_lt d; omega)
theorem bare_inj : Function.Injective Bare.no := by
  rintro (i | i | i | i | i) (j | j | j | j | j) e <;> simp only [Bare.no] at e
  all_goals first | omega | exact congrArg _ (Fin.ext (by omega)) | (have := digit_lt i; omega) | (have := digit_lt j; omega) | skip
  exact congrArg _ (block_inj _ target_inj (by dsimp only; omega))
end Graupel.Keygen.Program
