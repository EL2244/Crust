import Sponge.Law
import Signer.JoinBase
/-! The value of a run under an oracle function, and the growth of the term. -/
namespace MlDsa.Sponge
open Skel Skel.Q Skel.Dist
variable {α : Type}
theorem run_pv (O : XQ → Problems.Y) (g : α → Rat) (P : Orc α) :
    (P.run (fun (_ : Unit) q => .pure (O q, ())) ()).E (fun r => g r.1) = pv O g P := by
  induction P with
  | ret a => simp [Prog.run, pv]
  | ask q k ih => simp only [Prog.run, E_bind, E_pure, ih, pv]
  | coin d k ih => simp only [Prog.run, E_bind, ih, pv]
theorem term_mono {a b : Nat} (h : a ≤ b) : term a ≤ term b := by
  have e : ∀ n : Nat, term n = ((n + 1 : Nat) : Rat) * (2 ^ 254 : Rat)⁻¹ + (((n + 1) * (n + 1) : Nat) : Rat) * (2 ^ 509 : Rat)⁻¹ := fun n => by
    simp only [term, Rat.div_def, Rat.natCast_mul, Rat.natCast_add, Rat.pow_succ _ 1, Rat.pow_one]; rfl
  rw [e, e]
  exact Rat.le_trans (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by omega)) (by decide +kernel)))
    (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.mul_le_mul (by omega) (by omega)))
      (by decide +kernel)))
end MlDsa.Sponge
