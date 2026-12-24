import Model.Lighter.TeLD
/-! The law of the test. -/
namespace Lighter.Row
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
variable {R : Row} {Ku Kl : Rat}
theorem acc'_eq (R : Row) (s : Nat → Int) (c : Nat → NP Int × NP Int) (a : Nat) (j : Bool) (v : Nat × Nat) (x : XI) :
    R.acc' s c a j v x = R.accT (R.tj s c a false x) (R.tj s c a true x) j v := TeL.pr_noise R _ j
theorem acc_range (R : Row) (s : Nat → Int) (c : Nat → NP Int × NP Int) (a : Nat) (v : Nat × Nat) (x : XI) :
    (0 ≤ R.acc s c a false v x ∧ 0 ≤ R.acc s c a true v x ∧ R.acc s c a false v x + R.acc s c a true v x ≤ 1) ∧
    0 ≤ R.acc' s c a false v x ∧ 0 ≤ R.acc' s c a true v x ∧ R.acc' s c a false v x + R.acc' s c a true v x ≤ 1 := ⟨TeL.pr_range _ _, TeL.pr_range _ _⟩
theorem acc_same (h : R.Ok) (s : Nat → Int) (c : Nat → NP Int × NP Int) {a : Nat} (j : Bool) {v : Nat × Nat} {x : XI} (hv : In2 v)
    (ho : R.okT s c a x) : R.acc s c a j v x = R.acc' s c a j v x := TeL.acc_same h s c j hv ho
theorem accT_up (h : R.Ok) (hT : R.Tail Ku Kl) (t t' : Int) (j : Bool) (v : Nat × Nat) :
    R.accT t t' j v ≤ ofRat Ku * R.pw (((if j then t' else t) - R.wlo - R.off (sd j v) : Int) : ℝ) := TeL.accT_up hT t t' j v
theorem defi_le (h : R.Ok) (hT : R.Tail Ku Kl) (hK : 0 ≤ Kl ∧ 0 ≤ Ku) {k1 k2 k3 : Nat} (h1 : 2 ≤ k1) (h3 : 1 ≤ k3) (t t' : Int) {v : Nat × Nat} (hv : In2 v) :
    R.defi Kl t t' v ≤ 2 * R.p12 t t' v + R.sing Ku Kl k1 k2 k3 t + R.sing Ku Kl k1 k2 k3 t' := TeL.defi_le h hT hK h1 h3 t t' hv
theorem p12_le (h : R.Ok) (hT : R.Tail Ku Kl) {θ : Nat → Rat} {x : Nat} (hx : 2 ≤ x) (hθ : R.Theta0 θ x) (t t' : Int) (v : Nat × Nat) :
    R.p12 t t' v ≤ R.bino θ x t t' := TeL.p12_le h hT hx hθ t t' v
theorem p12_mean (h : R.Ok) (hT : R.Tail Ku Kl) {θ : Nat → Rat} {x : Nat} (hx : 2 ≤ x) (hθ : R.Theta θ x) (t t' : Int) :
    avg2 (R.p12 t t') ≤ R.bino θ x t t' := TeL.p12_mean h hT hx hθ t t'
end Lighter.Row
