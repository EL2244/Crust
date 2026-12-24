import Model.Lighter.TeSB
/-! Exponential moments of a block. -/
namespace Lighter.Row
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
variable {R : Row} {ν : Sh} {γ : Rat}
theorem mgf_block (h : R.Ok) (h1 : R.p1.Mgf R.L γ) (h2 : R.p2.Mgf R.L γ) (ν : Sh) (e : Nat → Int × Int) :
    R.Ex (fun x => exp (sumTo 32 fun a => ((e a).1 : ℝ) * R.tht (ν false) a x + ((e a).2 : ℝ) * R.tht (ν true) a x))
      ≤ exp (sumTo 32 fun a => R.qf ν a (e a) + ofRat γ * R.ip0 a (R.bv ν (e a)) (R.bv ν (e a)) / 2) :=
  TeS.mgf_block h h1 h2 ν e
theorem mass_le (h : R.Ok) (h1 : R.p1.Mgf R.L γ) (h2 : R.p2.Mgf R.L γ) (ν : Sh) (T : Nat) (c : Nat → ℝ) (hc : ∀ t, 0 ≤ c t) (ex : Nat → Int × Int)
    {u : ℝ} (hu : ∀ a, a < 32 → sumTo T (fun t => c t * exp (R.qf ν a (ex t) + ofRat γ * R.ip0 a (R.bv ν (ex t)) (R.bv ν (ex t)) / 2)) ≤ u) :
    R.Ex (fun x => prodTo 32 fun a => 1 + sumTo T fun t => c t * exp (((ex t).1 : ℝ) * R.tht (ν false) a x + ((ex t).2 : ℝ) * R.tht (ν true) a x))
      ≤ (1 + u) ^ 32 :=
  TeS.mass_le h h1 h2 ν T c hc ex hu
end Lighter.Row
