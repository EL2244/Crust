import Sylvanite.Proof.Math.Privacy.Defs
import Sylvanite.Spec.Protocol
import Sylvanite.Spec.Lemmas.Math.Sampler.Bin1
import Sylvanite.Proof.Math.Sampler.Basic
/-! The events whose probabilities make up the success rate of an attempt. -/
open ENNReal Matrix
namespace Sylvanite.Live
open Params Privacy

/-- `‖ξ‖² ≤ X₀` and `‖ŵ‖² ≤ X₁`: the client's relation with other bounds. -/
def Norms {P : Params} (w : P.ClWit) (K : P.FullKey) (h : Fin P.e → P.F) (c : P.Ct)
    (X₀ X₁ : ℕ) : Prop :=
  nsqq w.r + nsqq (w.e K c) + nsqq w.β + nsqq (fun γ i => (P.L : P.Rq) * w.β γ i)
    + nsqq (w.e' h) ≤ X₀ ∧ nsqq (w.wh K c) ≤ X₁

/-- Under every key and for every admissible tag value, the secrets of a Blind attempt exist (no `γ_j` is zero)
and have these norms, except with probability `ε`. -/
def NormsWhp (S : Suite) (X₀ X₁ : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ (K : S.P.FullKey) h xs, (∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) →
    Pr (S.encCoins h xs) (fun o => ∀ c, o = some c → ¬ Norms c.wit K h (c.ct K) X₀ X₁) ≤ ε

/-- For every `s` with `‖s‖² ≤ X`, the integer vector `z = R s + y` (`R` a `Bin_1` matrix, `y` Gaussian of width
`σ`) has an entry of size at least `2^(zb-1)` or squared norm above `T` with probability at most `φ`. -/
def ZBound (J : ℕ) (σ : ℝ) (X T zb : ℕ) (φ : ℝ≥0∞) : Prop :=
  ∀ (c : ℕ) (s : Fin c → ℤ), ∑ j, s j ^ 2 ≤ X →
    Pr ((binMat Sampler.pairDiff (Fin J) (Fin c)).bind fun R =>
        (dGaussVec (fun _ => σ) 0).map fun y => R *ᵥ s + y)
      (fun z => (∃ i, 2 ^ (zb - 1) ≤ |z i|) ∨ (T : ℤ) < ∑ i, z i ^ 2) ≤ φ

end Sylvanite.Live
