import Sylvanite.Spec.Lemmas.Math.Ring.Params
import Sylvanite.Spec.Lemmas.Math.Privacy.Embed
import Sylvanite.Spec.Math.Privacy.Tail
import Sylvanite.Spec.Games
/-! # The key condition (K1*) under which privacy of one attempt is stated -/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Matrix Params Math.Projection

/-- Condition (K1*): l2 bounds on the three groups of the key witness, and bounds at every
embedding on t (P_r; P_u) and on t² P_v. -/
def K1s {P : Params} (F0 F1 F2 σ₁ σv : ℝ) (w : P.PkWit) : Prop :=
  ∑ i, ∑ c, (Neg.nsq (w.Pr i c) : ℝ) + ∑ i, ∑ c, (Neg.nsq (w.Pu i c) : ℝ) ≤ F0 ∧
  ∑ i, ∑ c, (Neg.nsq (w.Pv i c) : ℝ) ≤ F1 ∧
  ∑ b, (Neg.nsq (w.kt b) : ℝ) ≤ F2 ∧
  ∀ (ω : ℂ) (hω : ω ^ P.N = -1),
    ‖Neg.emb ω hω P.tz‖ ^ 2 * (∑ i, ∑ c, ‖Neg.emb ω hω (w.Pr i c)‖ ^ 2
      + ∑ i, ∑ c, ‖Neg.emb ω hω (w.Pu i c)‖ ^ 2) ≤ σ₁ ^ 2 ∧
    ‖Neg.emb ω hω P.tz‖ ^ 2 * √(∑ i, ∑ c, ‖Neg.emb ω hω (w.Pv i c)‖ ^ 2) ≤ σv

end Sylvanite.Privacy
