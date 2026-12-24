import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Up.Ground
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Sign (Engine Top Caps)
open scoped ENNReal

theorem avg_pair {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (F : α × β → ℝ≥0∞) :
    avg (unif (α × β)) F = avg (unif α) fun a => avg (unif β) fun b => F (a, b) := by
  simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.sum_prod_type, mul_sum, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_assoc]
end Graupel.Proof.Up.Ground
