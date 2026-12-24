import Sylvanite.Spec.Lemmas.Math.Protocol.Bytes.FactsCorrect
/-! The condition that what a tape yields is something the suite's samplers and provers can yield. -/
namespace Sylvanite
open Params _root_.Sylvanite.Comp Suite

namespace Seeding
variable {S : Suite} (Z : Seeding S)

/-- What a tape yields is something that the suite's samplers and provers can yield. -/
structure Supported : Prop where
  enc : ∀ h xs t c, Z.enc h xs t = some c → some c ∈ (S.encCoins h xs).support
  cl : ∀ H st K w m r π, (Z.proveCl st K w m r).val H = some (some π) →
    some π ∈ ((S.cl.prove st K w m).eval H).support
  pk : ∀ H st A w m r π, (Z.provePk st A w m r).val H = some (some π) →
    some π ∈ ((S.pk.prove st A w m).eval H).support

end Seeding

end Sylvanite
