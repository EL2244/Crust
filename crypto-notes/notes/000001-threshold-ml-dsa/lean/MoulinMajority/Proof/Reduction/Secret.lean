import MoulinMajority.Model.Reduction
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Games Common
def Silent : Prop := ∀ C κ (B : Caller), (∀ i, Leaves (·.forgery = none) (B i)) →
  Shared.Gauss.selfTarget ((toSelfTarget C).run ((keyFree C).run ((oneKey C κ).run B))) = 0
end MoulinMajority.Reduction
