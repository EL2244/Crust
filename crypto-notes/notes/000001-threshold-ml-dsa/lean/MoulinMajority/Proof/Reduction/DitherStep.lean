import Moulin.Proof.Chain.DitherStep
import MoulinMajority.Model.IdealSigner
noncomputable section
namespace MoulinMajority.Reduction.Dither
open Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Chain.Dither MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function Shared.Games Common
open scoped ENNReal

abbrev Code := (u : Use) → Attempts × Cover → P (Option (u.Value × Attempts × Cover))
def ans (code : Code) (g : Bytes → Out) (u : Use) : Ans u.Value := fun x =>
  (fixed g (code u x)).map fun | some y => (some y.1, y.2) | none => (none, x)

end MoulinMajority.Reduction.Dither
