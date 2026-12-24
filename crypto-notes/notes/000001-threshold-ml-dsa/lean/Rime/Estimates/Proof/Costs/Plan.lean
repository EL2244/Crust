import Rime.Estimates.Proof.Box.Many
import Rime.Estimates.Proof.Costs.Tool
import Rime.Estimates.Proof.Sessions.Plan
noncomputable section
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Common
def signed {ρ : Row} {W : World ρ.n} : (x : Rest.Dealt.Call (Rest.Masked.signer ρ W)) → x.Reply → ℕ
  | .request _ _ _ (.sign ..), (some _, _) => 8 | _, _ => 0
def SumsRich : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)),
  Rich (Rest.Share.toSums C') Rest.Dealt.Call.isOra (every Rest.Sums.Call.isOra) (fun x r => 2 * signed x r)
    (W.qOff + (3 * Rest.Share.work ρ + 16) * W.qC)
def owes {ρ : Row} {W : World ρ.n} (r s a : ℕ) (l : Masked.Link ρ W) : ℕ := match l.other with
  | none => 0 | some (_, .committed) => r + s + a | some (_, .revealed _) => s + a | some (_, .flagged _) => a
def BoxFree : Prop :=
  (∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)), Free (Rest.Core.Many.toIdeal C') Rest.Sums.Call.isOra (every Rest.Core.Call.isOra) 0) ∧
  ∀ F : Rest.Core.Frame, (∀ w, Free (Rest.Core.toGrid F w) Rest.Core.Call.isOra (every fun _ => false) (9 * ((F.tries + 1) * F.na) + 16)) ∧
    Free (Rest.Core.toSis F) Rest.Core.Call.isOra (every fun _ => true) (16 * ((F.tries + 1) * F.na) + 16)
end Rime.Estimates.Costs
