import Rime.Mldsa87.Masked.Proof.Costs.Spec
import Rime.Mldsa87.Proof.Costs.Tool
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Costs
open Classical Function Shared.Games Common Rime.Mldsa87.Keygen Rime.Mldsa87.Costs
def SumsFree : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)),
  Free (Share.toSums C') Dealt.Call.isOra (every Sums.Call.isOra) (W.qOff + 3 * Share.work ρ * W.qC)
def MaskedSettles : Prop := ∀ (ρ : Row) (W : World ρ.n) g a room (x : Masked.Req ρ W) l,
  Law.Calls (fun _ => true) (Masked.step g a room x l) (cost x) ∧
  Settles (fun _ => true) room 1 (Share.work ρ) (rankOf l.other) (Masked.step g a room x l) (rankOf ·.2.1.other) (·.2.2) ∧
  Settles (fun | .own _ | .pair .. => true | _ => false) room 0 (Share.work ρ) (rankOf l.other) (Masked.step g a room x l)
    (rankOf ·.2.1.other) (·.2.2)
def BoxFree : Prop :=
  (∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)), Free (Core.Many.toIdeal C') Sums.Call.isOra (every Core.Call.isOra) 0) ∧
  ∀ F : Core.Frame, (∀ w, Free (Core.toKey F w) Core.Call.isOra (every fun _ => false) (9 * ((F.tries + 1) * F.na) + 16)) ∧
    Free (Core.toSis F) Core.Call.isOra (every fun _ => true) (16 * ((F.tries + 1) * F.na) + 16)
end Rime.Mldsa87.MaskedForm.Costs
