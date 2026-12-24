import Rime.Proof.Costs.Spec
import Rime.Proof.Costs.Tool
noncomputable section
namespace Rime.Costs
open Classical Function Shared.Games Common Rime.Keygen
def KeyOwn : Prop := ∀ G (T : Signer G) C' ld w r (cost : T.Req → ℕ), Keygen.Fit T C' ld w →
  (∀ g a room x l, Law.Calls (fun _ => true) (T.step g a room x l) (cost x)) → ∀ A n, Costs C' ld r cost A n →
  (toDealt T C' ld r).Own Call.isOra (every Dealt.Call.isOra) A (n + 2 * keyed G)
def TriesFree : Prop := ∀ (ℓ : Line) (W : World ℓ.n) (C' : PieceSet (Open.setting ℓ W)),
  Free (Sess.toTries C') Dealt.Call.isOra (every Tries.Call.isOra) (W.qOff + 3 * Sess.work ℓ * W.qC) ∧
  Free (Lists.toTriesLate C') Dealt.Call.isOra (every Tries.Call.isOra) (W.qOff + 3 * (3 * Sess.work ℓ) * W.qC)
def SumsFree : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)),
  Free (Share.toSums C') Dealt.Call.isOra (every Sums.Call.isOra) (W.qOff + 3 * Share.work ρ * W.qC)
def OpenSettles : Prop := ∀ (ℓ : Line) (W : World ℓ.n) g a room (x : Open.Req ℓ W) l,
  Law.Calls (fun _ => true) (Open.step g a room x l) (costOpen x) ∧
  Settles (fun _ => true) room (2 * ℓ.K + 11) (Sess.work ℓ) (rankOf l.other) (Open.step g a room x l) (rankOf ·.2.1.other) (·.2.2) ∧
  Settles (fun | .own _ | .pair .. => true | _ => false) room 1 (Sess.work ℓ) (rankOf l.other) (Open.step g a room x l)
    (rankOf ·.2.1.other) (·.2.2)
def MaskedSettles : Prop := ∀ (ρ : Row) (W : World ρ.n) g a room (x : Masked.Req ρ W) l,
  Law.Calls (fun _ => true) (Masked.step g a room x l) (costMasked x) ∧
  Settles (fun _ => true) room 1 (Share.work ρ) (rankOf l.other) (Masked.step g a room x l) (rankOf ·.2.1.other) (·.2.2) ∧
  Settles (fun | .own _ | .pair .. => true | _ => false) room 0 (Share.work ρ) (rankOf l.other) (Masked.step g a room x l)
    (rankOf ·.2.1.other) (·.2.2)
def MsisFree : Prop := ∀ G (T : Signer G) C' b w (rank : T.Link → ℕ), rank T.empty = 0 →
  (∀ g a room x l, Settles (fun _ => true) room b w (rank l) (T.step g a room x l) (rank ·.2.1) (·.2.2)) →
  Free (Sess.toMsis T C') Dealt.Call.isOra (every fun _ => true) (b * G.W.qOff + 3 * w * G.W.qC)
def BoxFree : Prop :=
  (∀ (ℓ : Line) (W : World ℓ.n) mark, Free (Core.Single.toIdeal ℓ W mark) Tries.Call.isOra (every Core.Call.isOra) 0) ∧
  (∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)), Free (Core.Many.toIdeal C') Sums.Call.isOra (every Core.Call.isOra) 0) ∧
  ∀ F : Core.Frame, (∀ w, Free (Core.toKey F w) Core.Call.isOra (every fun _ => false) (9 * ((F.tries + 1) * F.na) + 16)) ∧
    Free (Core.toSis F) Core.Call.isOra (every fun _ => true) (16 * ((F.tries + 1) * F.na) + 16)
end Rime.Costs
