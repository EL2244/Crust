import Rime.Mldsa87.Masked.Proof.MsisSpec
import Rime.Mldsa87.Proof.Costs.KindSpec
import Rime.Mldsa87.Proof.Costs.Tool
noncomputable section
namespace Rime.Mldsa87.Costs
open Classical Function Shared.Games Common Rime.Mldsa87.Keygen
def KeyOwn : Prop := ∀ G (T : Signer G) C' ld w r (cost : T.Req → ℕ), Keygen.Fit T C' ld w →
  (∀ g a room x l, Law.Calls (fun _ => true) (T.step g a room x l) (cost x)) → ∀ A n, Costs C' ld r cost A n →
  (toDealt T C' ld r).Own Call.isOra (every Dealt.Call.isOra) A (n + 2 * keyWork G)
def MsisFree : Prop := ∀ G (T : Signer G) C' b w (rank : T.Link → ℕ), rank T.empty = 0 →
  (∀ g a room x l, Settles (fun _ => true) room b w (rank l) (T.step g a room x l) (rank ·.2.1) (·.2.2)) →
  Free (MaskedForm.Sess.toMsis T C') Dealt.Call.isOra (every fun _ => true) (b * G.W.qOff + 3 * w * G.W.qC)
end Rime.Mldsa87.Costs
