import MoulinHelped.Sealed.OnBytes.ChosenMoves.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Statement
/-! # Helped Moulin with resharing: a run on bytes that makes a key, moves it and signs in four rounds

A network sends fixed strings of bytes to six honest machines at one table of H, Hash, XOF and PRF. Three of them make a key and hand it to the other three, which pass the tag test of the move and store it. The new
committee then prepares a plain batch on the moved shares, ends it with the deposit, and signs an approved message in four rounds. The signature is formed from the bytes that the new parties send in rounds 1 and 4. It is valid
on the approved message, and on a message that nobody approved it wins the game, since H is constant. The run holds whatever tag the spare table gives.

Limits. The witness is one path of the game, with no corrupt machine, so no key is chosen. Each committee has T = N = 3 and f = 1, so each party deals and signs, and the batch has no helper. The other spare values are chosen. The matrix A,
the nonce, the tags and the MAC keys of the batch are 0, so the signature needs no share and a false value would pass the verdict. All dealt values of the move are 0, so its coin is 0 and its tag test reads no block and no tag. The replies are fixed strings, which the claim does not tie to the words sent, and that four rounds ran is a fact of the proof.
No packed batch, six-round phase, handed tag, End or last reply of a key run occurs, and the set-up meets `Fits` at no count that the bounds ask. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.Keys.Making (finish)
open Moulin.Proof.Box (Ora)
variable {G : Setup}

/-- The bytes of the signers in rounds 1 and 4, which differ from the zeros of a failed verdict, give σ. All holders sign, so the deposit has no term. -/
def Yielded {W : Wire G} (g : (z : Ora) → z.Ans) (w : Log (layered W)) (t : Task G) (key : KeyInfo) (msg : Bytes) (rid : Dig) (σ : Sig) : Prop := t.signers.Nonempty ∧ t.signers = t.holders ∧
  ∃ w₁ w₄, (∀ i ∈ t.signers, Signing.Spoke w i t rid 19 (w₁ i) ∧ Signing.Spoke w i t rid 22 (w₄ i) ∧ w₄ i ≠ List.replicate 7040 0) ∧ fixed g (finish t key msg (fun _ => []) w₁ w₄) = .pure (some σ)
/-- Among six machines in two committees of three, each takes steps 0 to 4 of a move of a stored key (a step that drops would count), no key generation runs at the new committee, and this committee signs an approved message,
within the budget, the caps and the trust of new parties. -/
def SignsAfterMove : Prop := ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (g : _) (f : _) (e : _) (l : _) (key : KeyInfo) (ρ : ℕ) (rid rid' : Dig) (msg : Bytes) (σ : Sig),
  G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧ Even K ∧ T.Codes G ∧ ρ ≠ key.committee ∧ G.n = 6 ∧ #(G.members key.committee) = 3 ∧ #(G.members ρ) = 3 ∧
  ∀ m, ∃ y ∈ (fixed (Signing.tableAt g f e m) ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => Signing.telling K l)).support,
    let c := RealKem.plain (asRead y.2); let key' : KeyInfo := { key with runNo := code rid, committee := ρ }
    (∀ i, ∀ k < 5, ∃ run x z n, .step i run x z n ∈ c.log.events ∧ z.mark = some (.reshare (G.members key.committee) key ρ, rid, k)) ∧ (∀ r, ¬ Ran c.log (.keygen ρ) r) ∧
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ Ran c.log (.reshare (G.members key.committee) key ρ) rid ∧ Stored c.log key' ∧ ¬ RealKem.Twice K (wire K G) (asRead y.2) ∧ ¬ Split y.2 ∧
    Excused c.log key' msg ∧ Yielded g c.log (.batch (G.members ρ) key' ⟨4, 0, 0, {1, 2, 3}⟩) key' msg rid' σ ∧
    fixed g (do KeyOnly.accepts hash 55 (key'.pk (← call (Ora.a key'.rho))) msg σ) = .pure True ∧
    ∃ msg', fixed (Signing.tableAt g f e m) ((forged (key', msg', σ) c).via (oracle (fun _ => []) fun _ => [])) = .pure True
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
