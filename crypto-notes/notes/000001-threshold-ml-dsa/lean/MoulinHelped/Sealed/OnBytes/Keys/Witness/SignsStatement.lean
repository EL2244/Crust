import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresStatement
import MoulinHelped.Model.Correct
/-! # Helped Moulin: a run on bytes that makes a key and signs in four rounds

After the task and the 31 replies of key generation, the network of `Witness/StoresStatement` goes on with a plain batch for two signers and a helper, the deposit, an approval and a phase of four rounds. The helper seals its term. The signature is formed from the
bytes that the signers send in rounds 1 and 4 and from the helper's term, which is its pad alone and is read in clear, since the streams under seals are 0. Their last messages differ from the zeros of a failed verdict. The signature is valid on the approved message, and on a message that nobody approved it wins the game, since H is
constant. The run holds whatever tag the spare table gives. In the run of the proof the batch has an identifier of its own and its contexts differ from the identifier of the key generation, which the claim does not state.

Limits. The witness is one path of the game. The other spare values are chosen and agree with Hash at the hashes, so the claim does not show that contexts come from Hash. No machine is corrupt, and the matrix A, the public key, the
nonce, the tags, the MAC keys and the products of the batch are 0. So the signature needs no signer, a false value would pass the verdict, and the claim rests on its condition that each signer sends its last message. The replies are fixed
strings, which the claim does not tie to the words sent, and it ties steps 19 and 22 of a signer neither to one phase, nor to its kind, nor to the message, so that four rounds ran is a fact of the proof. The committee has N = 2 f + 1 members, so each party deals. The helper approves too, and refuses the request. No claim tests the sign of the late pad. All contexts of the batch are one value. Pair keys, ciphertexts and wide integers are 0 and pads do not depend on the key, which `Witness/ReadsStatement` reads on single steps.
No packed batch, six-round phase, handed tag, End or fork occurs. The set-up meets `Fits` at 2^128 calls and 2^59 - 3 steps, and the run takes at most 171 of them. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinHelped.Sessions (Mac types holding)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (T : Site) (K : MoulinHelped.Kem)

/-- The network sends the commands and bids of the list in order. -/
def telling : List (Party G × (Command (types G Unit) ⊕ Bid)) → Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply Unit
  | [] => .ret ()
  | x :: l => .ask (.step x.1 0 x.2) fun _ => telling l
/-- The signature of the first attempt, from the sums of the bytes of rounds 1 and 4 and the terms in the deposit d, where the public part of the nonce is 0. -/
def finish (t : Task G) (key : KeyInfo) (msg : Bytes) (d w₁ w₄ : Party G → Bytes) : X (Option Sig) := do
  let y := ∑ i ∈ t.signers, unpack [(true, 1536)] (w₁ i)
  let z := ∑ i ∈ t.signers, unpack [(false, 1280)] (w₄ i) + ∑ i ∈ t.holders \ t.signers, cut (1280, 0) (skip (2020, 0) (unpack [(false, 11664), (true, 96)] ((d i).drop 272)))
  let A ← call (Ora.a key.rho); let mu ← digest hash (key.pk A) msg
  let wt := enc' 14 fun k : Fin (6 * 256) => (y k).2
  pure ((← pickOffset t.row hash A mu wt).map fun p =>
    Correct.assemble (key.pk A) wt p ((fun k : Fin (5 * 256) => ((z k).1.val : Fq)) + Correct.offset p.k))
/-- Party i said the bytes y in its step number n under the identifier rid. -/
def Spoke {W : Wire G} (w : Log (layered W)) (i : Party G) (t : Task G) (rid : Dig) (n : ℕ) (y : Bytes) : Prop :=
  ∃ run x z l, .step i run x z l ∈ w.events ∧ z.mark = some (t, rid, n) ∧ z.word = .octets y
/-- The helper has sealed a term of 64,428 bytes, and this term and the bytes of the signers in rounds 1 and 4 give σ. -/
def Yields {W : Wire G} (g : (z : Ora) → z.Ans) (w : Log (layered W)) (t : Task G) (key : KeyInfo) (msg : Bytes) (rid : Dig) (σ : Sig) : Prop :=
  (t.holders \ t.signers).Nonempty ∧ ∃ d w₁ w₄, (∀ i ∈ t.holders \ t.signers, Spoke w i t rid 18 (d i) ∧ (d i).length = 272 + 64428) ∧
  (∀ i ∈ t.signers, Spoke w i t rid 19 (w₁ i) ∧ Spoke w i t rid 22 (w₄ i) ∧ w₄ i ≠ List.replicate 7040 0) ∧ fixed g (finish t key msg d w₁ w₄) = .pure (some σ)
/-- The machines make a key at 2 of 3, prepare a batch and sign an approved message. -/
def Signs : Prop := ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (g : _) (f : _) (e : _) (l : _) (key : KeyInfo) (msg : Bytes) (rid : Dig) (σ : Sig), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  G.members T.home = univ ∧ G.n = 3 ∧ G.threshold T.home = 2 ∧ Fits G (2 ^ 128 + 4 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧ l.length ≤ 171 ∧
  ∀ m, ∃ y ∈ (fixed (tableAt g f e m) ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).play G.corrupt fun _ => telling T K l)).support,
    let c := RealKem.plain (asRead y.2)
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ ¬ RealKem.Twice K T.wire (asRead y.2) ∧ Excused c.log key msg ∧
    Yields g c.log (.batch univ key ⟨4, 0, 0, {1, 2}⟩) key msg rid σ ∧
    fixed g (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True ∧
    ∃ msg', fixed (tableAt g f e m) ((forged (key, msg', σ) c).via (T.oracle (fun _ => []) [])) = .pure True
end MoulinHelped.Sealed.OnBytes.Keys.Making
