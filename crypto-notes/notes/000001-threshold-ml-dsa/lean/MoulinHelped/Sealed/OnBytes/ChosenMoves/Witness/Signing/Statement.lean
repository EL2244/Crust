import MoulinHelped.Sealed.OnBytes.ChosenMoves.Game
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Claims
import MoulinHelped.Sealed.OnBytes.Keys.Witness.SignsStatement
import MoulinHelped.Sealed.OnBytes.Keys.Witness.TestStatement
/-! # Helped Moulin with chosen keys: a run on bytes that makes a key and signs in four rounds

The runs of `Keys/Witness`, in the game where each start brings the bytes of its committees. A network sends fixed strings of bytes to three honest machines at one table of H, Hash, XOF and PRF. They make a key at 2 of 3 through
the tag test, prepare a plain batch for two signers and a helper with the deposit, and sign an approved message in four rounds. The signature is formed from the bytes that the signers send in rounds 1 and 4 and from the helper's term. It is valid on the approved
message, and on a message that nobody approved it wins the game, since H is constant. The runs hold whatever tag the spare table gives. The control changes the list that opens the value of the tag test, and then no share is stored.

Limits. Each witness is one path of the game, with no resharing and no corrupt machine, so no key is chosen. The other spare values are chosen and agree with Hash at the hashes. The matrix A, the public key, the nonce, the tags, the MAC
keys and the products of the batch are 0, the helper's term is its pad alone, so the signature needs no signer, a false value would pass the verdict, and the claim rests on its condition that each signer sends its last message. The replies are fixed strings, which
the claims do not tie to the words sent. Steps 19 and 22 of a signer are tied neither to one phase, nor to its kind, nor to the message, so that four rounds ran is a fact of the proof. The committee has N = 2 f + 1 members, so each party deals, and no claim tests the sign of the late pad. Pair keys are 0, pads do not depend on the key, and all contexts of the batch are one value. The control says some end and does not state that tags and hashes of a changed list are 0, so that the tag test is what refuses is a fact of the proof. It does not start from a false tag in a share. No packed batch, six-round
phase, handed tag, End, fork or last reply of key generation occurs. The set-up meets `Fits` at 2^128 calls and 2^59 - 3 steps. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinHelped.Sessions (Mac types holding)
open MoulinHelped.Sealed.OnBytes.Keys.Making (finish tested Off)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (K : MoulinHelped.Kem)

/-- The network sends the bids of the list in order. -/
def sending : List (Party G × Bid) → Prog (Threshold.Move (onBytes K G)) Threshold.Move.Reply Unit
  | [] => .ret ()
  | x :: l => .ask (.step x.1 0 (.inr x.2)) fun _ => sending l
/-- The same for commands and bids. -/
def telling : List (Party G × (Command (types G Unit) ⊕ Bid)) → Prog (Threshold.Move (onBytes K G)) Threshold.Move.Reply Unit
  | [] => .ret ()
  | x :: l => .ask (.step x.1 0 x.2) fun _ => telling l
/-- The tables g and f, and spare tables that give the tag m on each echo, the values e at the other points with numbers and 0 at the further points. -/
def tableAt (g : (z : Ora) → z.Ans) (f : (x : Fun) → x.Ans) (e : (x : Spot G) → x.Ans) (m : Mac) : (z : Octet G) → Octet.Ans G z
  | .inl z => g z
  | .inr (.inl x) => f x
  | .inr (.inr (.inl (.keyed _ (.echo ..)))) => m
  | .inr (.inr (.inl x)) => e x
  | .inr (.inr (.inr x)) => cutMore x 0
/-- Party i said the bytes y in its step number n under the identifier rid. -/
def Spoke {W : Wire G} (w : Log (layered W)) (i : Party G) (t : Task G) (rid : Dig) (n : ℕ) (y : Bytes) : Prop :=
  ∃ run x z l, .step i run x z l ∈ w.events ∧ z.mark = some (t, rid, n) ∧ z.word = .octets y
/-- The helper has sealed a term of 64,428 bytes, and this term and the bytes of the signers in rounds 1 and 4 give σ. -/
def Yields {W : Wire G} (g : (z : Ora) → z.Ans) (w : Log (layered W)) (t : Task G) (key : KeyInfo) (msg : Bytes) (rid : Dig) (σ : Sig) : Prop :=
  (t.holders \ t.signers).Nonempty ∧ ∃ d w₁ w₄, (∀ i ∈ t.holders \ t.signers, Spoke w i t rid 18 (d i) ∧ (d i).length = 272 + 64428) ∧
  (∀ i ∈ t.signers, Spoke w i t rid 19 (w₁ i) ∧ Spoke w i t rid 22 (w₄ i) ∧ w₄ i ≠ List.replicate 7040 0) ∧ fixed g (finish t key msg d w₁ w₄) = .pure (some σ)
/-- The machines make a key at 2 of 3, prepare a batch and sign an approved message. No machine makes one ciphertext with two secrets or reads two values under one name. -/
def Signs : Prop := ∃ (G : Setup) (K : MoulinHelped.Kem) (g : _) (f : _) (e : _) (l : _) (key : KeyInfo) (msg : Bytes) (rid : Dig) (σ : Sig), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  G.members key.committee = univ ∧ G.n = 3 ∧ G.threshold key.committee = 2 ∧ Fits G (2 ^ 128 + 5 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧
  ∀ m, ∃ y ∈ (fixed (tableAt g f e m) ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => telling K l)).support,
    let c := RealKem.plain (asRead y.2)
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ ¬ RealKem.Twice K (wire K G) (asRead y.2) ∧ ¬ Split y.2 ∧ Excused c.log key msg ∧
    Yields g c.log (.batch univ key ⟨4, 0, 0, {1, 2}⟩) key msg rid σ ∧
    fixed g (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True ∧
    ∃ msg', fixed (tableAt g f e m) ((forged (key, msg', σ) c).via (oracle (fun _ => []) fun _ => [])) = .pure True
/-- The chance of the goal on bytes is above 0, with no credit for a ciphertext with two secrets or for two values under one name. All machines are honest, H is constant on the path, and the key is 0. -/
def Won : Prop := ∃ (G : Setup) (K : MoulinHelped.Kem) (A : Threshold.Adversary (onBytes K G) Claim), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  Fits G (2 ^ 128 + 5 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧
  0 < (Model.static fun c => c.T - 1 : Model (onBytes K G)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => (forged a (RealKem.plain (asRead g))).via (oracle (fun _ => []) fun _ => [])) A
/-- What the goal excuses is trivial at level 4 of the shared game, counted at approval, for some stored sharing with this public key. The tie is to `Trivial` alone, since steps of this scheme note no births. -/
def ExcusedIsTrivial : Prop := ∀ (G : Setup) (W : Wire G) (w : Log (layered W)) key msg, (∀ j, w.Corrupt j ↔ j ∈ G.corrupt) → Excused w key msg →
  ∃ k, Stored w k ∧ (k.rho, k.t) = (key.rho, key.t) ∧ (model W).Trivial w w.Approved false (holding G Unit (formOf W).level [k] k) msg 4
/-- After thirty replies, the list of the run gives a stored share, and a list that keeps the entry of the machine and lies on a line whose value at 0 is not 0 gives none. -/
def NeedsTest : Prop := ∃ (G : Setup) (K : MoulinHelped.Kem) (g : _) (f : _) (e : _) (l : List (Party G × Bid)) (v : Party G → Vals) (c : Config (onBytes K G)),
  G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ c.log.events = [] ∧ ∀ m i, let o := tableAt g f e m
    let ends (u : Party G → Vals) := (fixed o ((sending K (l ++ [(i, .feed 0 (.reply (tested u)))])).serve (Model.static fun c => c.T - 1 : Model (onBytes K G)).answer c)).support
    (c.log.pub, c.state, c.shared) ∈ (fixed o (onBytes K G).setup).support ∧ (∃ y ∈ ends v, (y.2.state i).1.1.2.named ≠ []) ∧
    (∀ u, u i = v i → Off u → ∃ y ∈ ends u, (y.2.state i).1.1.2.named = []) ∧ ∃ u, u i = v i ∧ Off u
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
