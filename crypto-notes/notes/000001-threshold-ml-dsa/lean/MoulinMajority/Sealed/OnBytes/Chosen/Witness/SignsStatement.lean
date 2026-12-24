import MoulinMajority.Sealed.OnBytes.Chosen.Witness.StoresStatement
import MoulinMajority.Model.Correct
/-! # A run on bytes that makes a key and signs

The network of `Witness/StoresStatement` goes on with a plain batch, an approval and an online phase. The signature is formed from the bytes that the machines send in
rounds 2 and 6 of the phase. It is valid on the approved message, and on a message that nobody approved it wins the game, since H is constant. The run holds whatever tag the
spare table gives. The streams that no byte string names come from a chosen spare table. The witness is one path of the game. It has no corrupt machine, and its matrix A, its key, its nonce and its tags are 0. So validity reads
little more than the size of the words of round 6. The replies are fixed strings, which the claim does not tie to the words sent, and it does not tie the phase to the message. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Sessions (Mac types holding)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (T : Site) (K : MoulinMajority.Kem)

/-- The network sends the commands and bids of the list in order. -/
def telling : List (Party G × (Command (types G Unit) ⊕ Bid)) → Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply Unit
  | [] => .ret ()
  | x :: l => .ask (.step x.1 0 x.2) fun _ => telling l
/-- As tableAt, with the spare streams s. -/
def tableWith (g : (z : Ora) → z.Ans) (f : (x : Fun) → x.Ans) (s : Party G → Party G → PairStreams) (m : Mac) : (z : Octet G) → Octet.Ans G z
  | .inl (.inr (.inr (.streams _ a b))) => s a b
  | z => tableAt g f m z
/-- The signature of the first attempt from the bytes of rounds 2 and 6, where the public part of the nonce is 0. -/
def finish (t : Task G) (key : KeyInfo) (msg : Bytes) (w₂ w₆ : Party G → Bytes) : X (Option Sig) :=
  match fit G.point t.parties t.f fun i => unpack [(true, 1536)] (w₂ i), fit G.point t.parties t.f fun i => unpack [(true, 1280)] (w₆ i) with
  | some w, some z => do
    let A ← call (Ora.a key.rho); let mu ← digest hash (key.pk A) msg; let wt := enc' 14 fun k : Fin (6 * 256) => (w 0 k).2
    pure ((← pickOffset t.row hash A mu wt).map fun p => Correct.assemble (key.pk A) wt p ((fun k : Fin (5 * 256) => (z 0 k).2) + Correct.offset p.k))
  | _, _ => pure none
/-- Party i said the bytes y in its step number n under the identifier rid. -/
def Spoke {W : Wire G} (w : Log (layered W)) (i : Party G) (t : Task G) (rid : Dig) (n : ℕ) (y : Bytes) : Prop :=
  ∃ run x z l, .step i run x z l ∈ w.events ∧ z.mark = some (t, rid, n) ∧ z.word = .octets y
/-- The machines make a key, prepare a batch and sign an approved message. -/
def Signs : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (g : _) (f : _) (s : _) (l : _) (key : KeyInfo) (msg : Bytes) (rid : Dig) (σ : Sig), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  0 < G.n ∧ ∀ m, ∃ y ∈ (fixed (tableWith g f s m) ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).play G.corrupt fun _ => telling T K l)).support,
    let c := RealKem.plain (asRead y.2); let t : Task G := .batch univ key 4
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ ¬ RealKem.Twice K (T.wire K) (asRead y.2) ∧ Excused c.log key msg ∧
    (∃ w₂ w₆, (∀ i, Spoke c.log i t rid 20 (w₂ i) ∧ Spoke c.log i t rid 24 (w₆ i)) ∧ fixed g (finish t key msg w₂ w₆) = .pure (some σ)) ∧
    fixed g (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True ∧
    ∃ msg', fixed (tableWith g f s m) ((forged (key, msg', σ) c).via (T.oracle fun _ => [])) = .pure True
end MoulinMajority.Sealed.OnBytes.Chosen.Making
