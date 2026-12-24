import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.StoresStatement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Gate.Statement
import MoulinMajority.Model.Correct
/-! # A run on bytes that makes a key, moves it and signs

The network of `Witness/StoresStatement` goes on with a plain batch and an online phase at the new committee, and with approvals under the key. The path lies in the game of `ChosenMoves/Game` and in the game under the rule of `Vetted/Statement`. The first store of the new record is at a member of the new committee, in the resharing, after the first five steps of all honest members of both committees, where a step that drops would count. The stored shares of both committees lie on polynomials with one value at 0. The
signature is formed from the bytes that the new members send in rounds 2 and 6 of the phase. It is valid on the approved message, and on a message that no signing set approved it wins the goals on forgery of both games, since H is
constant. The run holds whatever tag the spare table gives. The streams that no byte string names come from a chosen spare table. The witness is one path. In the proof no machine is corrupt, the approved string is empty, and the matrix A, the
key, the nonce and the tags are 0. So the common value of the shares is 0, and validity reads little more than the size of the words of round 6. The replies are fixed strings, which the claim does not tie to the
words sent, and it does not tie the phase to the message. So no claim shows that honest runs sign at random tables. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Sessions (Mac types holding)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (K : MoulinMajority.Kem)

/-- The network sends the commands and bids of the list in order. -/
def telling : List (Party G × (Command (types G Unit) ⊕ Bid)) → Prog (Threshold.Move (onBytes K G)) Threshold.Move.Reply Unit
  | [] => .ret ()
  | x :: l => .ask (.step x.1 0 x.2) fun _ => telling l
/-- As tableAt, with the spare streams s. -/
def tableWith (g : (z : Ora) → z.Ans) (f : (x : Fun) → x.Ans) (s : Dig → Labels G → PairStreams) (m : Mac) : (z : Octet G) → Octet.Ans G z
  | .inr (.inr (.inl (.streams k n))) => s k n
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
/-- One committee makes a key and hands it to another, which prepares a batch and signs an approved message. All members of both committees store, so neither has a corrupt member. -/
def Signs : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (g : _) (f : _) (s : _) (l : _) (key : KeyInfo) (ρ no : ℕ) (msg : Bytes) (rid : Dig) (σ : Sig) (a a' : ℕ → Vals),
  G.Ok ∧ RealKem.Sized K ∧ Even K ∧ T.Codes G ∧ K.fail = 0 ∧ ρ ≠ key.committee ∧ (G.members key.committee).Nonempty ∧ (G.members ρ).Nonempty ∧ a 0 = a' 0 ∧
  ∀ m, ∃ y ∈ (fixed (tableWith g f s m) ((vetting K G).play G.corrupt fun _ => telling K l)).support,
    y ∈ (fixed (tableWith g f s m) ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => telling K l)).support ∧
    let c := RealKem.plain (asRead y.2); let key' : KeyInfo := { key with runNo := no, committee := ρ }; let t : Task G := .batch (G.members ρ) key' 4
    (∃ rid', no = code rid' ∧ Handover c.log key ρ rid') ∧
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ Stored c.log key' ∧ ¬ RealKem.Twice K (wire K G) (asRead y.2) ∧ ¬ Split y.2 ∧
    (∀ i ∈ G.members key.committee, ∃ r ∈ (c.state i).2.records, r.1 = key ∧ r.2.1 = curve (G.f key.committee) a (G.point i)) ∧
    (∀ i ∈ G.members ρ, ∃ r ∈ (c.state i).2.records, r.1 = key' ∧ r.2.1 = curve (G.f ρ) a' (G.point i)) ∧ ExcusedHere c.log key msg ∧
    (∃ w₂ w₆, (∀ i ∈ G.members ρ, Spoke c.log i t rid 20 (w₂ i) ∧ Spoke c.log i t rid 24 (w₆ i)) ∧ fixed g (finish t key' msg w₂ w₆) = .pure (some σ)) ∧
    fixed g (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True ∧
    ∃ msg', ∀ win ∈ [forged, forgedHere, forgedFree, forgedHereFree],
      fixed (tableWith g f s m) ((win (key, msg', σ) c).via (oracle (G := G) (fun _ => []) fun _ => [])) = .pure True
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
