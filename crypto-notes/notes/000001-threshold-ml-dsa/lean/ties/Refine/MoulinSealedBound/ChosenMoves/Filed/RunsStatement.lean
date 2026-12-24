import Refine.MoulinSealedBound.ChosenMoves.Witness
import Refine.MoulinSealedBound.ChosenMoves.Filed.Statement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Gate.Statement
/-! # Runs on the code to the call of confirm and to the call that signs a key file, in the game with chosen keys

A network that sends fixed strings takes honest machines through key generation on the code and moves the key to a second committee. In the first run a new party stores its share, and the crate's call of confirm passes on the next reply
and fails on one with other bytes in the row of hashes. In the second run the new committee prepares a plain batch, one machine approves a string that starts with 255, and the crate's call that signs a key file answers with its first message. Each run has a chance above 0, and starts new parties with no caller and no file.
At chosen tables the second path also lies behind the caller of `Filed/Statement`, which takes each start of a new party as a file and the approval as a report. In the proof H is constant, so the file for the move is valid with no approval, and the goal on forgery is met.

Limits. No machine is corrupt, so no key is chosen. In the proofs the committees have three machines, the caps of the set-up are below the premises on counts, and the KEM hides nothing. On the paths that the proofs take, the tags, the key and most hashes are 0, so the replies pass with no tie to the words sent. The control changes
the row of hashes and no tag, so the false reply fails before the test on echo tags (by reading). The call of confirm in key generation is not shown. In the proofs one machine sends the first message of the phase for the file, with an empty old name and with no call of confirm before it, and no file is signed to the end or read. -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves.Filed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (Tables slice part upper)
variable {G : Setup} (X : Tables)

/-- The world after the network has sent the commands and bids l in order. -/
def told (l : List (Party G × (Command (types G Unit) ⊕ Bid))) (seed hedge : Party G → Dig) : World X.K G :=
  l.foldl (fun w x => (World.move X (.step x.1 0 x.2) w).2) ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩
/-- Each call has returned, the key has moved to committee ρ, and the budget, the caps and the trust hold. -/
def Moved {K : MoulinMajority.Kem} (w : World K G) (key : KeyInfo) (ρ : ℕ) (rid : Dig) : Prop := w.broke = false ∧ Handover w.log key ρ rid ∧ Budget w.log ∧ Capped w.log
/-- Process p of party i has stored its share in the move. Its call of confirm passes on the reply y, and the machine says the byte 1. The call fails on the reply y', and the machine says nothing. -/
def Confirmed (w : World X.K G) (i : Party G) (p : ℕ) (y y' : Bytes) (key : KeyInfo) (ρ : ℕ) (rid : Dig) : Prop := letI := X.ext
  let z (y : Bytes) := World.move X (.step i 0 (.inr (.feed p (.reply y)))) w
  ∃ s age, (w.bench i).procs p = some (.moving s (.reshare (G.members key.committee) key ρ) true (some rid) age) ∧
    sealed.party.Reshare.confirm s (slice y) = .ok (.Ok ()) ∧ (z y).1.map (·.word) = some (.octets [1]) ∧ Moved (z y).2 key ρ rid ∧
    (∃ e, sealed.party.Reshare.confirm s (slice y') = .ok (.Err e)) ∧ (z y').1.map (·.word) = some .nothing
/-- The premises on the code hold, and fixed bids end so with a chance above 0 over the tables, the hedges and the seeds. The two replies differ in the last 64 bytes for each party of the move alone. -/
def Confirms : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (l : _) (i : Party G) (p : ℕ) (y y' : Bytes) (key : KeyInfo) (ρ : ℕ) (rid : Dig),
  Suits G K ∧ T.Codes G ∧ ρ ≠ key.committee ∧ i ∈ G.members ρ ∧ y'.length = y.length ∧ G.corrupt = ∅ ∧
    (let n := y.length - 64 * #(G.members key.committee ∪ G.members ρ); 48 ≤ n ∧ y'.take n = y.take n) ∧ ∀ r, 0 < upper fun d => let X := tablesOf K r d
    ((unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).map fun seed => Confirmed X (told X l seed hedge) i p y y' key ρ rid) True
/-- Party i has approved a string that starts with 255. On a ready batch of the moved key, its call that signs a key file takes the request, and the machine says the message that the call gives. -/
def Opened (w : World X.K G) (i : Party G) (p k : ℕ) (report request : Bytes) (key : KeyInfo) (ρ : ℕ) (rid : Dig) : Prop := letI := X.ext
  let z := World.move X (.step i 0 (.inr (.file p k report request))) w
  (∃ r : Request (types G Unit), r.msg.take 1 = [255] ∧ r.msg = part request 2 ∧ w.log.Started i 0 (.sign r)) ∧
  ∃ e share b phases s m b', (w.bench i).procs p = some (.using e (some share)) ∧ e.t = .batch (G.members ρ) { key with runNo := code rid, committee := ρ } 4 ∧ e.stands = .ready b phases ∧
    key_file.sign b share (slice (part report 5)) (slice request) = .ok (.Ok (s, m), b') ∧ z.1.map (·.word) = some (.octets (bytes m.val)) ∧ Moved z.2 key ρ rid
/-- The premises on the code hold, and fixed commands and bids end so with a chance above 0. -/
def FileOpens : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (l : _) (i : Party G) (p k : ℕ) (report request : Bytes) (key : KeyInfo) (ρ : ℕ) (rid : Dig),
  Suits G K ∧ T.Codes G ∧ ρ ≠ key.committee ∧ i ∈ G.members ρ ∧ G.corrupt = ∅ ∧ ∀ r, 0 < upper fun d => let X := tablesOf K r d
    ((unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).map fun seed => Opened X (told X l seed hedge) i p k report request key ρ rid) True
/-- The attacker sends the asks of the list in order. -/
def sends : List (Ask G) → Prog (Ask G) Ask.Reply Unit | [] => .ret () | x :: l => .ask x fun _ => sends l
/-- Behind the caller, one path moves the key, and its last two steps are the approval of a string that starts with 255 and an answer in bytes, in a batch of the moved key, to the bid for the file. At its end some claim meets the goal on forgery. -/
def Passes : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (l : List (Ask G)) (seed hedge : Party G → Dig) (i : Party G) (a : Request (types G Unit)) (p k : ℕ)
  (about report request : Bytes) (key : KeyInfo) (ρ : ℕ) (rid : Dig), Suits G K ∧ T.Codes G ∧ (∀ ρ, 0 < G.threshold ρ) ∧ ρ ≠ key.committee ∧ i ∈ G.members ρ ∧ a.msg.take 1 = [255] ∧
    Short (G := G) (.inr (.file p k report request)) ∧ a.msg = part request 2 ∧ G.corrupt = ∅ ∧ ∀ r, ∃ d, let X := tablesOf K r d
    ∃ y ∈ (lawWith (fun x w => .pure (World.move X x w)) (behind K (fun _ => sends (l ++ [.approve i 0 a about report, .call (.step i 0 (.inr (.file p k report request)))]))
        fun j => if j ∈ G.corrupt then some (seed j, hedge j) else none) (told X [] seed hedge)).support,
      Moved y.2 key ρ rid ∧ (∃ f : Claim, fixed (table X) (forgedHereFree f y.2.read) = .pure True) ∧ ∃ x z w rest, y.2.log.events = .step i 0 x z [] :: .step i 0 (.inl (.sign a)) {} [] :: rest ∧ z.word = .octets w ∧
        ∃ rid' n, z.mark = some (.batch (G.members ρ) { key with runNo := code rid, committee := ρ } 4, rid', n)
end Refine.MoulinSealedBound.ChosenMoves.Filed
