import MoulinHelped.Model.Bytes.ManyKeys
import MoulinHelped.Adaptive.Model.Game
/-! # The fields of each round

A copy of the second part of `MoulinHelped/Model/Bytes/Encoding` for the tasks of the game with falls, with no change. Encodings, streams and draws are those
of that file. -/
open Common Moulin.Sampler MoulinMajority MoulinMajority.Check MoulinHelped.Adaptive.Packed
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

/-- A field of a message by its route: nonces, ML-KEM ciphertexts, entries of a deal, a summed vector, a list, an echo
with tags, a batched opening, values or bytes for the coordinator alone, the coordinator's own words, and the packed
deal or opening of round n. -/
inductive Field (G : Setup)
  | nonces | ciphertexts (by' to' : List (Party G)) | deal (b : Bool) | sum (by' : List (Party G)) (f : Form) | list (f : Form)
  | echo (name : String) (by' to' : List (Party G)) (f : Form := []) (more : Form := []) | batched (name : String) (x : Bool × ℕ)
  | toCoordinator (by' : List (Party G)) (f : Form) | octets (by' : List (Party G)) | word (n : ℕ) | image (n : ℕ)
  | packed (n : ℕ) | clear (n : ℕ)
variable (t : Task G)
/-- The parties that hold the key or make it, in order. -/
def _root_.MoulinHelped.Adaptive.Task.partyList : List (Party G) := t.parties.sort (· ≤ ·)
/-- The receivers of a resharing, in order. -/
def _root_.MoulinHelped.Adaptive.Task.receiverList : List (Party G) := t.receivers.sort (· ≤ ·)
/-- A party's number on the wire. Receivers of a resharing count from 129. -/
def _root_.MoulinHelped.Adaptive.Task.number (j : Party G) : ℕ := if j ∈ t.receivers then 128 + G.point j else G.point j
/-- A party's number as bytes: one byte, or two in a resharing. -/
def _root_.MoulinHelped.Adaptive.Task.part (j : Party G) : Bytes := le (if t.receivers = ∅ then 1 else 2) (t.number j)
/-- The parties with which i shares a run key. -/
def _root_.MoulinHelped.Adaptive.Task.partners (i : Party G) : List (Party G) := (if i ∈ t.dealers ∨ t.slots ≠ 0 then t.partyList ++ t.receiverList else t.dealers).erase i
/-- The number of groups of f + 1 values that hold n values. -/
def _root_.MoulinHelped.Adaptive.Task.groups (n : ℕ) : ℕ := ceilDiv n (t.f + 1)
/-- The fields of the rounds of the batched check and of the commit echo. -/
def checkRounds : List (List (Field G)) := let P := t.plan; let S := t.partyList
  [[.list [(false, 8), (true, 16)]], [.sum t.dealers [(false, 16 * P.k1 - 16)]], [.list [(false, 8)]], [.sum t.dealers [(false, 16 * P.k2)]],
   [.list [(false, 8)]], [.echo "gate" S S [(false, 8), (true, 16)] [(false, 24), (false, 8)]], [.echo "locked" S S]]
/-- The fields of the rounds of the tag test. -/
def tagTestRounds (s : List (Party G)) (n : ℕ) : List (List (Field G)) := [("coin", 1), ("tag key", n), ("tag gap", 1), ("tag test", 1)].map
  fun x => [.echo x.1 s s (List.replicate x.2 [(false, 8), (true, 16)]).flatten]
/-- The fields of each round of a run. -/
def _root_.MoulinHelped.Adaptive.Task.rounds : List (List (Field G)) := let S := t.partyList; let shows (l : List ℕ) := l.map fun n => [Field.sum t.dealers [(false, n)]]
  match t with
  | .keygen _ => [[.nonces, .ciphertexts S S], [.deal false, .deal true], [.sum t.dealers [(false, 30984)], .echo "dealt" S S]] ++
    shows [5764, 5758, 4540, 31, 12, 6, 6, 2, 84, 40, 20, 8, 2] ++ checkRounds t ++
    [[.sum S [(false, 4269), (true, 2629)]], [.echo "omega" S S [(false, 12)]], [.batched "Tz" (false, 1536)],
     [.echo "T" S S [(false, t.groups 1536), (false, 2), (false, 21), (true, 21)]]] ++ tagTestRounds S 2 ++ [[.echo "stored" S S]]
  | .batch _ _ ⟨K, k + 1, _, _⟩ => let R := t.rounders.sort (· ≤ ·); let W := Packed.dealtTo t true; let P := Packed.plan t
    [[.nonces, .octets R], [.packed 2, .octets S, .word 64], [.packed 3, .echo "dealt" S W, .toCoordinator R [(true, 2816 * t.candidates)], .word 64],
     [.packed 4, .octets R, .toCoordinator W [(false, 40), (true, 40)]], [.packed 5], [.packed 6],
     [.sum t.dealers [(false, 256 * K)], .packed 7, .image (1536 * K)], [.packed 8], [.packed 9], [.packed 10],
     [.packed 11, .clear ((k + 1) * openedIn t 11), .echo "held" S W], [.list [(false, 8), (false, 8), (true, 16)]],
     [.sum S [(false, 16 * P.k1 - 16)]], [.list [(false, 8)]], [.sum S [(false, 16 * P.k2)]], [.list [(false, 8)]],
     [.echo "gate" S W [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]], [.echo "locked" S W]]
  | .batch _ _ ⟨K, 0, _, _⟩ => let R := t.rounders.sort (· ≤ ·)
    [[.nonces, .octets R], [.deal false, .deal true, .octets S, .word 64],
     [.sum t.dealers [(false, 62716 * K)], .echo "dealt" S S, .toCoordinator R [(true, 5632 * K)], .word 64],
     [.sum t.dealers [(false, 3136 * K)], .octets R, .toCoordinator S [(false, 40), (true, 40)], .image (1536 * K)]] ++
    shows ([3168, 629, 75, 30, 15, 244].map (· * K)) ++ checkRounds t ++
    [[.batched "load" (false, 2816)], [.echo "loaded" S S [(false, t.groups 2816)]],
     [.sum (S.filter (· ∉ t.signers)) [(false, 512 + 2788 * K), (true, (8 + 8 * #t.signers) * K)]]]
  | .reshare .. => let N := t.receiverList; let A := S ++ N
    [[.nonces, .ciphertexts S N, .ciphertexts N A], [.deal true], [.echo "dealt" A A],
     [.sum A [(false, 5912), (true, 2608), (false, 16), (true, 32)]]] ++ tagTestRounds N 3 ++ [[.echo "stored" N N]]
/-- The fields of a signing session on n attempts, of which live have a challenge and taken are accepted. -/
def onlineRounds (n live taken : ℕ) : List (List (Field G)) := let S := t.partyList
  [[.echo "sign" S S], [.batched "w" (true, 1536 * n)], [.echo "w listed" S S [(true, t.groups (1536 * n))]],
   [.echo "gv" S S [(false, live)]], [.echo "acc" S S [(false, live)]], [.toCoordinator S [(true, 1280 * taken)]]]
/-- The fields of a fast session on n attempts, of which live have a challenge. -/
def fastRounds (n live : ℕ) : List (List (Field G)) := let T := t.signers.sort (· ≤ ·)
  [[.sum T [(true, 1536 * n)]], [.sum T [(false, live), (true, 8 * live)]],
   [.sum T [(false, 4 * live), (true, 8 * #t.signers * live)]], [.sum T [(false, 1280 * live)]]]
/-- The form of a dealer's entry for one party in deal b. -/
def dealForm (b : Bool) : Form := [(false, ceilDiv (t.plan.count t b).1 t.width), (true, ceilDiv (t.plan.count t b).2 t.width)]
/-- The form of party j's entry in the broadcast part. -/
def Field.entry (j : Party G) : Field G → Form
  | list f => f | echo _ _ _ f more => f ++ if j ∈ (if t.slots = 0 then t.dealers else dealtTo t true) then more else [] | _ => []
/-- The parties that send an entry in the field. -/
def Field.senders : Field G → List (Party G)
  | nonces => t.partyList ++ t.receiverList | deal _ | list _ => t.dealers | batched .. | packed _ => t.partyList | word _ | image _ | clear _ => []
  | ciphertexts s _ | sum s _ | echo _ s .. | toCoordinator s _ | octets s => s
/-- The parties that get a piece from party i. -/
def Field.targets (i : Party G) : Field G → List (Party G)
  | ciphertexts _ s | echo _ _ s .. => s.erase i | deal b => (t.dealtTo b).filter (t.Unseeded b i ·) | batched .. => t.partyList.erase i | _ => []
/-- The form and the further bytes of a piece in a private part. -/
def Field.piece : Field G → Form × ℕ
  | ciphertexts .. => ([], 1568) | deal b => (dealForm t b, 0) | echo .. => ([], 32) | batched _ x => ([(x.1, t.groups x.2)], 32) | _ => ([], 0)
/-- The parties whose pieces party j gets. -/
def Field.sources (j : Party G) (f : Field G) : List (Party G) := if f matches packed _ then [j] else (f.senders t).filter (j ∈ f.targets t ·)
/-- The vectors of a packed field, each with its deal, whether it is mod q, and its number of values in reply n. -/
def vectors (n : ℕ) : List (Bool × Bool × ℕ) :=
  [(false, false, gives t false n), (true, false, gives t true n), (true, true, if n = 2 then (count t true).2 else 0)]
/-- The parties and dealings of vector x for which dealer i tells a correction. -/
def toldAt (i : Party G) (x : Bool × Bool × ℕ) : List (Party G × ℕ) := (dealtTo t x.1).flatMap fun j =>
  ((List.range (ceilDiv x.2.2 (Packed.width t))).filter (j ∈ toldParties t x.1 i ·)).map (j, ·)
/-- The places of vector x that party j gets in reply n. -/
def gotAt (j : Party G) (n : ℕ) (x : Bool × Bool × ℕ) : List ℕ := (List.range x.2.2).filter fun g =>
  j ∈ if n = 2 then openParties t x.1 (g / Packed.width t) else ((dealtTo t x.1).rotate g).drop t.f
/-- The vectors of party i's entry in the packed field of round n, each with its values in the message b. -/
def packing (i : Party G) (n : ℕ) (b : Message G) : List ((Bool × ℕ) × Vals) := if n ≠ 2 then [((false, openedIn t n), b.covered)] else
  (vectors t 2).map (fun x => let l := toldAt t i x; ((x.2.1, l.length), fun e => l[e]?.elim 0 fun y => b.deal x.1 y.1 y.2)) ++
    [((false, (t.slots - 1) * coverDealings t), b.toCoordinator)]
/-- The form of the piece that a field lists under party j in a private part. -/
def Field.pieceAt (j : Party G) : Field G → Form × ℕ
  | packed n => ((vectors t n).map fun x => (x.2.1, (gotAt t j n x).length), 0) | f => f.piece t
/-- The forms in the broadcast part, each with the number of bytes after it. -/
def Field.common : Field G → List (Form × ℕ)
  | nonces => (t.partyList ++ t.receiverList).map fun _ => ([], 64) | sum _ f => [(f, 0)] | word n => [([], n)] | image n => [([(true, n)], 0)]
  | clear n => [([(false, n)], 0)]
  | f@(list _) | f@(echo ..) => (f.senders t).map fun j => (f.entry t j, 0) | _ => []
end MoulinHelped.Adaptive.OnBytes
