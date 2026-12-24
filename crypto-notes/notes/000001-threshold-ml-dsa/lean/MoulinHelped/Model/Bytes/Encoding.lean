import MoulinHelped.Model.MacField
import MoulinHelped.Model.Party
import Fips204.Proof.Keccak
/-! # Encodings, draws from streams, and the fields of each round

A stream has 2^25 bytes. A draw below m reads words and rejects those of m or more. It reads among the first 2^22 +
1,024 words and gives 0 once they are spent. The combined claim counts that event as a loss. The sizes of the
program's rounds stand as a table.

The specification drops a run after 1,026 refusals in one draw of the audit. The model reads on up to its own limit,
and the combined claim pays for the difference. -/
open Common Moulin.Sampler MoulinMajority MoulinMajority.Check MoulinHelped.Packed
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

/-- x in n bytes, least significant first. -/
def le (n x : ℕ) : Bytes := (List.range n).map fun i => .ofNat 256 (x / 256 ^ i)
/-- The number that bytes spell, least significant first. -/
def integer (d : Bytes) : ℕ := d.foldr (fun b x => b.val + 256 * x) 0
/-- A string as bytes. -/
def text (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat
/-- encode_string of NIST SP 800-185 on each part. -/
def encode (parts : List Bytes) : Bytes := parts.flatMap Fips204.Keccak.encodeString
/-- The same, written out. -/
theorem encode_fun : encode = fun parts => parts.flatMap fun p =>
    let n := (8 * p.length).log2 / 8 + 1; .ofNat 256 n :: (le n (8 * p.length)).reverse ++ p := by
  unfold encode; rw [funext Fips204.Keccak.encodeString_log2]; rfl
theorem encode_form (parts : List Bytes) : encode parts = parts.flatMap fun p =>
    let n := (8 * p.length).log2 / 8 + 1; .ofNat 256 n :: (le n (8 * p.length)).reverse ++ p := congrFun encode_fun parts
/-- The list of parts whose encoding is d, if there is one. -/
def decodeParts (d : Bytes) : Option (List Bytes) := if h : ∃ l, encode l = d then some h.choose else none
/-- A list of small numbers with its length in front. -/
def counted (l : List ℕ) : Bytes := le 1 l.length ++ l.flatMap (le 1)
/-- A list of vectors, each mod P (false) or mod q (true) with its length. -/
abbrev Form := List (Bool × ℕ)
/-- The bits of a packed value: 23 mod q and 44 mod P. -/
def width (h : Bool) : ℕ := if h then 23 else 44
/-- The places that a vector takes among the values mod P and among those mod q. -/
def span (x : Bool × ℕ) : ℕ × ℕ := if x.1 then (0, x.2) else (x.2, 0)
/-- The number of bytes of a form. Each vector ends at a whole byte. -/
def Form.size (f : Form) : ℕ := (f.map fun x => (x.2 * width x.1 + 7) / 8).sum
/-- Values packed at 44 bits mod P and 23 bits mod q. -/
def pack : Form → Vals → Bytes
  | [], _ => []
  | x :: l, v => le (Form.size [x]) (∑ i ∈ range x.2, (if x.1 then (v i).2.val else (v i).1.val) * 2 ^ (width x.1 * i)) ++
      pack l (skip (span x) v)
/-- Reads the vectors of a form from bytes. -/
def unpack : Form → Bytes → Vals
  | [], _ => 0
  | x :: l, d => cat (span x) (fun i => (integer (d.take (Form.size [x])) / 2 ^ (width x.1 * i) % 2 ^ width x.1 : ℕ))
      (unpack l (d.drop (Form.size [x])))
/-- The pieces of d with the lengths l. -/
def pieces : List ℕ → Bytes → List Bytes | [], _ => [] | n :: l, d => d.take n :: pieces l (d.drop n)

/-- An output of G or of the PRF, cut at 2^25 bytes. -/
abbrev Stream := Fin (2 ^ 25) → Fin 256
/-- The n bytes from the place start on. -/
def Stream.read (s : Stream) (start n : ℕ) : Bytes := (List.range n).map fun i => nth s (start + i)
/-- The words of a draw below m from byte start on that the draw accepts, each with its number. -/
def Stream.kept (s : Stream) (m start : ℕ) : List (ℕ × ℕ) := let bits := m.log2 + 1; let w := (bits + 7) / 8
  ((List.range (2 ^ 22 + 1024)).map fun i => (integer (s.read (start + w * i) w) % 2 ^ bits, i)).filter (·.1 < m)
/-- Draw number k below m, or 0 once the words are spent. -/
def Stream.draw (s : Stream) (m k : ℕ) : ℕ := ((s.kept m 0).getD k 0).1
/-- One draw of the base Gaussian sampler from 16 bytes. -/
def gaussAt (s : Stream) (i : ℕ) : ℤ := let x := integer (s.read (16 * i) 16)
  (if x % 2 = 1 then -1 else 1) * #{k ∈ Icc 1 155 | x / 2 < Moulin.Sampler.c 13.2 155 16 k}
/-- A wide Gaussian value as a weighted sum of base draws from four streams. -/
def drawGa (s : ℕ → Stream) (d : ℕ × ℕ) (i : ℕ) : ℤ := let w := weights d.1 d.2
  (w.zipIdx.map fun x => (x.1 : ℤ) * gaussAt (s (i % 4)) (i / 4 * w.length + x.2)).sum
/-- A dither from eight streams. -/
def ditherOf (r : Row) (s : ℕ → Stream) : Pair := (fun i => drawGa s r.d1 i, fun i => drawGa (after 4 s) r.d2 i)
/-- The audited candidates, and the byte at which the audit's rows start. -/
def audited (s : Stream) : ℕ → List ℕ → ℕ → Finset ℕ × ℕ
  | 0, _, start => (∅, start)
  | k + 1, l, start => let x := (s.kept l.length start).headD 0; let y := audited s k (l.eraseIdx x.1) (start + x.2 + 1)
    (insert (l.getD x.1 0) y.1, y.2)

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
def Task.partyList : List (Party G) := t.parties.sort (· ≤ ·)
/-- The receivers of a resharing, in order. -/
def Task.receiverList : List (Party G) := t.receivers.sort (· ≤ ·)
/-- A party's number on the wire. Receivers of a resharing count from 129. -/
def Task.number (j : Party G) : ℕ := if j ∈ t.receivers then 128 + G.point j else G.point j
/-- A party's number as bytes: one byte, or two in a resharing. -/
def Task.part (j : Party G) : Bytes := le (if t.receivers = ∅ then 1 else 2) (t.number j)
/-- The parties with which i shares a run key. -/
def Task.partners (i : Party G) : List (Party G) := (if i ∈ t.dealers ∨ t.slots ≠ 0 then t.partyList ++ t.receiverList else t.dealers).erase i
/-- The number of groups of f + 1 values that hold n values. -/
def Task.groups (n : ℕ) : ℕ := ceilDiv n (t.f + 1)
/-- The fields of the rounds of the batched check and of the commit echo. -/
def checkRounds : List (List (Field G)) := let P := t.plan; let S := t.partyList
  [[.list [(false, 8), (true, 16)]], [.sum t.dealers [(false, 16 * P.k1 - 16)]], [.list [(false, 8)]], [.sum t.dealers [(false, 16 * P.k2)]],
   [.list [(false, 8)]], [.echo "gate" S S [(false, 8), (true, 16)] [(false, 24), (false, 8)]], [.echo "locked" S S]]
/-- The fields of the rounds of the tag test. -/
def tagTestRounds (s : List (Party G)) (n : ℕ) : List (List (Field G)) := [("coin", 1), ("tag key", n), ("tag gap", 1), ("tag test", 1)].map
  fun x => [.echo x.1 s s (List.replicate x.2 [(false, 8), (true, 16)]).flatten]
/-- The fields of each round of a run. -/
def Task.rounds : List (List (Field G)) := let S := t.partyList; let shows (l : List ℕ) := l.map fun n => [Field.sum t.dealers [(false, n)]]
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
/-- Parses d by the forms l, and fails unless d is exactly their canonical encoding. -/
def cutBy (l : List (Form × ℕ)) (d : Bytes) : Option (List Bytes) := let p := pieces (l.map fun x => x.1.size + x.2) d
  if p.flatten = d ∧ List.Forall₂ (fun x y => y.length = x.1.size + x.2 ∧ pack x.1 (unpack x.1 y) = y.take x.1.size) l p then p else none
end MoulinHelped
