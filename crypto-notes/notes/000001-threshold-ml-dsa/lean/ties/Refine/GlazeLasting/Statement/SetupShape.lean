import Refine.GlazeLasting.Statement.Arith
import Refine.MoulinUnaided.Statement.Sessions
/-! # The set-up: request, roles, lengths and the coordinator (section 5 of specs/glaze-lasting.md)

O stands for the hashes of the engine's channel, and E for the engine. A pair has 216 base transfers on 54 slots and five coordinates: 270 shares of D,
or 216 of a and 1,080 of a D. There are 143,360 dealt values and 8,204 masks. 31 trees of depth 11 take 25,792 bytes, and 31 · 686 residues 350,889. -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Classical Rust
open Common (Bytes)
open Moulin (Fp P)
open Glaze (cshake digest two)
open MoulinUnaided.Wire (Calls Chan Engine Field Form Gather Landed ascii commitments echo len nonces packMod plain readMod tossing')
open glaze_lasting (error.Abort)

/-! ## Roles and lengths -/
/-- Of j < h the holder is j if h - j is odd, and h otherwise. The other party is the grower. -/
def Grows (a b : ℕ) : Prop := (a + b) % 2 = 1 ↔ b < a
/-- The bytes of a turn of section 5.1 from the grower, or from the holder, at 341 transfers for trees. -/
def turnBytes (turn : ℕ) (grower : Prop) : ℕ :=
  if grower ↔ turn % 2 = 1 then [1188, 17280 + 2340, 32, 560, 17280 + 1638, 32, 560].getD turn 0 else 0
def turnIn (round : ℕ) (grower : Prop) : ℕ := if 11 ≤ round ∧ round < 18 then turnBytes (round - 11) grower else 0
/-- The round in which a grower, or a holder, commits as a prover. -/
def proves (grower : Prop) : ℕ := if grower then 18 else 15
/-- The bytes on the link from a to b in a round, with the tag. -/
def linked (round a b : ℕ) : ℕ :=
  let inner := turnIn round (Grows a b) + if round = proves (Grows a b) then 25792 + 350889 else 0
  if 0 < inner then inner + 32 else 0
/-- The k-th partner of party i. -/
def partner (i k : ℕ) : ℕ := if k < i then k else k + 1
def handedFor (h j : ℕ) : ℕ := if Grows h j then 270 else 1296

structure Ask where (key : Bytes) (T N : ℕ)
namespace Ask
variable (a : Ask)
def Fits : Prop := 2 ≤ a.T ∧ a.T ≤ a.N ∧ 4 ≤ a.N ∧ a.N ≤ 32
def others (i : ℕ) : List ℕ := (List.range a.N).erase i
def handed (h : ℕ) : ℕ := ((a.others h).map (handedFor h)).sum
/-- Party j is d or one of the T - 1 parties after d. -/
def Near (d j : ℕ) : Prop := (j + a.N - d % a.N) % a.N < a.T
def dealtBy (d : ℕ) : List ℕ := (List.range 143360).filter (a.Near · d)
def sums : ℕ := if a.T < a.N then 143360 else 0
/-- The bytes of the sums for h beside the channel. -/
def summed (round h : ℕ) : ℕ := if round = 10 then (44 * a.handed h + 7) / 8 else if round = 11 then (132 * a.sums + 7) / 8 else 0
def indices : List ℕ := List.range' 1 a.N
def task : List Bytes := [ascii "glaze/ls", le 1 2, le 1 0, a.key, le 1 a.N ++ a.indices.flatMap (le 2),
  digest cshake "glaze-lasting/setup-task" [le 1 a.T, [1, 32, 11],
    [256, 132, 10239, 1, 12, 31, 12, 24, 13, 18, 216].flatMap two ++ le 8 13254327155855343]]
def seed : Bytes := digest cshake "glaze-joined/engine-crs" [a.key]
def channel (place : ℕ) (key : ℕ → Bytes) (party : Bool) : Chan :=
  ⟨⟨false, a.indices, 0⟩, place, key, .replicate 64 0, .replicate 64 0, party, some a.task, 0, some a.seed⟩
/-- The layout on the engine: four ciphertexts for the MAC row, ten that are squared and groups of nine. The squares of the sources open. -/
def groups : ℕ := (a.N * (a.N - 1) / 2 * 54 + 16383) / 16384
def ciphertexts : ℕ := 14 + 9 * a.groups
def pairs : List (ℕ × ℕ) := [(0, 3), (1, 3), (2, 3)] ++ (List.range' 4 10).map (fun c => (c, c)) ++
  (List.range (20 * a.groups)).map fun x => (14 + 9 * (x / 20) + x % 20 / 5, 14 + 9 * (x / 20) + 4 + x % 5)
def shown : List ℕ := List.range' (16384 * (a.ciphertexts + 3)) 16384
/-- The fields of a round on the channel. -/
def fields {ε ω : Type} (E : Engine ε ω) (round : ℕ) : List Field :=
  let on r (f : Form) := plain r [f] .signers .signers; let toss ι := tossing' ι .signers .signers
  if round = 0 then nonces .signers else if round = 1 then commitments 3 .signers .signers :: E.fields .upload a.N
  else if round = 2 then toss 1 :: E.fields .jointKey a.N else if round = 3 then E.fields .multiply a.N
  else if round = 4 then [.values (143360 + 3 * 8203)] else if round < 10 then MoulinUnaided.Wire.Prep.checkFields E a.N (round - 5)
  else if round = 10 then [.values 143360, commitments 2 .signers .signers] else if round < 19 then []
  else if round = 19 then [toss 4] else if round = 20 then [on .listed (.bytes 198), on .summed ⟨36, 44, 0⟩, on .handed (.bytes 96)]
  else if round = 21 then [toss 5]
  else if round = 22 then [echo "key-commit" [.bytes 81] .signers .signers, on .listed (.bytes 380), on .handed (.bytes 96)]
  else [echo "key-open" [.bytes 64] .signers .signers]
end Ask

/-- Value x is added to the sum at place pos[x]. -/
def addAt {M : Type} [Add M] [Inhabited M] (sums : List M) (pos : List ℕ) (v : List M) : List M :=
  (pos.zip v).foldl (fun s (p, x) => s.set p (s[p]! + x)) sums

/-! ## The coordinator -/
/-- The open round, and by receiver the sums of steps 1 and 3 and the bytes on links by sender. -/
structure Desk where
  (ask : Ask) (round : ℕ) (ch : Chan) (gather : Option Gather)
  (small : List (List Fp)) (large : List (List ZQ)) (links : List (List Bytes))
namespace Desk
variable {ε ω : Type} (O : Calls) (E : Engine ε ω)
def opened (a : Ask) (round : ℕ) (ch : Chan) : Desk :=
  ⟨a, round, ch, some ⟨a.fields E round, ch.parties, fun _ => none⟩,
    (List.range a.N).map fun h => .replicate (if round = 10 then a.handed h else 0) 0,
    .replicate a.N (.replicate (if round = 11 then a.sums else 0) 0), .replicate a.N (.replicate a.N [])⟩
def start (a : Ask) : Desk × Bytes := (opened E a 0 (a.channel 0 (fun _ => []) false), MoulinUnaided.Wire.encode a.task)
variable (d : Desk)
/-- The bytes that i sends to be summed for h. -/
def part (i h : ℕ) : ℕ :=
  if d.round = 11 then (if d.ask.Near i h then 0 else (132 * (d.ask.dealtBy i).length + 7) / 8) else d.ask.summed d.round h
/-- After the part on the channel, a message of i holds N - 1 parts to be summed and N - 1 parts on links, each by rising partner. -/
def size (i k : ℕ) : ℕ := let n := d.ask.N - 1
  if k < n then d.part i (partner i k) else linked d.round i (partner i (k - n))
def piece (i c : ℕ) (y : Bytes) (k : ℕ) : Bytes := (y.drop (c + ∑ j ∈ Finset.range k, d.size i j)).take (d.size i k)
/-- The message y of party i. -/
def take (i : ℕ) (y : Bytes) : Except error.Abort Desk := do
  let a := d.ask; let n := a.N - 1; let dealt := a.dealtBy i
  let some g := d.gather | throw .State
  need (i < a.N) .State
  let c := len (g.fields.flatMap (·.sent g.parties i)); let x := d.piece i c y
  need (y.length = c + ∑ j ∈ Finset.range (2 * n), d.size i j) .Form
  let residues (k : ℕ) := unpackZ (if x k = [] then 0 else dealt.length) (x k)
  need (∀ k < n, if d.round = 10 then MoulinUnaided.Wire.Fits [.mod P (a.handed (partner i k))] (x k) else (residues k).isSome) .Form
  need (d.round = 20 → (unpackZ 12 (y.take 198)).isSome) .Form
  need (d.round = 22 → (unpackZ 23 ((y.drop (81 + 32 * n)).take 380)).isSome) .Form
  let g ← (g.take i (y.take c)).mapError .Engine
  let each {α : Type} [Inhabited α] (s : List α) (f : ℕ → α → α) := (List.range n).foldl (fun s k => s.set (partner i k) (f k s[partner i k]!)) s
  pure { d with
    gather := some g
    small := if d.round = 10 then each d.small fun k v => List.zipWith (· + ·) v (readMod P (x k)) else d.small
    large := if d.round = 10 then d.large else each d.large fun k v => addAt v dealt ((residues k).getD [])
    links := each d.links fun k v => v.set i (x (n + k)) }
/-- The replies by party, and after the last round the name of the store. Rounds 11 to 18 leave the digest as it is. -/
def close : Except error.Abort ((List Bytes × Option Bytes) × Desk) := do
  let some g := d.gather | throw .State
  need (g.owing = []) .State
  let handed := E.handOut d.ask.N g.products
  let replies := (List.range d.ask.N).map fun h => g.reply handed O h ++ packMod d.small[h]! ++ packZ d.large[h]! ++ d.links[h]!.flatten
  let ch := if d.round < 11 ∨ 19 ≤ d.round then d.ch.absorb O (g.landed handed) else d.ch
  pure (if d.round = 23 then ((replies, some ch.dg), { d with ch, gather := none }) else ((replies, none), opened E d.ask (d.round + 1) ch))
end Desk

end Refine.GlazeLasting.Setup
