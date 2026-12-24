import Refine.Chain.Statement
import Refine.Seed.Statement.Tree
/-! # Fields, side certificates, leaders and parts of prepared lists, as functions on bytes

This file writes the calls Side and Leader and the relay of section 3 of specs/simplex-prepared.md. The table of an epoch enters by what it answers. -/
noncomputable section
namespace Refine.ChainFields.Spec
open Common (Bytes)
open _root_.Consensus (be)
open Classical

/-! ## Bytes -/
def number (b : Bytes) : ℕ := b.foldl (fun a x => a * 256 + x.val) 0
def zeros (n : ℕ) : Bytes := List.replicate n 0
/-- The parties that 16 bytes name, rising, and the 16 bytes of a set, as in Varve. -/
def parties (b : Bytes) : List ℕ := Refine.Seed.setOf (Rust.unbytes b) 0
def bitmap (l : List ℕ) : Bytes := (Refine.Seed.setBytes l).map (.ofNat 256)
def faults (n : ℕ) : ℕ := (n - 1) / 3
def quorum (n : ℕ) : ℕ := n - faults n
/-- The bytes of the keys of a party that missed the dealing: a set of f + 1 helpers and a key for each. -/
def long (f : ℕ) : ℕ := 16 + 32 * (f + 1)

/-! ## Fields -/
/-- The view in eight bytes, the keys, and zeros up to the size. -/
def field (size view : ℕ) (keys : Bytes) : Option Bytes :=
  if 8 + keys.length ≤ size then some (be 8 view ++ keys ++ zeros (size - 8 - keys.length)) else none
def viewOf (field : Bytes) : ℕ := number (field.take 8)
/-- The first len bytes after the view, if zeros follow. -/
def keysOf (field : Bytes) (len : ℕ) : Option Bytes :=
  if 8 + len ≤ field.length ∧ ∀ x ∈ field.drop (8 + len), x = 0 then some ((field.drop 8).take len) else none

/-- What a table answers: which views have seeds, the test CheckField, and the seed and packed tail that fields open. -/
structure Table where
  n : ℕ
  f : ℕ
  dealers : List ℕ
  seeded : ℕ → Bool
  check : (view j : ℕ) → Bytes → Bool
  opens : (view : ℕ) → List ℕ → List Bytes → Option (Bytes × Bytes)
def Table.len (A : Table) (j : ℕ) : ℕ := if j ∈ A.dealers then 32 else long A.f
/-- The keys of these voters in turn, if they fill the bytes. -/
def Table.cut (A : Table) : List ℕ → Bytes → Option (List Bytes)
  | [], b => if b = [] then some [] else none
  | j :: l, b => if A.len j ≤ b.length then (A.cut l (b.drop (A.len j))).map (b.take (A.len j) :: ·) else none

structure Cert where
  seed : Option Bytes := none
  tail : Bytes := []
  voters : Bytes := zeros 16
  fields : Bytes := []

inductive Reads | nothing | table (A : Table) | unchecked
/-- The side half of an epoch. The member at index i is party i + 1. -/
structure Side where
  epoch : ℕ
  members : ℕ
  reads : Reads
inductive Refusal | malformed (i : ℕ) | unknown (i : ℕ) | twice (i : ℕ) | few (quorum votes : ℕ) | failed

namespace Side
variable (S : Side)
/-- The table, if the view has a seed. -/
def table (view : ℕ) : Option Table := match S.reads with | .table A => if A.seeded view then some A else none | _ => none
/-- A half for stored certificates tests their epoch alone, passes no vote and assembles none. -/
def Stored : Prop := S.reads = .unchecked

/-- Side.Sign, for a member whose keys on a view with a seed are own, if it finds them. -/
def sign (size : ℕ) (own : ℕ → Option Bytes) (epoch view : ℕ) : Option Bytes :=
  if epoch = S.epoch then field size view (((S.table view).bind fun _ => own view).getD []) else none

/-- Side.VerifyVote. -/
def Passes (epoch view signer : ℕ) (b : Bytes) : Prop :=
  epoch = S.epoch ∧ viewOf b = view ∧ signer < S.members ∧
    match S.table view with
    | none => ¬S.Stored ∧ (keysOf b 0).isSome
    | some A => ∃ keys ∈ keysOf b (A.len (signer + 1)), A.check view (signer + 1) keys

/-- Side.VerifyCertificate: none for a refusal, and else the seed and tail that it has opened. -/
def verify (epoch view : ℕ) (c : Cert) : Option (Option (Bytes × Bytes)) :=
  if epoch ≠ S.epoch then none else
    match S.table view with
    | none => if S.Stored ∨ c = {} then some none else none
    | some A =>
      if ∀ j ∈ parties c.voters, j ≤ A.n then
        ((A.cut (parties c.voters) c.fields).bind (A.opens view (parties c.voters))).bind fun v =>
          if c.seed = some v.1 ∧ c.tail = v.2 then some (some v) else none
      else none

/-- The fields by party, rising, or the first vote that is malformed, of no member or of a member that has voted. -/
def byParty : List (ℕ × Option Bytes) → List (ℕ × Bytes) → Except Refusal (List (ℕ × Bytes))
  | [], held => .ok held
  | (i, none) :: _, _ => .error (.malformed i)
  | (i, some b) :: l, held =>
    if S.members ≤ i then .error (.unknown i) else if i + 1 ∈ held.map (·.1) then .error (.twice i)
    else byParty l (held.filter (·.1 < i + 1) ++ (i + 1, b) :: held.filter (i + 1 < ·.1))

/-- Side.Assemble: the first T voters, on the view that the first field names. -/
def assemble (votes : List (ℕ × Option Bytes)) : Except Refusal (Cert × ℕ) :=
  (S.byParty votes []).bind fun held =>
    if held.length < quorum S.members then .error (.few (quorum S.members) held.length) else
      match held.head? with
      | none => .error .failed
      | some first =>
        match S.table (viewOf first.2) with
        | none => if S.Stored then .error .failed else .ok ({}, viewOf first.2)
        | some A =>
          let taken := held.take (quorum S.members)
          match (taken.map fun x => keysOf x.2 (A.len x.1)).allSome.bind fun keys =>
              (A.opens (viewOf first.2) (taken.map (·.1)) keys).map (keys, ·) with
          | none => .error .failed
          | some (keys, v) => .ok (⟨some v.1, v.2, bitmap (taken.map (·.1)), keys.flatten⟩, viewOf first.2)
end Side

/-- Leader: the first 16 bytes of the seed, or else the turn, whose sum has 64 bits. -/
def leader (epoch view : ℕ) (seed : Option Bytes) (n : ℕ) : ℕ :=
  match seed with | some s => number (s.take 16) % n | none => (epoch + view) % 2 ^ 64 % n

/-! ## The seeds that a node keeps -/
/-- An epoch and a view. -/
abbrev At := ℕ ×ₗ ℕ
structure Record (V : Type) where
  held : List (At × V)
  /-- The round of the newest final block, and those of the parents of the blocks last tested and built. -/
  floor : At
  tested : At
  built : At
/-- The oldest values below the floor give way while more than 256 are held. -/
def trim {V : Type} (floor : At) : List (At × V) → List (At × V)
  | x :: l => if 256 < l.length + 1 ∧ x.1 < floor then trim floor l else x :: l
  | [] => []
/-- Above 65,536 values the oldest one goes that is not the floor or a parent in use. -/
def Record.put {V : Type} (r : Record V) (a : At) (v : V) : Record V :=
  let l := trim r.floor (r.held.filter (·.1 < a) ++ (a, v) :: r.held.filter (a < ·.1))
  { r with held := if 65536 < l.length then l.eraseP fun x => x.1 ≠ r.floor ∧ x.1 ≠ r.tested ∧ x.1 ≠ r.built else l }

/-! ## The order of frame and parts -/
/-- A length, seven bits in a byte, the lowest first. -/
def varint (n : ℕ) : Bytes := if n < 128 then [.ofNat 256 n] else .ofNat 256 (n % 128 + 128) :: varint (n / 128)
def Cert.bytes (c : Cert) : Bytes :=
  (match c.seed with | none => [0] | some s => 1 :: s) ++ varint c.tail.length ++ c.tail ++ c.voters ++
    varint c.fields.length ++ c.fields
def maxFields (n : ℕ) : ℕ := 32 * (n - faults n) + faults n * (16 + 32 * faults n)
/-- The certificate lies within the bounds of the codec among n members. -/
def Cert.Fits (c : Cert) (n : ℕ) : Prop :=
  (∀ s ∈ c.seed, s.length = 32) ∧ c.tail.length ≤ 308 ∧ c.voters.length = 16 ∧ c.fields.length ≤ maxFields n
/-- The certificate with which the bytes begin. -/
def first (n : ℕ) (b : Bytes) : Option Cert := if h : ∃ c : Cert, c.Fits n ∧ c.bytes <+: b then some h.choose else none

/-- The bytes of N and of the bitmap of a list, and the number of set bits in the bitmap. -/
def head (n : ℕ) : ℕ := 2 + (n + 7) / 8
def ones (b : Bytes) : ℕ := (b.map fun x => ((List.range 8).filter x.val.testBit).length).sum
/-- The side certificate, the head of the list and the rest. -/
def cut (n : ℕ) (b : Bytes) : Option (Cert × Bytes × Bytes) := (first n b).bind fun c =>
  let rest := b.drop c.bytes.length
  if head n ≤ rest.length then some (c, rest.take (head n), rest.drop (head n)) else none
/-- The indices of the signers, if the bytes are a list of count signatures. -/
def signers (n count : ℕ) (l : Bytes) : Option (List ℕ) :=
  if h : ∃ c, Refine.Chain.Listed n count l c then some (h.choose.map (·.1)) else none

/-- The bytes have room for long keys, and begin with a set of f + 1 members. -/
def Helped (n : ℕ) (b : Bytes) : Prop :=
  long (faults n) ≤ b.length ∧ (∀ j ∈ parties b, j ≤ n) ∧ (parties b).length = faults n + 1
def next (n : ℕ) (b : Bytes) : ℕ := if Helped n b then long (faults n) else min b.length 32
/-- The places, 16 bytes apart, at which long keys could begin. -/
def starts (n : ℕ) (b : Bytes) : ℕ := if b = [] then 0 else (if Helped n b then 1 else 0) + starts n (b.drop 16)
termination_by b.length
decreasing_by simp only [← List.length_eq_zero_iff] at *; simp; omega
/-- The keys of count voters have the length of one long key for each such place, and of short keys for the rest. -/
def Plain (n count : ℕ) (b : Bytes) : Prop := b.length = 32 * count + starts n b * (long (faults n) - 32)
/-- For each of k signatures the next keys, zeros and the signature. -/
def spread (part n : ℕ) : (k : ℕ) → (fields signatures : Bytes) → Option Bytes
  | 0, _, _ => some []
  | k + 1, b, s => if part < next n b + 3309 then none else
    (spread part n k (b.drop (next n b)) (s.drop 3309)).map
      (b.take (next n b) ++ zeros (part - next n b - 3309) ++ s.take 3309 ++ ·)
def arrange (part n : ℕ) (body : Bytes) : Option Bytes := (cut n body).bind fun (c, h, s) =>
  (signers n (ones (h.drop 2)) (h ++ s)).bind fun who =>
    if (∀ j ∈ parties c.voters, j ≤ n) ∧ (c.seed.isSome → parties c.voters = who.map (· + 1) ∧ Plain n who.length c.fields) then
      (spread part n who.length c.fields s).map ({ c with fields := [] }.bytes ++ h ++ ·)
    else none

/-- The keys in a padded field: long ones if a byte behind the first 32 is not zero, and none if these have no room. -/
def kept (n : ℕ) (b : Bytes) : Bytes :=
  let len := if ∃ x ∈ b.drop 32, x ≠ 0 then long (faults n) else 32
  if len ≤ b.length then b.take len else []
/-- The keys and the signatures in k parts. -/
def gather (part n : ℕ) (seeded : Bool) : (k : ℕ) → (parts : Bytes) → Bytes × Bytes
  | 0, _ => ([], [])
  | k + 1, b =>
    ((if seeded then kept n (b.take (part - 3309)) else []) ++ (gather part n seeded k (b.drop part)).1,
      (b.take part).drop (part - 3309) ++ (gather part n seeded k (b.drop part)).2)
/-- The body in the order of the engine, if there is one part for each set bit of the bitmap. -/
def restore (part n : ℕ) (b : Bytes) : Option Bytes := (cut n b).bind fun (c, h, parts) =>
  if parts.length = ones (h.drop 2) * part then
    let r := gather part n c.seed.isSome (ones (h.drop 2)) parts
    some ({ c with fields := r.1 }.bytes ++ h ++ r.2)
  else none
/-- The bytes ahead of the list, if the certificate has no keys. -/
def before (n : ℕ) (b : Bytes) : Option ℕ := (cut n b).bind fun x => if x.1.fields = [] then some x.1.bytes.length else none

end Refine.ChainFields.Spec
