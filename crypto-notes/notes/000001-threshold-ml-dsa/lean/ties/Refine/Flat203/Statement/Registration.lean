import Refine.Flat.Statement.Framing
import Refine.Flat.Statement.Object
import Aggregate.Registered.Statement

/-! # The registered form: frames, registration and verdicts

This file names no code. It serves the two builds that check the registered form, each with its suite c of the model and
the tag in its labels. -/

noncomputable section
namespace Refine.Registration
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Compile Refine.Flat
open Aggregate.Registered (Coins In Claim Pairs frame countOf labelOf digestWords checked keyed register)
open Aggregate.Flat3 (Val cv)
open Aggregate.Flat (Addr addr)
open Aggregate.Flat.Ring (Stream)
open Aggregate.Iop.Fields (K)
open Aggregate.Reader (wordsOf cut)
open Refine.Aggregate (begun le bytesOf zeros)

variable {E : Type} [Field E] [Algebra K E] [Fintype E] (c : Coins E) [Fact (c.hw ≤ 8)]

/-- The label and the key of a call on a tree. Tree 0 is hashed under the name of the list. -/
def onTree (tag : String) : (Fin 8 → Word) ⊕ (Fin 8 → Word) → Bytes
  | .inl k => begun ("aggregate/flat-" ++ tag ++ "-tree") k
  | .inr n => begun ("aggregate/flat-" ++ tag ++ "-list") n
/-- The frames of the model's inputs. The first word of a list tells a name (0) from an identifier (1), and is not
hashed. The width is zero only at inputs that neither registration nor a check calls. -/
def cells (tag : String) : Framing (In c) where
  frame
    | (none, .keys l), _ => begun (if l.1.head? = some 0 then "aggregate/flat-name" else "aggregate/flat-id") 0 ++
      le 8 l.1.tail.length ++ bytesOf l.1.tail
    | (none, .round cls _ _ m), _ =>
      begun ("aggregate/flat-" ++ tag ++ "-key") 0 ++ le 4 m.1.length ++ [0, 0, cls, 0] ++ bytesOf m.1
    | (some k, .leaf tree index row), _ => onTree tag k ++ le 4 index ++ [0, tree] ++ le 2 row.1.length ++ bytesOf row.1
    | (some k, .node p left right), _ => onTree tag k ++ le 4 p.index ++ [p.height, p.tree] ++ le 2 (2 * c.hw) ++
      bytesOf (List.ofFn left ++ List.ofFn right)
    | (some (.inl k), .round cls i cv m), j => begun ("aggregate/flat-" ++ tag ++ "-round") k ++ le 4 m.1.length ++ le 2 i ++
      [cls, 0] ++ bytesOf (List.ofFn cv ++ List.replicate (zeros m.1.length) 0 ++ m.1) ++ le 4 j
    | _, _ => []
  width
    | (none, .keys l) => if l.1.head? = some 0 ∨ l.1.head? = some 1 then 8 else 0
    | (none, .round _ i cv _) => if i = 0 ∧ cv = 0 then 8 else 0
    | (some _, .leaf _ _ row) => if row.1.length < 2 ^ 16 then 8 else 0
    | (some _, .node p _ _) => if p.height = 0 then 0 else 8
    | (some (.inl _), .round ..) => 216
    | _ => 0

/-! ## Registration -/

/-- The pairs that the streams give. -/
def pairsOf (T : Addr → Stream) : Pairs := fun α => Aggregate.Flat.Ring.read (T α)
/-- The lists of keys that can be registered. -/
def Listable (keys : List Bytes) : Prop := 1 ≤ keys.length ∧ keys.length ≤ 2 ^ 14 ∧ ∀ pk ∈ keys, pk.length = 1952 ∧ Expands pk
/-- The list as a claim of the model. -/
def listOf (keys : List Bytes) : Claim := ⟨keys, ∅, [], []⟩
/-- The identifier of the header cb. -/
def idOf (G : In c → Val) (cb : List Word) : Bytes := bytesOf (List.ofFn (cv (G (none, .keys (cut (1 :: cb))))))
/-- cb is the header that the model's registration gives, under the hash G and the streams T. -/
def Registers (G : In c → Val) (T : Addr → Stream) (keys : List Bytes) (cb : List Word) : Prop :=
  let x := listOf keys
  let nm := cv (G (none, .keys x.hashes))
  ∃ root, Accepts G ((· = root) <$> keyed c 0 nm (register (F := frame c) ((x.listed (pairsOf T)).leaf x.n) 23 0)) ∧
    cb = x.header (List.ofFn nm ++ List.ofFn root)
/-- Coefficient z of column a of the registered list. -/
def columnOf (T : Addr → Stream) (keys : List Bytes) (a z : ℕ) : ℕ := let L := (listOf keys).listed (pairsOf T)
  if a < 148 then (L.row (z / 64) (a / 4) (64 * (a % 4) + z % 64)).val
  else (L.mat (if a < 212 then 0 else 1) (z / 64) (64 * ((a - 148) % 64) + z % 64)).val

/-! ## The check -/

variable (keys : List Bytes) (cb : List Word) (message o : Bytes)
/-- The count of keys that the header cb names, or zero if no list has that many. -/
def keysIn : ℕ := if countOf cb ≤ 2 ^ 14 then countOf cb else 0
/-- The statement and the proof. The words of the digest come first, and the header and the count of signers give their count. -/
def claimOf : Claim × List Word :=
  let x : Claim := ⟨keys, signersOf (keysIn cb) o, message, []⟩
  let d := digestWords (x.seen cb).n (x.seen cb).rounded
  ({ x with ct := (bodyOf (keysIn cb) o).take d }, (bodyOf (keysIn cb) o).drop d)
/-- The header has whole words, a count of 1 to 16,384 keys, the length that its first word gives, and the hash id. -/
def Headed (G : In c → Val) (id header : Bytes) : Prop := let cb := wordsOf header; let flag := (cb.getD 0 0).val / 2 ^ 32
  1 ≤ countOf cb ∧ countOf cb ≤ 2 ^ 14 ∧ flag ≤ 1 ∧
    header.length = 8 * (9 + c.hw + flag * ((((listOf []).seen cb).n * countOf cb + 63) / 64)) ∧ id = idOf c G cb
/-- The kinds of results. -/
inductive Outcome | header | unsupported | length | address | proof | accepted
/-- The first test that fails gives the outcome. The last one is the model's check. -/
def outcome (G : In c → Val) (id header : Bytes) : Outcome := let cb := wordsOf header
  let y := claimOf [] cb message o
  if ¬ Headed c G id header then .header else if 207 < message.length then .unsupported
  else if ¬ Laid (countOf cb) o then .length else if y.1.signers = ∅ then .unsupported
  else if ¬ Set.InjOn (labelOf cb (8 + c.hw) (y.1.seen cb).n) y.1.signers then .address
  else if Accepts G (checked c (fun j => (wordsOf id).getD j 0) (y.1.seen cb) (cb, y.2)) then .accepted else .proof

end Refine.Registration
