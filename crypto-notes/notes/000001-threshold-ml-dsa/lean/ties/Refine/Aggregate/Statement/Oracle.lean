import Refine.Aggregate.Statement.Values

/-! # The outer hash on SHA-512

The model calls one hash G, from inputs with a structure to values of 110 words. The code writes each input out as bytes
and calls SHA-512, once for each block of eight words that it reads. -/

namespace Refine.Aggregate
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader
open Aggregate.Iop.Entries (Bytes)

/-- The inputs of G: an optional key, and a key list, a round of the transcript, a leaf or a node. -/
abbrev In : Type := Option (Fin 8 → Word) × Cell Srt
/-- The outputs of SHA-512, and the functions that may stand for it. -/
abbrev Block : Type := Array U8 64#usize
@[inherit_doc Block]
abbrev Sha : Type := Slice U8 → Block

/-- The low n bytes of x, lowest first. -/
def le (n x : ℕ) : Bytes := (List.range n).map fun i => .ofNat 256 (x / 256 ^ i)
def bytesOf (ws : List Word) : Bytes := ws.flatMap fun w => le 8 w.val
/-- The first 128 bytes of a call: its label, filled with zeros, and its key. -/
def begun (label : String) (key : Fin 8 → Word) : Bytes :=
  (label.toList.map fun c => Fin.ofNat 256 c.toNat).rightpad 64 0 ++ bytesOf (List.ofFn key)
/-- The zero words before a message of m words. -/
def zeros (m : ℕ) : ℕ := match (9 + m) % 16 with | 14 => 3 | 15 => 2 | 0 => 1 | _ => 0

/-- The bytes that give block j of the value at an input. -/
def frame : In → ℕ → Bytes
  | (none, .keys l), _ => begun "aggregate/id" 0 ++ le 8 l.1.length ++ bytesOf l.1
  | (none, .round cls _ _ m), _ => begun "aggregate/outer-key" 0 ++ le 4 m.1.length ++ [0, 0, cls, 0] ++ bytesOf m.1
  | (some k, .leaf tree index row), _ =>
    begun "aggregate/outer-tree" k ++ le 4 index ++ [0, tree] ++ le 2 row.1.length ++ bytesOf row.1
  | (some k, .node p left right), _ =>
    begun "aggregate/outer-tree" k ++ le 4 p.index ++ [p.height, p.tree, 8, 0] ++ bytesOf (List.ofFn left ++ List.ofFn right)
  | (some k, .round cls i cv m), j => begun "aggregate/outer-round" k ++ le 4 m.1.length ++ le 2 i ++ [cls, 0] ++
    bytesOf (List.ofFn cv ++ List.replicate (zeros m.1.length) 0 ++ m.1) ++ le 4 j
  | _, _ => []
/-- How many words of the value come from SHA-512. It is zero at inputs that a check never calls. -/
def width : In → ℕ
  | (none, .keys _) => 8
  | (none, .round _ i cv _) => if i = 0 ∧ cv = 0 then 8 else 0
  | (some _, .leaf _ _ row) => if row.1.length < 2 ^ 16 then 8 else 0
  | (some _, .node p _ _) => if p.height = 0 then 0 else 8
  | (some _, .round ..) => 110
  | _ => 0

/-- Bytes as a Rust slice. No frame reaches the cut at 2^31 bytes. -/
def slice (b : Bytes) : Slice U8 :=
  .from ((b.take (2 ^ 31)).map fun x => ⟨.ofNat _ x.val⟩) (by have := Usize.cMax_bound; simp; scalar_tac)
/-- Word i of a block. -/
def wordAt (d : Block) (i : ℕ) : Word := (wordsOf (bytes d.val)).getD i 0
/-- G gives the words that h gives on the frames. -/
def Frames (h : Sha) (G : In → Val) : Prop :=
  ∀ c (w : Fin 110), w.val < width c → G c w = wordAt (h (slice (frame c (w.val / 8)))) (w.val % 8)

end Refine.Aggregate
