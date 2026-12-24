import Refine.Flat203.Proof.Opening
import Refine.Aggregate.Proof.OracleBytes
/-! # What the code's calls on rounds and trees need of the model's hash -/
noncomputable section
namespace Refine.Flat203
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Compile Aggregate.Flat3
open Refine.Aggregate (Sha begun le bytesOf zeros slice wordAt)
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes)
open Aggregate.Reader (Nw)

/-- The bytes of a round before the number of the block. -/
def roundBytes (label : String) (k : Fin 8 → Word) (cls : Cls) (i : ℕ) (cv : Fin 8 → Word) (m : List Word) : Bytes :=
  begun label k ++ le 4 m.length ++ le 2 i ++ [cls, 0] ++ bytesOf (List.ofFn cv ++ List.replicate (zeros m.length) 0 ++ m)
/-- The bytes of a row (height 0) or a node. -/
def treeBytes (label : String) (k : Fin 8 → Word) (tree height : Fin 256) (index : ℕ) (body : List Word) : Bytes :=
  begun label k ++ le 4 index ++ [height, tree] ++ le 2 body.length ++ bytesOf body
/-- The bytes that give the key of a proof, and those of a call on a list of words with no key. -/
def keyBytes (label : String) (cls : Cls) (m : List Word) : Bytes :=
  begun label 0 ++ le 4 m.length ++ [0, 0, cls, 0] ++ bytesOf m
@[inherit_doc keyBytes]
def listBytes (label : String) (m : List Word) : Bytes := begun label 0 ++ le 8 m.length ++ bytesOf m
/-- The eight words that h gives on the bytes b. -/
def eight (h : Sha) (b : Bytes) : Fin 8 → Word := fun i => wordAt (h (slice b)) i

variable [F : Frame] (h : Sha) (label : String) (k : Fin 8 → Word) (g : Cell Srt → Val)
/-- The values of g at rounds are those of h under the label and the key. -/
def RoundsBy : Prop := ∀ (cls : Cls) (i : RoundNumber) (cv : Fin 8 → Word) (m : Words Nw) (w : Fin 216),
  g (.round cls i cv m) w = wordAt (h (slice (roundBytes label k cls i cv m.1 ++ le 4 (w.val / 8)))) (w.val % 8)
/-- The digests of g in one tree are those of h under the label and the key. -/
def TreeBy (tree : Compile.Tree) : Prop :=
  (∀ (index : Index) (row : Words Nw), row.1.length < 2 ^ 16 → ∀ j : Fin F.hw,
    dig (g (.leaf tree index row)) j = wordAt (h (slice (treeBytes label k tree 0 index row.1))) j) ∧
  ∀ (height : Fin 256) (index : Index) (left right : Dig), height ≠ 0 → ∀ j : Fin F.hw,
    dig (g (.node ⟨tree, height, index⟩ left right)) j =
      wordAt (h (slice (treeBytes label k tree height index (List.ofFn left ++ List.ofFn right)))) j

end Refine.Flat203
