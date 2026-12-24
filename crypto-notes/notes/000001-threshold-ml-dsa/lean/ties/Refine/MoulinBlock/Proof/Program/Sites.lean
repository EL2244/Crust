import Refine.MoulinBlock.Proof.Program.Rows
import Refine.MoulinBlock.Proof.Program.Meaning
/-! # What the sets of rows note and keep -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout

variable (V : View) (R : Run)
/-- The place among all opened values at which the label l of ls opened. -/
def spotOf (ls : List Lab) (l : Lab) : ℕ := (shownOf V.k).length + ls.idxOf l
/-- The set notes where the ties of its masks and the links of its keys opened, for those among ls. -/
structure Carried (S : mac.Placed) (n w : ℕ) (ρ : ℕ → RowId) (ls : List Lab) : Prop extends Sited V.k S n w ρ where
  tie : ∀ r < n, ∀ i < w, let l := Lab.tie (maskAt (ρ r) i)
    S.carried.val[r * w + i]!.val = if l ∈ ls then spotOf V ls l else U32.max
  link : ∀ r < n, ∀ u < span V.k w, 0 < u → ∀ j : Fin 3, let l := Lab.tie (.key (ρ r) (.ofNat _ u) j)
    l ∈ ls → S.links.val[span V.k w * r + u]!.val + j = spotOf V ls l
/-- The same for all sets of the session. -/
def AllCarried (sets : List mac.Placed) (ls : List Lab) : Prop :=
  List.Forall₂ (fun S x => Carried V S x.1 x.2.1 x.2.2 ls) sets setsOf
/-- No label of ms is a tie to a mask or a key of a row. -/
def NoRows (ms : List Lab) : Prop := (∀ r i, Lab.tie (.mask r i) ∉ ms) ∧ ∀ r u l, Lab.tie (.key r u l) ∉ ms
/-- The rows ρ as the run keeps them. -/
def rowsAt (n w : ℕ) (ρ : ℕ → RowId) : RowsOf n w where
  key r := coords.symm fun l => ev V.k (alpha (ρ r) l) R.σ
  mask r i := ev V.k (Block.Joined.Layout.cell (maskAt (ρ r) i)) R.σ
  tie r i := V.tie (maskAt (ρ r) i)
  mac r i := coords.symm fun l => ev V.k (V.rowProd (ρ r) l (.ofNat _ i)) R.σ
end Refine.MoulinBlock.Prog
