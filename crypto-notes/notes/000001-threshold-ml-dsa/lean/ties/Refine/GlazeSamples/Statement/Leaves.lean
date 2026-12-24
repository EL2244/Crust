import Rust.GlazeSamplesSetup.Funs
import Refine.GlazeSamples.Statement.Vector
/-! # What the leaves of a tree give, and the sums over leaves (step 6 of section 5 of specs/glaze-lasting-samples.md) -/
noncomputable section
namespace Refine.GlazeSamples.Leaves
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (read)
open Glaze (Flow)
open GlazeLasting (IsPrefix prefixOf turbo)
open MoulinUnaided.Ring (big)
open MoulinUnaided.Engine (gauss)
open _root_.Refine.GlazeSamples.Vector (after)

def label (sid : Bytes) (prover verifier use : ℕ) : Bytes := prefixOf "glaze-samples/tree-leaf" [sid, le 1 prover ++ le 1 verifier ++ le 1 use]
/-- The number in part m of the first 192 bytes, and entry i of the vector, from two draws on the bytes after them. -/
def mask (f : Flow) (m : ℕ) : ℤ := number (read f (48 * m) 48)
def entry (f : Flow) (i : ℕ) : ℤ := gauss 13.2 155 (after f 192) (2 * i) + 10 * gauss 13.2 155 (after f 192) (2 * i + 1)
/-- The stream of node y, under its name. -/
def stream (pre nodes : Bytes) (names : List ℕ) (y : ℕ) : Flow := turbo pre names[y]! ((nodes.drop (32 * y)).take 32)
/-- The sums hold these vectors over the integers and these residues. -/
def SumsAre (s : setup.leaves.Sums) (long masks : List ℤ) : Prop :=
  (show alloc.vec.Vec I32 from s.long).val.map (·.val) = long ∧ Bigs (show alloc.vec.Vec _ from s.masks).val masks

/-- **The sums over leaves are those of the text**, for up to 1,024 nodes, 2^20 entries and weights up to 1,024 in size, where no sum of vectors passes 32 bits. -/
class Laws : Prop where
  label : ∀ (sid : Array U8 64#usize) (p v : Usize) (u : U8), setup.leaves.label sid p v u ⦃ x => IsPrefix x (label (bytes sid.val) p.val v.val u.val) ⦄
  residue : ∀ b : Slice U8, 48 ≤ b.length → setup.leaves.residue b ⦃ r => big r = (number ((bytes b.val).take 48) : ℤ) % Q2 ⦄
  empty : setup.leaves.Sums.empty ⦃ s => SumsAre s [] [] ⦄
  sums : ∀ {K : Usize} {p pre} (nodes : Slice U8) (names : Slice U64) (weights : Slice (Array I32 K)) (count : Usize) out, IsPrefix p pre → K.val ≤ 2 ^ 10 → count.val ≤ 2 ^ 20 →
    names.length ≤ 2 ^ 10 → 32 * names.length ≤ nodes.length → names.length ≤ weights.length → (∀ a ∈ weights.val, ∀ w ∈ a.val, |w.val| ≤ 2 ^ 10) →
    let f := stream pre (bytes nodes.val) (nats names.val); let w (k y : ℕ) : ℤ := (weights.val[y]!.val[k]!).val
    setup.leaves.sums p nodes names weights count out ⦃ r => ∀ k, ∀ s ∈ r.val[k]?, SumsAre s
      ((List.range count.val).map fun i => ∑ y ∈ range names.length, w k y * entry (f y) i)
      ((List.range 4).map fun m => (∑ y ∈ range names.length, w k y * mask (f y) m) % Q2) ⦄

def Claim : Prop := ∀ [GlazeLasting.Sponges.Laws] [Wide.Laws] [Vector.Laws], Laws

end Refine.GlazeSamples.Leaves
