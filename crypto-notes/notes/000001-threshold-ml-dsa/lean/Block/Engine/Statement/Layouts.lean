import Block.Engine.Statement.Network
import MoulinUnaided.Layout.Placing
/-! # The lists of pairs meet the caps

The condition `Layout.Fits` asks a block for a matrix of pairs of norm at most 4.2. A positive vector that the matrix stretches by
at most 4.2 in each place gives this bound. The lists of pairs of a block, of key generation and of resharing have such
vectors. The list of a block is written by its pattern. The script `code/calc/moulin/block.py` follows the rule of the
specification and prints the SHA3-256 hash of its list. This list has that hash, which no claim states. -/
noncomputable section
namespace MoulinBlock.Engine
open List (range range')
variable {G : Setup}

/-- The bound on the norm in `Layout.Fits` for a block. -/
def Layout.Narrow (L : Layout G) : Prop := ∀ a : Fin 656 → ℝ, ∑ k, (∑ k', L.mat k k' * a k') ^ 2 ≤ 4.2 ^ 2 * ∑ k, a k ^ 2
/-- A positive vector `v` with `B v ≤ 4.2 v` bounds the norm of the matrix `B` of pairs. -/
def NormFromVector : Prop := ∀ (G : Setup) (L : Layout G) (v : Fin 656 → ℝ), (∀ k, 0 < v k) →
  (∀ k, ∑ k', L.mat k k' * v k' ≤ 4.2 * v k) → L.Narrow

/-- The 725 pairs of a block: keys and masks in 21 full stacks and in 6 overflow stacks, masks and the copies of their
triple, 82 pairs of twin ciphertexts, and 373 squares. -/
def blockPairs : List (ℕ × ℕ) :=
  ((range 21).flatMap fun s => (range 3).flatMap fun g => (range 3).map fun l => (6 * s + l, 6 * s + 3 + g)) ++
  ((range 6).flatMap fun s => (range 3).map fun l => (126 + 4 * s + l, 129 + 4 * s)) ++
  ((range 21).flatMap fun s => (range 3).map fun g => (6 * s + 3 + g, 150 + 3 * (s / 6) + g)) ++
  ((range 82).map fun t => (162 + 2 * t, 163 + 2 * t)) ++
  ([124, 125, 147, 148] ++ (range 42).map (242 + 2 * ·) ++ range' 325 327).map fun j => (j, j)
/-- The number of ciphertexts and the pairs of each task. Key generation and resharing keep those of shorter sessions. -/
def Task.listed (t : Task G) : ℕ × List (ℕ × ℕ) := match t.kind with
  | .make _ => (6, MoulinUnaided.Layout.Kind.keygen.pairs) | .batch .. => (652, blockPairs)
  | .hand .. => (5, MoulinUnaided.Layout.Kind.reshare.pairs)
/-- As in the specification, blocks take the constants of a block, and key generation and resharing do not. -/
def Task.isBlock (t : Task G) : Bool := t.kind matches .batch ..
/-- The layout has the ciphertexts and pairs of its task. -/
def Layout.Lists (L : Layout G) (t : Task G) : Prop := (L.cts, L.pairs.map fun p => (p.1.val, p.2.val)) = t.listed
/-- A layout with these lists meets the conditions on pairs and has norm at most 4.2. So the premise `Rules.Ok` can be met
with these lists and the constants of the specification, here by programs that stop at once with no output. -/
def ListsFit : Prop := blockPairs.length = 725 ∧
  (∀ (G : Setup) (t : Task G) (L : Layout G), L.Lists t →
    (L.pairs.length ≤ 728 ∧ L.pairs.Nodup ∧ ∀ p ∈ L.pairs, p.1 ≤ p.2 ∧ p.2.val < L.cts) ∧ L.Narrow) ∧
  ∀ (G : Setup) nb, ∃ ρ : Rules G, ρ.nb = nb ∧ ρ.Ok ∧ ∀ t, (ρ.lay t).Lists t ∧ (ρ.lay t).block = t.isBlock
/-- **Control.** With one triple of copies for all 21 stacks, the norm exceeds 4.2. -/
def OneTripleFails : Prop := ∀ (G : Setup) (L : Layout G), (∀ s < 21, ∀ g < 3, (∀ l < 3,
  (Fin.ofNat 656 (6 * s + l), Fin.ofNat 656 (6 * s + 3 + g)) ∈ L.pairs) ∧
    (Fin.ofNat 656 (6 * s + 3 + g), Fin.ofNat 656 (150 + g)) ∈ L.pairs) → ¬ L.Narrow
end MoulinBlock.Engine
