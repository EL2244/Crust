import LowerBounds.FewVectors.Statement
/-! # Sharings on two blocks: the least largest part

Theorem 1 of proofs/glaze-block-keys.md, in the linear Gaussian model of `LowerBounds/FewVectors`. The key and the parts are vectors of a real space, a variance is a squared length, and `hidden` is the least distance of the key
from what a *coalition* `J` of `T - 1` parties holds. The map `cut` gives each party its block, and `S_b` is the part of a set `S` in the block `b`, with `T_b` members. Blocks may have any sizes, and with an empty block
each sharing is two-block. `F₂` is `least`. It bounds the largest variance of one part. It does not bound `Sharing.factor`, which reads the mean over a set and can be smaller.

**The model.** A dealer draws correlated real vectors at no cost, in a space with one dimension for each coalition (2,042,975 at 17 of 25). Parts sum to the key exactly, or up to a public space (`Public`), and a coalition
sees no public key and no response. If both blocks have members and `T < N`, the pieces of `Approached` meet linear relations, so they are not independent draws, one for each piece (`Witness`, at 2 of 3). No claim draws
them from seeds or bounds the variance of a piece. The parts that signers hide under the key from seeds in section 2 of proofs/glaze-block-keys.md miss exact
sums by known values, so that key is no `Sharing`. No claim sets these parts
against `F₂` or places that key under `Public`.
**Beside proofs/glaze-block-keys.md.** A party may hold more than the span of its parts, so the views of that file are one case. In the proof `Γ` is the Gram
matrix of the directions that the coalitions lack, averaged over renamings inside the blocks. For a vector `a` in its range the form `aᵀ Γ⁺ a` is `x ⬝ a` for
each `x` with
`Γ x = a`, and it is written so. `Public` is not in that file.
**Outside:** all of Table 1 but `F₂` at 3 of 5, so its counts of parts, means, recursion and keys from seeds; the reduction of the program by symmetry; priced rows, terms across a cut, three blocks and several cuts; misses
seen under noise (`LowerBounds/Looks`), sets of more than `T` signers and smaller coalitions. At 17 of 25 the tree gives only `2.2103 ≤ F₂`, the least factor of
all sharings (`Witness`), where Table 1 prints the computed value 4.45. That a space and a distance describe Gaussian values and what a
coalition learns is the model. -/
noncomputable section
namespace Glaze.BlockKeys
open Finset Matrix LowerBounds.FewVectors
variable {N T k : ℕ} (cut : Fin N → Fin 2) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The members of `S` in the block `b`. -/
def side (S : Finset (Fin N)) (b : Fin 2) : Finset (Fin N) := {i ∈ S | cut i = b}
/-- A part reads `S` only through the signers in the block of the party that holds it. -/
def TwoBlock (s : Sharing ℝ E N T) : Prop := ∀ S S' : Sets N T, ∀ i ∈ S.1, side cut S.1 (cut i) = side cut S'.1 (cut i) → s.part S i = s.part S' i
/-- No part has a variance over `V`. -/
def Under (s : Sharing ℝ E N T) (V : ℝ) : Prop := ∀ S : Sets N T, ∀ i ∈ S.1, ‖s.part S i‖ ^ 2 ≤ V
/-- The vector `a_(S_b, i)` over coalitions: `1/|S_b \ J|` where `J` misses `i` and has fewer members in the block than `S`, and else 0. It is the mean product of a part with these directions. -/
def target (S : Sets N T) (i : Fin N) (J : Sets N (T - 1)) : ℝ :=
  if #(side cut J.1 (cut i)) < #(side cut S.1 (cut i)) ∧ i ∉ J.1 then (#(side cut S.1 (cut i) \ J.1) : ℝ)⁻¹ else 0
/-- A set, with its members renamed. -/
def moved (σ : Equiv.Perm (Fin N)) (J : Sets N k) : Sets N k := ⟨J.1.map σ.toEmbedding, (card_map _).trans J.2⟩
/-- Positive semidefinite, with diagonal at most 1, and invariant under permutations inside each block. -/
def Admits (Γ : Matrix (Sets N k) (Sets N k) ℝ) : Prop :=
  Γ.PosSemidef ∧ (∀ J, Γ J J ≤ 1) ∧ ∀ σ : Equiv.Perm (Fin N), (∀ i, cut (σ i) = cut i) → ∀ J J', Γ (moved σ J) (moved σ J') = Γ J J'
variable (T) in
/-- The numbers that bound all forms `aᵀ Γ⁺ a` for one such matrix, which holds all vectors in its range. -/
def values : Set ℝ := {F | ∃ Γ, Admits cut Γ ∧ ∀ S : Sets N T, ∀ i ∈ S.1, ∃ x, Γ *ᵥ x = target cut S i ∧ x ⬝ᵥ target cut S i ≤ F}
variable (T) in
/-- `F₂`, the least of them. -/
def least : ℝ := sInf (values T cut)

/-- **The bound.** The largest variance of a part is at least `F₂` times the least variance that the key keeps. -/
def Bound : Prop := ∀ (N T : ℕ) (cut : Fin N → Fin 2) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (s : Sharing ℝ E N T) (V : ℝ),
  1 ≤ T → T ≤ N → TwoBlock cut s → Under s V → least T cut * s.hidden ^ 2 ≤ V
/-- **The bound beside a public space.** It holds if parts, sums and the two-block condition hold up to a space `W` that each coalition sees, for a key at distance `r` or more from all views. -/
def Public : Prop := ∀ (N T : ℕ) (cut : Fin N → Fin 2) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E) (key : E)
  (held : Fin N → Submodule ℝ E) (part : Sets N T → Fin N → E) (r V : ℝ), 1 ≤ T → T ≤ N → 0 ≤ r → (∀ S, ∀ i ∈ S.1, part S i ∈ held i ⊔ W) → (∀ S, key - ∑ i ∈ S.1, part S i ∈ W) →
  (∀ J : Sets N (T - 1), ∀ w ∈ (⨆ j ∈ J.1, held j) ⊔ W, r ≤ ‖key - w‖) → (∀ S S' : Sets N T, ∀ i ∈ S.1, side cut S.1 (cut i) = side cut S'.1 (cut i) → part S i - part S' i ∈ W) →
  (∀ S : Sets N T, ∀ i ∈ S.1, ‖part S i‖ ^ 2 ≤ V) → least T cut * r ^ 2 ≤ V
/-- **It is attained.** Some matrix gives the least value, and some sharing meets it. -/
def Attained : Prop := ∀ (N T : ℕ) (cut : Fin N → Fin 2), 1 ≤ T → T ≤ N → IsLeast (values T cut) (least T cut) ∧
  ∃ s : Sharing ℝ (EuclideanSpace ℝ (Sets N (T - 1))) N T, TwoBlock cut s ∧ 1 ≤ s.hidden ∧ Under s (least T cut)
/-- Replicated pieces. The piece of a set `U` in a block is held by the others of the block. For sets `S` with `T_b = |U| + 1` it is split evenly among its holders in `S_b`. -/
def OnPieces (s : Sharing ℝ E N T) (piece : Fin 2 → Finset (Fin N) → E) : Prop :=
  (∀ i, s.held i = Submodule.span ℝ {piece (cut i) U | (U ⊆ side cut univ (cut i)) (_ : i ∉ U)}) ∧ ∀ S : Sets N T, ∀ i ∈ S.1, let Sb := side cut S.1 (cut i)
    s.part S i = ∑ U ∈ powersetCard (#Sb - 1) (side cut univ (cut i)) with i ∉ U, (#(Sb \ U) : ℝ)⁻¹ • piece (cut i) U
/-- **Pieces with correlated values approach it.** -/
def Approached : Prop := ∀ (N T : ℕ) (cut : Fin N → Fin 2) (ε : ℝ), 1 ≤ T → T ≤ N → 0 < ε → ε < 1 →
  ∃ (s : Sharing ℝ (EuclideanSpace ℝ (Sets N (T - 1))) N T) (piece : Fin 2 → Finset (Fin N) → EuclideanSpace ℝ (Sets N (T - 1))), OnPieces cut s piece ∧ TwoBlock cut s ∧ 1 ≤ s.hidden ∧ Under s (least T cut / (1 - ε))
/-- **`F₂` in the first row of Table 1**, 3 of 5 on blocks of 2 and 3, where it is printed as 1.77. -/
def ThreeOfFive : Prop := least 3 ![0, 0, 1, 1, 1] ∈ Set.Icc 1.769 1.771

end Glaze.BlockKeys
