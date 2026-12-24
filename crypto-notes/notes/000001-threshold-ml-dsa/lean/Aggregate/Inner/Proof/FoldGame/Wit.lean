import Aggregate.Outer.Proof.MessageClaim.Wit
/-! # The fold of claims in the security game: hash values for a chain

This module defines `val`, hash values for chains in the security game for the fold of claims (section 8 of specs/aggregate-proof-system.md), and shows that the
first 64 of them are distinct. A value is a pair of elements of the field of 2^256 elements. -/

open Classical Aggregate.Iop.MessageClaim Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.FoldGame

/-- The hash value given to input `i` of the hash in the honest chain. Its first component is the element of `E4` numbered
`i` mod 64 under a fixed numbering of the 2^256 elements, and its second component is zero. The values for `i` below
64 are distinct. -/
noncomputable def val (i : ℕ) : E4 × E4 :=
  ((Fintype.equivFinOfCardEq card_E4).symm ⟨i % 64, lt_of_lt_of_le (Nat.mod_lt _ (by norm_num))
    (Nat.pow_le_pow_right (n := 2) (by norm_num) (by norm_num : 6 ≤ 256))⟩, 0)

theorem val_inj {i j : ℕ} (hi : i < 64) (hj : j < 64) (h : val i = val j) : i = j := by
  have := congrArg Fin.val ((Fintype.equivFinOfCardEq card_E4).symm.injective (congrArg Prod.fst h))
  simp only at this
  omega

end Aggregate.Iop.FoldGame
