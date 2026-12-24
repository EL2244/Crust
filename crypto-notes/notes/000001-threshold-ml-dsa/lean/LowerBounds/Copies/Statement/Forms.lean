import LowerBounds.Copies.Statement.Nonce
import LowerBounds.Copies.Statement.Count
/-! # Two bounds in closed form -/
namespace LowerBounds.Copies
open Classical Common Finset

/-- **Two challenges fix most of any share.** Let `c ≠ c'` have squared lengths at most 49, as challenges of ML-DSA-65 do. Then
`c - c'` vanishes at 42 at most of the 256 roots of `X^256 + 1` modulo `q`. So two responses on one nonce fix at least 214 of
the 256 values of each ring element of a share. -/
def FewRoots : Prop :=
  ∀ c c' : Fin 256 → ℤ, c ≠ c' → ∑ k, c k ^ 2 ≤ 49 → ∑ k, c' k ^ 2 ≤ 49 →
    #{m : Fin 256 | ∑ k : Fin 256, ((c k - c' k : ℤ) : Fq) * 1753 ^ ((2 * m.val + 1) * k.val) = 0} ≤ 42

/-- **With unbounded delays the count is linear**, at `T = f + 1`. Against every tied rule the scheduler blocks any number
`V < 0.35 (N - f)` of attempts, where `N - f` is one more than the number of silent parties. -/
def UnclockedLinear : Prop :=
  ∀ N f V : ℕ, f < N → 20 * V < 7 * (N - f) → ∀ rule : Rule (Fin N), (∀ h, Tied f 1 (rule h)) →
    ∃ R, Live (f + 1) R ∧ Blocks rule R V
end LowerBounds.Copies
