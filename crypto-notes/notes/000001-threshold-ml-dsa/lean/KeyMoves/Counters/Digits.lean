import KeyMoves.Bytes.Witness.Suite
/-! # The digits of a number in the toy suite -/
namespace KeyMoves.Counters
open KeyMoves.Bytes.Witness

/-- **Digits.** Each count from the number on gives the same bytes. -/
theorem digits_same : ∀ n m d : ℕ, d ≤ n → d ≤ m → digits n d = digits m d
  | n, m, 0, _, _ => by cases n <;> cases m <;> rfl
  | n + 1, m + 1, d + 1, hn, hm => congrArg (Fin.ofNat 256 (d + 1) :: ·) (digits_same n m ((d + 1) / 256) (by omega) (by omega))
end KeyMoves.Counters
