import MoulinUnaided.Proof.Whole.Top
/-! # The theorems on the whole protocol -/
namespace MoulinUnaided.Whole.Main

theorem unforgeable : Whole.Unforgeable := Whole.unforgeable
theorem fromKeyOnly : Whole.FromKeyOnly := Whole.fromKeyOnly
theorem secret : Whole.Secret := Whole.secret
theorem consistent : Whole.Consistent := Whole.consistent
theorem strong : Whole.Strong := Whole.strong
theorem witnesses : Whole.Witnesses := Whole.witnesses
theorem plays : Whole.Plays := Whole.plays
theorem cheap : Whole.Cheap := Whole.cheap
theorem ownCoins : Whole.OwnCoins := Whole.ownCoins
theorem tables : Whole.Tables := Whole.tables
theorem numbers : Whole.Numbers := Whole.numbers
end MoulinUnaided.Whole.Main
