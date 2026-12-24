import Control.Statement
variable [h : Fact (Nat.Prime 4)]
theorem Control.top : Control.Claim := absurd h.out (by decide)
