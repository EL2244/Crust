import Graupel.Turns.Whole.Statement.Signer
/-! # Graupel with tokens: a private oracle for masks

Graupel's ideal signer masks z by an oracle on unlock strings. The signer with tokens never reads this oracle, so its
caller may as well get the values from an oracle of its own. -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Common
variable (E : Two.Sign.Engine)

/-- **Masks stay private.** The layer answers calls of the oracle for masks from a uniform oracle of its own. Every other
call goes below unchanged, and the output passes through. So no call of the caller searches for an unlock string. -/
def ownMasks : Layer (Public E) (Call.Reply E) Output (Public E) (Call.Reply E) Output where
  σ := Unit
  Z := Name × Party × Key
  V _ := Fine
  ν _ := unif Fine
  first i := pure (i, ())
  host
    | .ora (.inl (.inl (.inl (.hide τ j sd)))), s => .ask (.inr (τ, j, sd)) fun v => .ret (v, s)
    | x, s => .ask (.inl x) fun v => .ret (v, s)
  last o _ := pure o
end Graupel.Proof.Sign.Tokens
