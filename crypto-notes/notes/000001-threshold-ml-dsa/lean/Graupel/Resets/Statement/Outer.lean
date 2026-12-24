import Graupel.Resets.Statement.Game
/-! # Graupel under copies: the reductions to the PRF and to the hash

Both reductions run the whole game, as the static ones do (Reductions.Outer). They differ from it in how the calls of the
processes' code are answered. A supplied string is a part of an input of the PRF, so it passes to the problem unchanged. -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common
open Common (Layer Nothing)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The reduction to the PRF keeps the random oracles as its own. It asks the problem for each value under a key that no
corrupt party holds, and it returns the game's verdict. -/
def toPrf (k : Count) : Layer (Given E) Move.Reply (Bytes × Sig) Unit PrfCall.Ans Bool :=
  let ora (z : Oracle) : Prog (PrfCall ⊕ Oracle) (Two PrfCall.Ans Oracle.Ans) z.Ans := call (Sum.inr z)
  { σ := World E × Unit, Z := Oracle, V := Oracle.Ans, ν := Oracle.dist
    first _ := (fun y => (y.1, y.2, ())) <$> opening F T N C ora
    host := hosting C ora fun p x u => (·, u) <$> match x with
      | .oracle z => ora z
      | .hash x => pure (F.hash x)
      | .prf j x => keyed F C (fun c => call (Sum.inl c)) p j x
    last f g := verdict F C ora k f g.1 }
/-- The reduction to the hash plays the game with random functions in place of the PRF under keys that no corrupt party
holds. It keeps all inputs that honest processes hashed, whole blocks among them, and at the end it searches them for a
collision. -/
def toCollision : Layer (Given E) Move.Reply (Bytes × Sig) Unit Nothing (Option (HashInput E × HashInput E)) :=
  let ora (z : Oracle) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr (Sum.inl z))
  { σ := World E × List (HashInput E), Z := Cell, V := Cell.Ans, ν := Cell.dist
    first _ := (fun y => (y.1, y.2, [])) <$> opening F T N C ora
    host := hosting C ora (listing F C ora fun c => call (Sum.inr (Sum.inr c)))
    last _ g := pure ((g.2 ×ˢ g.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) }
end Graupel.Resets
