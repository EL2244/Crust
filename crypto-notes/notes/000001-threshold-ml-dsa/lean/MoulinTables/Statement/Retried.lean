import MoulinTables.Statement.Two.Claims
import MoulinTables.Statement.Rate

/-! # Frazil: a key that is drawn until it passes its test

In the games a key is drawn once, and the adversary loses if it fails its test. Holders draw again instead. If failed draws show nothing that bears on the next one, the key has the law of a stock key given that it passes, and the chance of a forgery
grows by at most the inverse of the share of keys that pass. Lean shows a share of 0.66, which is 0.6 bit. The proof in proofs/serac-large-keys.md gives 0.98, which is 0.03 bit. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset

/-- A stock key, given that it passes its test. -/
def passingKey : PMF Key := given (ideal Stock.key) fun key => KeyTest key.2
/-- `game` under such a key. -/
def gameRetried {p : Profile} (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample passingKey
  let (((msg, s), B), _) ← (around C C' Q A).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)
/-- The same in two rounds. -/
def Two.gameRetried {p : Two.Profile} (C C' : Finset p.Party) (Q : ℕ) (A : Two.Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample passingKey
  let (((msg, s), B), _) ← (Two.around C C' Q A).serve (Two.keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)
/-- **The price of drawing again,** in both forms. -/
def Retried : Prop := 0.66 ≤ keyShare ∧
  (∀ (p : Profile) (C C' : Finset p.Party) Q A, keyShare * Pr (gameRetried C C' Q A) ≤ Pr (game C C' Q A)) ∧
  ∀ (p : Two.Profile) (C C' : Finset p.Party) Q A, keyShare * Pr (Two.gameRetried C C' Q A) ≤ Pr (Two.game C C' Q A)

end MoulinTables
