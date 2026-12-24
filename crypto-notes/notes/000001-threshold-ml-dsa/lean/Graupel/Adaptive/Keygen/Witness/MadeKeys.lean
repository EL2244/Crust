import Graupel.Adaptive.Keygen.Statement.Made
/-! # Keys from the KEM: true capsules give one key, and a fall opens it

Both claims read single states, on a fixed function f in place of the oracle that makes keys. No claim here makes a fall, or shows
that a changed capsule gives unlike keys. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made.Control
open Classical Finset Function Common Common.Threshold Common.Channels
open Net (Seat)
open Rounds (Joint Move)
open RoundsKeyed (joint Book)
variable (T : ℕ) {N : ℕ} (J : Joint N) {E : Evaluator} (F : Primitives E) (n : ℕ) {K₀ : Type} (κ : Capsule K₀)

/-- The names that run i of party j holds once it is handed the capsules y. -/
def handed (d : Drawn n κ N) (f : K₀ × Label κ N → Key) (j : Seat N) (i : Fin n) (y : Seat N → κ.CT) :
    Prog (Move T (joint J (2 * n)) F ⊕ RoundsKeyed.Spot N) (Two (Move.Ans T _ F) RoundsKeyed.Spot.Ans) (Option (Party → RoundsKeyed.Naming (2 * n))) :=
  ((·.2.2 j i) <$> answer T J F n κ d 0 (.hand j i y) (.start _, fun _ _ => none)).via fun
    | .inl x => call (Sum.inl x) | .inr (.inl z) => call (Sum.inr z) | .inr (.inr z) => pure (f z)
def Each (p : ∀ (_ : ℕ) N (_ : Joint N) (E : Evaluator) (_ : Primitives E) n (K₀ : Type) (κ : Capsule K₀), Drawn n κ N → (K₀ × Label κ N → Key) →
    Seat N → Seat N → Fin n → Fin n → Prop) : Prop := ∀ T N J E F n K₀ κ d f a b i i', N ≤ 128 → a ≠ b → p T N J E F n K₀ κ d f a b i i'
/-- If each of two runs gets the capsule of the other, and both decapsulate rightly, then both hold one key. -/
def Agrees : Prop := Each fun T _ J _ F n _ κ d f a b i i' => ∀ y y', y b = (d.2 (b, i', a)).1 → y' a = (d.2 (a, i, b)).1 →
  κ.decaps (d.1 a).2 (y b) = (d.2 (b, i', a)).2 → κ.decaps (d.1 b).2 (y' a) = (d.2 (a, i, b)).2 →
  ∃ w w', handed T J F n κ d f a i y = pure (some w) ∧ handed T J F n κ d f b i' y' = pure (some w') ∧ w b.party = w' a.party
/-- The decapsulation key and the secret that a fall of a shows give its key with b, on each capsule that it was handed. -/
def Opens : Prop := Each fun T _ J _ F n _ κ d f a b i _ => ∀ y, ∃ w, handed T J F n κ d f a i y = pure (some w) ∧ let x := d.2 (a, i, b)
  w b.party = .inr (f (κ.decaps (d.1 a).2 (y b), b, a, y b, x.1) + f (x.2, a, b, x.1, y b))
end Graupel.Adaptive.Keygen.Made.Control
