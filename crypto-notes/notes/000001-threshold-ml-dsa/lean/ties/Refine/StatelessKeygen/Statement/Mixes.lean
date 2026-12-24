import Refine.StatelessKeygen.Statement.Seeds
/-!
# A seed reads each contribution

The claim is on the specification alone. The seed of the set that lacks party l reads each contribution, and a party's pair key reads the peer's part:
other parts give another value, short of a collision of G', cut to 32 bytes, on the two inputs named. The list, kd0 and the party's own part stay fixed. That the parts stay hidden is outside.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical

/-- Two unequal inputs agree in the first 32 bytes of G' under the purpose p. -/
def Calls.Meet (C : Calls) (p : String) (x y : Bytes) : Prop := x ≠ y ∧ (C.G p x).take 32 = (C.G p y).take 32
/-- The contributions to the set that lacks l, each after the number of its dealer. -/
def parts (L : Listed) (h : Held) (l : ℕ) : Bytes := (L.filter (·.src ≠ l)).flatMap fun g => n4 g.src ++ h.get (g.src, l)
/-- **Seeds and pair keys read their parts.** -/
structure Mixes : Prop where
  seed : ∀ (E : Setting) kd0 L h h' l, (∀ x, (h.get x).length = 32 ∧ (h'.get x).length = 32) → E.setSeed kd0 L h l = E.setSeed kd0 L h' l →
    (∀ g ∈ L, g.src ≠ l → h.get (g.src, l) = h'.get (g.src, l)) ∨
      E.Meet "set-seed" (kd0 ++ n4 l ++ parts L h l) (kd0 ++ n4 l ++ parts L h' l)
  pair : ∀ (E : Setting) kd0 σ s s' j i, ∀ x ∈ s i, ∀ y ∈ s' i, i ≠ j → E.pairKey kd0 σ s j i = E.pairKey kd0 σ s' j i →
    x.p = y.p ∨ if j < i then E.Meet "pair-key" (kd0 ++ (E.part σ i ++ x.p)) (kd0 ++ (E.part σ i ++ y.p))
      else E.Meet "pair-key" (kd0 ++ (x.p ++ E.part σ i)) (kd0 ++ (y.p ++ E.part σ i))

end Refine.StatelessKeygen
