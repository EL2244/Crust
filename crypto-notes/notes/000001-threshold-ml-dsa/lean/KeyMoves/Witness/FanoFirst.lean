import KeyMoves.Witness.FanoTools
import KeyMoves.Witness.Instance

/-! # A first key on an own set-up: the changed step and the course -/
namespace KeyMoves.Witness
open Finset Function Common

/-- The steps of the model, but a place stores a first key on each kind of set-up. -/
def firstAny (T : Sorts) (D : Design T) (C : Picks T) (k : ℕ → T.V) (x : Act T) (st : State T) : Step T := match x with
  | .keepFirst p g => do
    let (K, j) ← st.seat D p; let x := st.place p; let b ← some? (st.births g)
    guard (x.gen.isNone ∧ b.K = K ∧ (b.dealer = false → b.L = K.all ∧ ∃ s ∈ x.setups (suOf D K b.kind b.L b.heard b.list), s.admitted = true))
    pure ([], st.put p { x with firsts := update x.firsts (b.kid D g) (some (g, b.point D C (k g) j)) })
  | x => step D C k x st

namespace FirstOnOwn
abbrev D := design [6, 7]
abbrev K := com 0 0 7
/-- What the adversary names at the birth, of degree 3. -/
def zero : List (F × F) := [0, (3, 4), (8, 9), (1, 2)]
/-- A set-up on the Fano plane, with the birth of a key on it. -/
def born : Script T₀ (Birth T₀) := do
  enterAll D K
  let z ← setUp D K .own K.all K.all
  pure ⟨K, .own, K.all, z.heard, z.list, false, zero⟩
/-- Genesis and a whole set-up among the five honest lines follow. The result holds both names and all seeds of the whole set-up. -/
def course : Script T₀ (ℕ × ℕ × (Finset ℕ → Key T₀)) := do
  let G ← firstKey D (← born) 1 (5, 7)
  let z ← setUp D K .whole {1, 2, 3, 4, 5} {1, 2, 3, 4, 5}
  let st ← look
  pure (G.kid, z.su D, fun U => (((st.place ((rising (K.all \ U)).headD 0)).setups (z.su D)).map (·.node U)).getD (.own 0))
def ran := course.run (world (firstAny T₀ D (picks D))) (·.1) 0 ({}, 0)
@[irreducible] def acts : List (Act T₀) := (ran.map (·.2.2)).getD []
@[irreducible] def names : ℕ × ℕ × (Finset ℕ → Key T₀) := (ran.map (·.1)).getD (0, 0, fun _ => .own 0)
@[irreducible] def members : List (Finset ℕ) := (D.forest K .whole {1, 2, 3, 4, 5}).members
/-- The point of line `j`. The hidden seed is that of the lines 2, 6 and 7. -/
def point (key : F × F) (j : ℕ) : F × F := poly zero (rings.pt j) + rings.off {2, 6, 7} j • key
def last : List (Act T₀) := [1, 2, 3, 4].map (.bare · names.1 names.2.1)
/-- The third difference, which is zero on polynomials of degree 2. -/
def third {M : Type} [AddCommGroup M] [Module F M] (y : ℕ → M) : M := y 1 - (3 : F) • y 2 + (3 : F) • y 3 - y 4
def keyFrom (d : F × F) : F × F := (14 : F) • (d - third fun j => poly zero (rings.pt j))
/-- The adversary compares the key with what the third difference of four bare values gives. -/
def test (os : List (List (Val T₀))) : Prop := keyFrom (third fun j => vec (os.getD (j - 1) [])) = (5, 7)
abbrev Set (st : State T₀) (key : F × F) : Prop := ∀ j ∈ [1, 2, 3, 4], Loads D st j names.1 names.2.1 j .whole members names.2.2 (point key j)

set_option maxRecDepth 100000 in
theorem real_set : (∃ z ∈ quiet (world (firstAny T₀ D (picks D))) acts ({}, 0), Set z.1 (5, 7)) ∧
    ∀ o ∈ [Act.opensCoin, Act.weighs, Act.tests], acts.countP o = 0 ∧ last.countP o = 0 := by decide +kernel
end FirstOnOwn

end KeyMoves.Witness
