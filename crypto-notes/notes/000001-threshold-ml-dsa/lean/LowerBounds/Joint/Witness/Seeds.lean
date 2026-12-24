import LowerBounds.Joint.Witness.Stock

/-! # A helper that meets the premises of the bound on free seeds

The two sides hold uniform residues modulo 4, and a helper who knows both says in which half their sum lies. The shares then add
up to 0 or 1, hidden in full from both sides, at one bit from the helper, which is `log₂(4/2)`. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Witness

/-- The half in which the sum lies. -/
def half (ω : Unit × ZMod 4 × ZMod 4 × Unit) : Bool := 2 ≤ (ω.2.1 + ω.2.2.1).val

/-- The one step. -/
def tell : List (Cast Unit (ZMod 4) (ZMod 4) Unit Bool) := [.helper fun ω _ => half ω]

/-- The first share. -/
def lower (x : ZMod 4) (t : List Bool) : ZMod 4 := if t = [true] then x - 2 else x

theorem helper_meets :
    let w (_ : Unit × ZMod 4 × ZMod 4 × Unit) : ℝ := 1 * (1 / 4 * (1 / 4 * 1))
    let τ := Cast.transcript tell
    let Y (ω : Unit × ZMod 4 × ZMod 4 × Unit) : ZMod 4 := lower ω.2.1 (τ ω) + ω.2.2.1
    Cast.helped tell = 1 ∧ (∀ ω, Y ω ∈ ({0, 1} : Finset (ZMod 4))) ∧
    condEnt w (fun ω => (ω.1, ω.2.1, τ ω)) Y = 1 ∧ condEnt w (fun ω => (ω.1, ω.2.2.1, τ ω)) Y = 1 := by
  intro w τ Y
  let β : Unit × ZMod 4 × ZMod 4 × Unit → Fin 2 := fun ω => if Y ω = 0 then 0 else 1
  let enc : Fin 2 → ZMod 4 := fun b => if b = 0 then 0 else 1
  let d : Fin 2 → Unit × ZMod 4 × ZMod 4 × Unit → ZMod 4 := fun b ω => if b = 0 then 0 else 1 - 2 * Y ω
  have eY : Y = fun ω => enc (β ω) := funext (by decide)
  have i2 : ∀ b, Involutive fun ω : Unit × ZMod 4 × ZMod 4 × Unit => (ω.1, ω.2.1, ω.2.2.1 + d b ω, ω.2.2.2) := by
    unfold Involutive; decide
  have i1 : ∀ b, Involutive fun ω : Unit × ZMod 4 × ZMod 4 × Unit => (ω.1, ω.2.1 + d b ω, ω.2.2.1, ω.2.2.2) := by
    unfold Involutive; decide
  have w1 : ∑ ω, w ω = 1 := by simp [w]; norm_num
  refine ⟨rfl, by decide, ?_, ?_⟩ <;> rw [eY]
  · simpa using condEnt_of_shifts (fun _ => by norm_num [w]) w1 _ β enc (by decide) (fun b => (i2 b).toPerm)
      (fun _ _ => rfl) (by simp only [Involutive.coe_toPerm]; decide) (by simp only [Involutive.coe_toPerm]; decide)
  · simpa using condEnt_of_shifts (fun _ => by norm_num [w]) w1 _ β enc (by decide) (fun b => (i1 b).toPerm)
      (fun _ _ => rfl) (by simp only [Involutive.coe_toPerm]; decide) (by simp only [Involutive.coe_toPerm]; decide)

end LowerBounds.Joint.Witness
