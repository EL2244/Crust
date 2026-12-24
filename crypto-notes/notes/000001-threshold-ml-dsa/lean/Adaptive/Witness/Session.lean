import Adaptive.Statement.Session

/-! The hypotheses of the claim on sessions can be met, and the bound on corruptions is needed. -/

namespace Adaptive.Witness

open Session

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Three parties at the points 1, 2, 3 of the field of five elements, all signing, with threshold 2 and a core of two. -/
def three : Setting 3 Unit (ZMod 5) (ZMod 5) (ZMod 5) Bool where
  point i := (i.1 + 1 : ℕ)
  signers _ := Finset.univ
  core _ := 2
  commit b := if b then 2 else 0
  respond b := if b then 1 else 0

theorem three_fits : Function.Injective three.point ∧ (∀ i, three.point i ≠ 0) ∧ 1 ≤ 1 ∧ 1 ≤ 3 ∧
    ∀ ℓ, (three.signers ℓ).card = 1 + three.core ℓ ∧ 1 < (three.signers ℓ).card := by
  refine ⟨by decide, by decide, by decide, by decide, fun _ => by simp [three]⟩

/-- Party 0 is corrupted, and then party 1. -/
def twoFall : Env (Act 3 Unit (ZMod 5) (ZMod 5)) (Out Unit (ZMod 5) (ZMod 5) Bool)
  | [] => .corrupt 0
  | _ => .corrupt 1

/-- The last output holds a share. -/
def GotShare : List (Act 3 Unit (ZMod 5) (ZMod 5) × Out Unit (ZMod 5) (ZMod 5) Bool) → Prop
  | (_, .state (some _) _) :: _ => True
  | _ => False

/-- Past the bound the real system shows a second share, and the simulator has none. -/
theorem bound_needed (s : ZMod 5) :
    (∀ t, GotShare (view (real (d := 1) three s) twoFall t 2)) ∧
      ∀ t, ¬ GotShare (view (ideal (m := 1) (d := 1) three s) twoFall t 2) := by
  refine ⟨fun t => trivial, fun t => ?_⟩
  simp [view, twoFall, ideal, simulator, order, nth, GotShare]

end Adaptive.Witness
