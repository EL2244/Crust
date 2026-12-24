import Sponge.FiveGamesA
import Sponge.FiveBad
/-! The sponge is indifferentiable from five random oracles, up to about 2^254 calls. -/
namespace Threshold.Sponge.Five
open Skel
variable (L : Nat)

theorem step_eq (s : Sim) (p : PQ) : step L s p = s.step5 (capped L) p := by obtain ⟨_ | _, x⟩ := p <;> rfl
theorem joined_eq {C R F : Type} (xof : XQ → C) (get : R → Option E2E.Y) (T) (A : Prog (C ⊕ PQ) (R ⊕ St) F) :
    joined L xof get T A = joinedBy (capped L) xof get T A := by
  unfold joined joinedBy
  simp only [step_eq]
  rfl
theorem indifferentiable : Indifferentiable (capped L) (Upto L) fun _ N => term N := indiff_of (fun _ => sound_short) stops_short
theorem transfers : Transfers L := fun T step w won xof ans get I κ off ok m a b c d e f A q n g h i j => by
  rw [joined_eq]
  exact transfers_of (indifferentiable L) T step w won xof ans get I κ off ok m a b c d e f A q n g h i j
end Threshold.Sponge.Five
