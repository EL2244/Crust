import Sylvanite.Spec.Uc.Sealed
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
/-! The filter of Spec/Uc/Sealed.lean passes the server's answer once and drops other responses beyond the limit. -/
namespace Sylvanite.Witness.Seal
open Final Uc Model
variable {Q Leak : Type} {R : Q → Type} {M : Model Q R} {free : Q → Prop}

/-- One honest key, one session under it with request `[1]`, which the server answered with `[2]`. -/
def wire : Wire := { keys := [some [9]], held := [some [9]], sessions := [some ([9], [], [1])], answers := [((0, [], [1]), [2])] }

abbrev deliver (m : ℕ) (r : Bytes) (c : Wire) := Wire.step (M := M) (free := free) (Leak := Leak) m (.cli (.finish 0 r)) c

theorem drops : deliver (M := M) (free := free) (Leak := Leak) 0 [3] wire = pure (([], none), wire) := by
  simp only [Wire.step]; exact if_pos (by decide)

theorem passes : ∃ k, deliver (M := M) (free := free) (Leak := Leak) 0 [2] wire = .query (.inr (.cli (.finish 0 [2]))) k := by
  simp only [Wire.step]; exact ⟨_, if_neg (by decide)⟩

theorem passes_one : ∃ k, deliver (M := M) (free := free) (Leak := Leak) 1 [3] wire =
    .query (.inr (.cli (.finish 0 [3]))) k := by
  simp only [Wire.step]; exact ⟨_, if_neg (by decide)⟩

theorem drops_again : deliver (M := M) (free := free) (Leak := Leak) 0 [2] { wire with done := [0] } =
    pure (([], none), { wire with done := [0] }) := by
  simp only [Wire.step]; exact if_pos (by decide)

/-- An altered response counts once, the server's answer does not count, and other sessions are not marked. -/
theorem counts (r) : let after := fun resp => wire.note (R := R) (Leak := Leak) (free := free) (.cli (.finish 0 resp)) r
    (after [3]).altered = 1 ∧ (after [2]).altered = 0 ∧ (after [3]).done = [0] := ⟨rfl, rfl, rfl⟩

/-- A session is noted under the reference of the key that its client holds. -/
theorem notes : ({ wire with held := [some [9], some [6]] }.note (R := R) (Leak := Leak) (free := free)
    (.cli (.start 1 [] [])) ([], some [5])).sessions.getLast? = some (some ([6], [], [5])) := rfl

end Sylvanite.Witness.Seal
