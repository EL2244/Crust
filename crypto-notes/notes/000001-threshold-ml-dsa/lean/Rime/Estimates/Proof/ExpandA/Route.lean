import Rime.Estimates.Proof.ExpandA.Plan
noncomputable section
namespace Rime.Estimates.Wide
open Classical Function Common
variable {α : Type}
theorem off_right {Y Z Z₀ : Type} {RY : Y → Type} {V : Z → Type} {V₀ : Z₀ → Type} {bad : Z → Prop} {bad' : Z₀ ⊕ Z → Prop}
    (e : ∀ z, bad' (.inr z) → bad z) {p : Prog (Y ⊕ Z) (Two RY V) α} (h : Off (fun y => ∃ z, y = .inr z ∧ bad z) p) :
    Off (fun y => ∃ z, y = .inr z ∧ bad' z) (right (V₀ := V₀) p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih =>
    rcases y with y | z
    · exact ⟨nofun, fun r => ih r (h.2 r)⟩
    · exact ⟨fun ⟨_, u, v⟩ => h.1 ⟨z, rfl, e z (by cases u; exact v)⟩, fun r => ih r (h.2 r)⟩
end Rime.Estimates.Wide
