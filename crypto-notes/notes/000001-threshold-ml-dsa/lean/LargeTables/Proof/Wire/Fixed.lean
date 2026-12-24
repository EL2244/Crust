import LargeTables.Statement.Wire.Game

/-! # Wires that are put right -/
noncomputable section
namespace LargeTables.Wire
open Common Finset Function Classical
variable {p : Profile} {R : Rings p}

theorem Named.written_out (k : Ring p.Party R.σ) (y : k.P) (b : k.Lane) (v : k.A) : k.out (Named.written k y b v) b = v := by
  have o : ∀ v, k.out (k.inn v) = v := fun v => by have := k.out_mul v 1; rwa [k.inn_one, mul_one, mul_one] at this
  simp [Named.written, o]
theorem Named.written_same (k : Ring p.Party R.σ) {y : k.P} {b : k.Lane} {v : k.A} (h : k.out y b = v) : Named.written k y b v = y := by simp [Named.written, h]
theorem Named.fixed_item (y : Named R) : y.fixed.item = y.item := by cases y <;> rfl
theorem Named.fixed_right (y : Named R) : y.fixed.Right := by
  cases y with
  | attempt a t x₁ x₂ u y => exact fun s X => ⟨fun i => by simp [written_out], fun i => by simp [written_out], fun k => written_out ..⟩
  | kit κ l r y => exact fun K => written_out ..
  | coin => trivial
theorem Named.fixed_same {y : Named R} (h : y.Right) : y.fixed = y := by
  cases y with
  | attempt a t x₁ x₂ u y =>
    simp only [fixed]
    congr 1
    · funext X i; rw [written_same _ ((h 0 X).1 i), update_eq_self]
    · funext X i; rw [written_same _ (by simpa using (h 0 X).2.1 i), update_eq_self]
    · funext s X k; exact written_same _ ((h s X).2.2 k)
  | kit κ l r y => simp only [fixed]; congr 1; funext K; exact written_same _ (h K)
  | coin => rfl
/-- A pass, where the first one names right wires. -/
def Tested (C : Finset p.Party) (B : Book p) (shared first : Prop) (j : p.Party) (y : Named R) : Prop :=
  j ∉ C ∧ shared ∧ y.item ∈ B.made ∧ B.mark j y.item = none ∧ (first → y.Right)
theorem passing_iff {C : Finset p.Party} {B : Book p} {shared : Prop} (first : Prop) {j : p.Party} {y : Named R} (h : y.Right) :
    Passing C B shared j y ↔ Tested C B shared first j y := ⟨fun a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, fun _ => h⟩, fun a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1⟩⟩

end LargeTables.Wire
