import NistP.Small.Aeneas.Laid.Kits
import NistP.Small.Aeneas.Ways.Way
/-! # What is checked on a dump under a layout -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Layout Param

/-- Columns, tables, join and shift of the secret comb -/
def rowOf (bits : ℕ) (lanes : Bool) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 1 => ((sizes bits lanes 1).1, (sizes bits lanes 1).2, 0, 0)
  | 2 => if bits = 384 then (8, 8, 1, 7) else (8, 11, 1, 0)
  | 3 => if bits = 384 then (4, 16, 1, 3) else (10, 8, 1, 0)
  | 4 => if bits = 384 then (4, 16, 2, 0) else (6, 15, 2, 0)
  | _ => if bits = 384 then (14, 4, 2, 0) else (19, 4, 2, 0)

theorem gives (f : field.Field) (hb : f.bits.val = 384 ∨ f.bits.val = 521) {y} (h : 0 < y ∧ y ≤ 5) {way : Usize} (hw : way.val = 256 * y) :
    layouts.layout f way ⦃ Gives f.bits.val (f.unit.val == 1) (y != 1) (rowOf f.bits.val (f.unit.val == 1) y) ⦄ := by
  unfold layouts.layout
  apply spec_bind (show (way >>> 8#i32 : Result Usize) ⦃ c => c.val = y ⦄ by
    have : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    step*; simp [*, Nat.shiftRight_eq_div_pow]); intro c e
  obtain rfl | two : y = 1 ∨ 2 ≤ y := by omega
  · simp [e, Gives, rowOf]
  split <;> try omega
  unfold layouts.OTHERS
  simp only [top_eq, sums_eq, bind_tc_ok]
  step as ⟨i, ei⟩; step as ⟨j, ej⟩
  have li : i.val < 4 ∧ j.val < 2 := by omega
  step as ⟨a, ea⟩; step as ⟨b, eb⟩
  subst eb ea
  rw [e] at ei
  have : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
  rcases hb with q | q <;> rw [q] at ej <;> rcases this with z | z | z | z <;> rw [z] at ei <;> simp [Gives, rowOf, ei, ej, z, q]

def Lies {C} (K : Kit C) (Q : NistP.Params) (y : ℕ) (D : Dump) : Prop :=
  D.method = 0 ∧ allOk (D.chosen 0) K.f.bits.val K.f.entry.val (K.f.kind matches .Ifma384 | .Ifma521) ∧ (Sane D ∧ shape D.form = shape K.D.form ∧ D.form.entryClass = K.D.form.entryClass) ∧
  Fit Q (K.f.unit.val == 1) false K.f.entry.val K.f.least.val (rowOf K.f.bits.val (K.f.unit.val == 1) y) D (y != 1) ∧ Shadow.Ok (Shadow.abs K.f) D y
instance {C} (K : Kit C) (Q y D) : Decidable (Lies K Q y D) := by unfold Lies Shadow.Ok; infer_instance

end NistP.Small.Aeneas
