import Quantum.Extract.Statement.Points
import Quantum.Extract.Witness.Top
/-! # An extracted point that loses its mark -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract.Wit
open Classical Common Matrix Finset
open scoped ENNReal
/-- One quantum query, an extraction, and one classical query. The output says that the cell was found and has changed. -/
def rechecked (Y : Type) [Fintype Y] [AddCommGroup Y] [Inhabited Y] : Small Y Y Bool :=
  reading fun y => .ask (.extract y) fun a => .ask (.hash ()) fun y' => .ret (a = some () ∧ y' ≠ y)
/-- The premises of Marked hold with one query after the extraction, the output implies its event, and the chance is
2 (N - 1)³/N⁴ under the bound 2/N. So the constant 2 is the best one. -/
def Slips : Prop := ∀ (Y : Type) [Fintype Y] [AddCommGroup Y] [Inhabited Y], let N : ℝ := Fintype.card Y
  Fits none' 0 1 1 1 1 (rechecked Y) ∧ After (· matches .extract _) (· matches .hash _) (rechecked Y) 0 1 ∧
  Ends (fun r => r.1 = true → ∃ e ∈ r.2.1, ∃ v ∈ r.2.2, e.2 = some v.1 ∧ value Y v.1 v.2 ≠ e.1) (logged (rechecked Y) [] []) ∧
  pr (· = true) (simulated (value Y) (rechecked Y) start) = 2 * (N - 1) ^ 3 / N ^ 4
theorem slips : Slips := by
  intro Y _ _ _ N'
  have fits : Fits none' 0 1 1 1 1 (rechecked Y) :=
    ⟨caps_reading fun _ => ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, caps_reading fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  refine ⟨fits, fun _ _ => ⟨0, le_rfl, fun _ => trivial⟩, fun i a y h => ?_, ?_⟩
  · have := of_decide_eq_true h
    exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, this.1, this.2⟩
  have N := npos (Y := Y)
  have nn : ‖(1 : ℂ) / Fintype.card Y‖ ^ 2 = (1 / Fintype.card Y) ^ 2 := by simp
  let a : ℝ := (1 / Fintype.card Y) ^ 2 * ((1 - 1 / Fintype.card Y) ^ 2 * (1 / Fintype.card Y)) +
    1 / Fintype.card Y * ((1 - 1 / Fintype.card Y) ^ 2 * (1 / Fintype.card Y)) / Fintype.card Y
  have off (y u : Y) (hu : u ≠ y) (x : ℂ) : (swap *ᵥ Pi.single (some y) x) (some u) = -(1 / Fintype.card Y * x) := by simp [swap, hu, mul_comm]
  have bot (y : Y) (x : ℂ) : (swap *ᵥ Pi.single (some y) x) none = root Y * x := by simp [swap, root, mul_comm]
  rw [pr_simulated _ fits.1.unmark _ mass_start, rechecked, run_reading]
  simp only [read_eq, run_value, stay, run_last, true_and, reduceCtorEq, false_and]
  rw [sum_congr rfl fun y _ => congrArg₂ (· + ·) (sum_eq_zero fun u _ => by simp [Textbook.ind])
    (sum_off y _ a fun u hu => by simp only [off y u hu, bot, norm_neg, norm_mul, mul_pow, norm_root, norm_stay, nn, a]),
    sum_const, card_univ, nsmul_eq_mul, zero_add]
  have c : ((Fintype.card Y - 1 : ℕ) : ℝ) = Fintype.card Y - 1 := by rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, c, ENNReal.toReal_ofReal (show 0 ≤ a by positivity), a, N']
  field_simp; ring
end Quantum.Extract.Wit
