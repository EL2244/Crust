import Quantum.Extract.Statement.Moves
import Quantum.Extract.Witness.Top
/-! # A plan whose second mark reads the first answer

The oracle has one cell, and the mark of a value is the value. The plan asks for the mark 0, and then for 0 again or for u,
as the first answer says. One classical query stands between its early and its late place. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract.Wit
open Classical Common Matrix Finset
open scoped ENNReal
variable {Y : Type} [Fintype Y] [AddCommGroup Y] [Inhabited Y]
def climb (u : Y) (_ : Unit) : Plan Unit Y (Option Unit) := .ask 0 fun a => .ask (if a = none then 0 else u) fun _ => .ret a
def across (Y : Type) [Fintype Y] [AddCommGroup Y] : Schedule (one Y) Unit Y Y Unit (Option Unit) Quiet (Option Unit) :=
  .ask (.note ()) fun _ => .ask (.call (.hash ())) fun _ => .ask (.recall ()) .ret
/-- The premises of Defers hold with one plan of two extractions and one query after the note. The early player is not
blind. The plan finds the cell with chance 0 when early and 1/N when late. So the query must be counted: with no query
after the note the premise fails, and so does the bound 0. -/
def Climbs : Prop := ∀ (Y : Type) [Fintype Y] [AddCommGroup Y] [Inhabited Y] (u : Y),
  let G soon := placed (climb u) soon (across Y) fun _ => none
  let p soon := pr (· = some ()) (simulated (value Y) (G soon) start)
  (across Y).Caps (· matches .note _) (fun f => Slot none' 0 (down f)) 0 0 1 ∧
  After (· matches .note _) (· matches .call (.hash _)) (across Y) 0 1 ∧ (∀ i, Law.Plain (fun _ => true) (climb u i) 2) ∧
  (u ≠ 0 → ¬ Blind (G true)) ∧ p true = 0 ∧ p false = 1 / Fintype.card Y ∧
  ¬ After (· matches .note _) (· matches .call (.hash _)) (across Y) 0 0 ∧ ¬ Textbook.Close (p false) (p true) 0 0
theorem climbs : Climbs := by
  intro Y _ _ _ u G p
  have early : G true = .ask (.extract 0) fun a => .ask (.extract (if a = none then 0 else u)) fun _ =>
      .ask (.hash ()) fun _ => .ret a := by
    refine congrArg (Tree.ask _) (funext fun a => congrArg (Tree.ask _) (funext fun _ => congrArg (Tree.ask _) (funext fun _ => ?_)))
    show placed _ _ (.ask (.recall ()) .ret) _ = _
    rw [placed, @Function.update_self _ _ (fun a b => propDecidable (a = b))]; rfl
  have late : G false = .ask (.hash ()) fun _ => .ask (.extract 0) fun a =>
      .ask (.extract (if a = none then 0 else u)) fun _ => .ret a := rfl
  have a (y : Y) : (swap *ᵥ Pi.single none 1) (some y) = root Y := by simp [swap, root]
  have b : ((swap (Y := Y)) *ᵥ Pi.single none 1) none = 0 := by simp [swap]
  have p1 : p true = 0 := by
    have c : (G true).Caps (fun _ => false) (Slot none' 0) 0 0 0 :=
      early ▸ ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
    simp only [p]
    rw [pr_simulated _ c _ mass_start, empty_start, early]
    simp [run_value, run_last, Textbook.ind]
  have p0 : p false = 1 / Fintype.card Y := by
    have c : (G false).Caps (fun _ => false) (Slot none' 0) 0 0 0 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
    simp only [p]
    rw [pr_simulated _ c _ mass_start, empty_start, late, run_hash, Fintype.sum_sum_type]
    simp only [settled_inl, settled_inr, a, b, run_value, run_ret hc, Textbook.ind, sum_single, reduceCtorEq, if_false, if_true,
      zero_mul, add_zero, zero_add, one_mul, mul_zero, Pi.single_zero, Pi.zero_apply, sub_zero, norm_zero]
    rw [sum_eq_single (0 : Y) (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    by_cases e : u = 0
    · simp [e, norm_root]
    · simp [e, -Fintype.sum_option, norm_root, sum_single]
  refine ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ => ⟨0, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨rfl, Nat.two_pos, fun _ => ⟨rfl, Nat.one_pos, fun _ => trivial⟩⟩,
    fun hu h => ?_, p1, p0, fun h => ?_, fun h => ?_⟩
  · rw [early] at h
    have := h.1 (some ())
    injection this with e
    injection e with e
    exact hu e
  · obtain ⟨d, v⟩ := h ()
    exact absurd v.1 (by simp)
  · have := h.1
    rw [p1, p0, sub_zero, add_zero] at this
    exact absurd ((le_abs_self _).trans this) (not_le.2 (one_div_pos.2 npos))
end Quantum.Extract.Wit
