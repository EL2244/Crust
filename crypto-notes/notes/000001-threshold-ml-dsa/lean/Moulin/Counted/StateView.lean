import Cost.Proof.Table
import Cost.Statement.Circuit
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost.Circuit
open Classical Common Cost.Val
open Cost.Data (code)
open scoped ENNReal

abbrev toView' : Code := .pair .fst (.comp .snd .snd)
abbrev toState : Code := .pair .fst (.comp .fst .snd)
abbrev beside' (φ : Shape) : Shape := .node (.known (num 0)) φ
theorem run_state (E : Library) (c : Code) (x t u : Val) : run E (.comp c toState) (pair x (pair t u)) =
    (run E c (pair x t)).bind fun z => .ret (z.1, 5 + z.2 + 1) := rfl
theorem run_toView' (E : Library) (c : Code) (x t u : Val) : run E (.comp c toView') (pair x (pair t u)) =
    (run E c (pair x u)).bind fun z => .ret (z.1, 5 + z.2 + 1) := rfl
variable

  {φ : Shape} {a : Code}
theorem lay_view' {Λ : Lent} {a' g : ℕ} {p q u : Shape} {v : Val} {n : Need → ℕ}
    (h : ∃ x ∈ lay Λ a' g a (.node (.node p q) u), ∀ d, x.pre + (x.back d).1 ≤ n d) :
    ∃ x ∈ lay Λ a' g (.comp a toView') (.node (.node p q) (.node (.known v) u)), ∀ d, x.pre + (x.back d).1 ≤ n d + 6 := by
  obtain ⟨x, hx, hn⟩ := h
  have hx : lay Λ a' g a (.node (.node p q) u) = some x := hx
  have e : ∃ z : Laid, lay Λ a' g toView' (.node (.node p q) (.node (.known v) u)) = some z ∧ z.out = .node (.node p q) u ∧ z.pre = 5 ∧
      ∀ d, (z.back d).1 = 0 := by
    refine ⟨_, rfl, rfl, rfl, fun d => ?_⟩
    dsimp only [Shape.part, Shape.left, Shape.right, Shape.both]
    repeat' split
    all_goals rfl
  obtain ⟨z, e1, e2, e3, e4⟩ := e
  refine ⟨⟨x.out, z.pre + x.pre + 1, fun d => match x.out.value, d with
    | some _, _ | _, .none => (0, .none) | _, _ => ((x.back d).1 + (z.back (x.back d).2).1, (z.back (x.back d).2).2)⟩, ?_, fun d => ?_⟩
  · change lay Λ a' g (.comp a toView') _ = some _
    rw [lay, e1]; simp only [Option.bind_eq_bind, Option.bind_some, e2, hx]; rfl
  · have := hn d
    dsimp only
    split <;> simp only [e4] <;> omega
theorem text_beside' (φ : Shape) : (beside' φ).text = φ.text + 2 := by simp only [Shape.text, Val.size, Nat.size_zero]; omega
end Cost.Circuit
