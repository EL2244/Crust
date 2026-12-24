import Cost.Proof.Table
import Cost.Statement.Circuit
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost.Circuit
open Classical Common Cost.Val
open Cost.Data (code)
open scoped ENNReal

def view : Shape → Val → Val | .node a b, s => pair (view a s.fst) (view b s.snd) | _, s => s
def viewCode : Shape → Code | .node a b => .pair (.comp (viewCode a) .fst) (.comp (viewCode b) .snd) | _ => .id
def viewSteps : Shape → ℕ | .node a b => viewSteps a + viewSteps b + 5 | _ => 1
theorem run_view (E : Library) : ∀ (φ : Shape) (s : Val), run E (viewCode φ) s = pure (view φ s, viewSteps φ)
  | .node a b, s => by
    have e (c : Code) (w v : Val) (n : ℕ) (f : Code) (h : run E c w = pure (v, n)) (h' : run E f s = pure (w, 1)) :
        run E (.comp c f) s = pure (v, 1 + n + 1) := by rw [run, h']; exact (congrArg (Prog.bind · _) h).trans rfl
    rw [viewCode, run, e _ _ _ _ _ (run_view E a s.fst) rfl, e _ _ _ _ _ (run_view E b s.snd) rfl]
    exact congrArg (fun n => Prog.ret (_, n)) (by simp only [viewSteps]; omega)
  | .known _, _ | .cell .., _ | .table .., _ => rfl
theorem size_view : ∀ φ : Shape, (viewCode φ).size = viewSteps φ
  | .node a b => by simp only [viewCode, viewSteps, Code.size, size_view a, size_view b]; omega
  | .known _ | .cell .. | .table .. => rfl
theorem fill_view : ∀ (φ : Shape) (s : Val), φ.fill (view φ s) = φ.fill s
  | .node a b, s => congrArg₂ Shape.node (fill_view a s.fst) (fill_view b s.snd)
  | .known _, _ | .cell .., _ | .table .., _ => rfl
def Cells : Shape → Val → Prop
  | .node a b, s => Cells a s.fst ∧ Cells b s.snd | .table _ u, s => ∀ k : Val, u.Holds (s.get k.path) | _, _ => True
theorem holds_view : ∀ {φ : Shape} {s : Val}, Cells φ s → (φ.fill s).Holds (view φ s)
  | .node .., _, h => ⟨holds_view h.1, holds_view h.2⟩
  | .table .., _, h => ⟨rfl, h⟩
  | .known _, _, _ | .cell .., _, _ => rfl
theorem writes_view {κ : ℕ} : ∀ {φ : Shape} {s : Val} {n : ℕ}, φ.Writes κ (num 0) s n → φ.Writes κ (num 0) (view φ s) n
  | .node .., _, _, ⟨m, h, h1, h2⟩ => ⟨m, h, writes_view h1, writes_view h2⟩
  | .table .., _, _, h => h
  | .known _, _, _, _ | .cell .., _, _, _ => trivial

abbrev toView : Code := .pair .fst (.comp .snd .snd)
abbrev beside (φ : Shape) : Shape := .node (.known (num 0)) φ
theorem run_toView (E : Library) (c : Code) (x t u : Val) : run E (.comp c toView) (pair x (pair t u)) =
    (run E c (pair x u)).bind fun z => .ret (z.1, 5 + z.2 + 1) := rfl
variable

  {φ : Shape} {a : Code}
theorem lay_view {Λ : Lent} {a' g : ℕ} {p q u : Shape} {v : Val} {n : Need → ℕ}
    (h : ∃ x ∈ lay Λ a' g a (.node (.node p q) u), ∀ d, x.pre + (x.back d).1 ≤ n d) :
    ∃ x ∈ lay Λ a' g (.comp a toView) (.node (.node p q) (.node (.known v) u)), ∀ d, x.pre + (x.back d).1 ≤ n d + 6 := by
  obtain ⟨x, hx, hn⟩ := h
  have hx : lay Λ a' g a (.node (.node p q) u) = some x := hx
  have e : ∃ z : Laid, lay Λ a' g toView (.node (.node p q) (.node (.known v) u)) = some z ∧ z.out = .node (.node p q) u ∧ z.pre = 5 ∧
      ∀ d, (z.back d).1 = 0 := by
    refine ⟨_, rfl, rfl, rfl, fun d => ?_⟩
    dsimp only [Shape.part, Shape.left, Shape.right, Shape.both]
    repeat' split
    all_goals rfl
  obtain ⟨z, e1, e2, e3, e4⟩ := e
  refine ⟨⟨x.out, z.pre + x.pre + 1, fun d => match x.out.value, d with
    | some _, _ | _, .none => (0, .none) | _, _ => ((x.back d).1 + (z.back (x.back d).2).1, (z.back (x.back d).2).2)⟩, ?_, fun d => ?_⟩
  · change lay Λ a' g (.comp a toView) _ = some _
    rw [lay, e1]; simp only [Option.bind_eq_bind, Option.bind_some, e2, hx]; rfl
  · have := hn d
    dsimp only
    split <;> simp only [e4] <;> omega
theorem text_beside (φ : Shape) : (beside φ).text = φ.text + 2 := by simp only [Shape.text, Val.size, Nat.size_zero]; omega
end Cost.Circuit
