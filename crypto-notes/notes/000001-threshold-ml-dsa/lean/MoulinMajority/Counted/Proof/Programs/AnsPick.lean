import MoulinMajority.Counted.Proof.Programs.Rep
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {α Q Q' Z : Type} {R : Q → Type} [Data Q'] {E : Library} {J : Port Q R}
  {b c c' : Code} {v w : Val} {m n ρ D a g : ℕ} {p : Prog Q R α} {r : Cost.Rep α}

theorem ex_yes (e : run E b v = pure (w, m)) (hw : w ≠ num 0) (h : Cost.Ex E 0 J v p r c n) : Cost.Ex E 0 J v p r (.ite b c c') (m + n + 1) := ⟨by
  rw [run, e]
  change Sim _ _ _ _ (Prog.bind (if w = num 0 then _ else _) _)
  rw [if_neg hw]
  exact h.out.right _ fun _ _ _ q => ⟨q.1, by have := q.2; simp only; omega⟩⟩
theorem ex_no (e : run E b v = pure (num 0, m)) (h : Cost.Ex E 0 J v p r c' n) : Cost.Ex E 0 J v p r (.ite b c c') (m + n + 1) := ⟨by
  rw [run, e]
  change Sim _ _ _ _ (Prog.bind (if num 0 = num 0 then _ else _) _)
  rw [if_pos rfl]
  exact h.out.right _ fun _ _ _ q => ⟨q.1, by have := q.2; simp only; omega⟩⟩
abbrev above (i : ℕ) : Code := ap .sub (.comp .fst .fst) (.num i)
abbrev dispatch (a₀ a₁ a₂ a₃ a₄ : Code) : Code :=
  .ite (above 11) (.ite (above 12) a₄ a₃) (.ite (above 10) a₂ (.ite (above 9) a₁ a₀))
theorem run_above {i k d : ℕ} {x t : Val} (hi : i.size = 4 := by decide) (hk : k.size = 4 := by decide) (hd : i - k = d := by decide) :
    run E (above k) (pair (pair (num i) x) t) = pure (num d, 19) :=
  (show run E (above k) (pair (pair (num i) x) t) = pure (num (i - k), 3 + (k.size + 1) + 1 + (i.size + k.size + 1) + 1) from rfl).trans (by rw [hi, hk, hd])
theorem two_le (y : Bytes) : 2 ≤ (code y).size := by show 2 ≤ (Cost.pack y).size + 1; rw [size_pack]; omega
end MoulinMajority.Counted.Programs.Ans
