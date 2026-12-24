import Cost.Proof.Shape
open Common
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Cost.Val
open Cost.Data (code)
variable {α β γ : Type} {E : Library} {v : Val} {c c' c'' : Code} {k m m' : ℕ} {r : Rep α}

theorem again_credit {l : List α} (f : α → ℕ) (I : List α → ℕ → Val → Prop) (step : ∀ d x t, l = d ++ x :: t → ∀ u s q, r x u → I d q s →
      ∃ s' j q', run E c (pair (pair v s) u) = pure (s', j) ∧ I (d ++ [x]) q' s' ∧ j + q' ≤ f x + q) :
    ∀ (t d : List α) u s q, l = d ++ t → many r k t u → I d q s →
    ∃ s' j q', again (run E (cell c)) t.length (pair v (pair u s)) = pure (pair v (pair (num 0) s'), j) ∧ I l q' s' ∧
      j ≤ (t.map f).sum + q + t.length * (k.size + 23) + 1
  | [], d, u, s, q, e, h, g => ⟨s, 1, q, by rw [many_nil.1 h]; rfl, by simpa [e] using g, by simp⟩
  | x :: t, d, _, s, q, e, h, g => by
    obtain ⟨u, u', rfl, h1, h2⟩ := h.split
    obtain ⟨s₁, j₁, q₁, g1, g2, g3⟩ := step d x t e u s q h1 g
    obtain ⟨s', j, q', g4, g5, g6⟩ := again_credit f I step t (d ++ [x]) u' s₁ q₁ (by simp [e]) h2 g2
    have e1 : run E (cell c) (pair v (pair (pair u u') s)) = pure (pair (num 1) (pair v (pair u' s₁)), Nat.size 1 + 22 + j₁) := by
      simp only [run]
      show ((((run E c (pair (pair v s) u)).bind _).bind _).bind _).bind _ = _
      rw [g1]; exact congrArg Prog.ret (Prod.ext rfl (by simp only; omega))
    refine ⟨s', Nat.size 1 + 22 + j₁ + j + (t.length + 1).size, q', ?_, g5, ?_⟩
    · rw [List.length_cons, again, e1]; show (if num 1 = num 0 then _ else again _ _ (pair v (pair u' s₁))).bind _ = _
      rw [if_neg (by simp), g4]; rfl
    · have := Nat.size_le_size h.1
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.size_one, Nat.succ_mul] at *; omega
theorem Ev.walkBy {l : List α} {x : β} {e : γ} {s₀ : Rep β} {s₁ : Rep γ} (f : α → ℕ) (I : List α → ℕ → Val → Prop)
    (h : Ev E v l (many r k) c m) (h' : Ev E v x s₀ c' m') (start : ∀ s, s₀ x s → I [] 0 s)
    (step : ∀ d y t, l = d ++ y :: t → ∀ u s q, r y u → I d q s →
      ∃ s' j q', run E c'' (pair (pair v s) u) = pure (s', j) ∧ I (d ++ [y]) q' s' ∧ j + q' ≤ f y + q)
    (stop : ∀ s q, I l q s → s₁ e s) :
    Ev E v e s₁ (Cost.walk c c' c'') (m + m' + (l.map f).sum + k * (k.size + 23) + 16) := by
  obtain ⟨u, j, h1, h2, h3⟩ := h.out; obtain ⟨s, j', h4, h5, h6⟩ := h'.out
  obtain ⟨s', i, q, g1, g2, g3⟩ := again_credit f I step l [] u s 0 rfl h2 (start s h5)
  have := Nat.mul_le_mul_right (k.size + 23) h2.1
  refine ⟨s', 1 + (j + j' + 1) + 1 + (3 + 1 + 1) + 1 + i + 1 + 3 + 1, ?_, stop s' q g2, by omega⟩
  simp only [run, h1, h4]
  show ((again (run E (cell c'')) u.rounds (pair v (pair u s))).bind _).bind _ = _
  rw [h2.2.1, g1]; rfl

end Cost
