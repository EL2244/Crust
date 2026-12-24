import Sylvanite.Spec.Passwords.Common
/-! What the token buckets allow in an interval of time. -/
namespace Sylvanite.Pw

/-- One bucket pair under a list of attempts (units, time), oldest first: its state and the units taken. -/
def taken (r : Rate × Rate) : List (ℕ × ℕ) → ℕ × ℕ → (ℕ × ℕ) × ℕ
  | [], b => (b, 0)
  | a :: l, b => match charge r b a.1 a.2 with
    | .ok b' => Prod.map id (a.1 + ·) (taken r l b')
    | .error _ => taken r l b

theorem charge_eq_ok {r old n now new} (h : charge r old n now = .ok new) :
    new = ((r.1.charge old.1 n now).1, (r.2.charge old.2 n now).1) ∧
      (r.1.charge old.1 n now).2 = 0 ∧ (r.2.charge old.2 n now).2 = 0 := by
  simp only [charge] at h
  split_ifs at h with e
  cases h; exact ⟨rfl, by omega⟩

/-- Below the largest word, a charge that passes is exact. -/
theorem Rate.charge_exact {r : Rate} {old n now : ℕ} (hs : now + r.burst * r.every < 2 ^ 64 - 1)
    (h : (r.charge old n now).2 = 0) :
    (r.charge old n now).1 = max old now + n * r.every ∧ max old now + n * r.every ≤ now + r.burst * r.every := by
  simp only [Rate.charge, sat] at h ⊢
  omega

theorem units_le {u e b t₀ t₁ x : ℕ} (he : 0 < e) (ht : t₀ ≤ t₁) (h : u = 0 ∨ max x t₀ + u * e ≤ t₁ + b * e) :
    u ≤ b + (t₁ - t₀) / e := by
  rcases h with rfl | h
  · exact Nat.zero_le _
  · rw [add_comm, ← Nat.add_mul_div_right _ _ he, Nat.le_div_iff_mul_le he]; omega

/-- Attempts, and `none` for a sweep at that time. -/
def swept (r : Rate × Rate) : List (Option ℕ × ℕ) → ℕ × ℕ → ℕ
  | [], _ => 0
  | (none, t) :: l, b => swept r l (if b.1 ≤ t ∧ b.2 ≤ t then (0, 0) else b)
  | (some n, t) :: l, b => match charge r b n t with
    | .ok b' => n + swept r l b'
    | .error _ => swept r l b

/-- Under a clock that does not go back, sweeps change nothing. -/
theorem swept_eq (r : Rate × Rate) (l : List (Option ℕ × ℕ)) (hl : l.Pairwise (·.2 ≤ ·.2)) {b b' : ℕ × ℕ}
    (h : ∀ a ∈ l, max b.1 a.2 = max b'.1 a.2 ∧ max b.2 a.2 = max b'.2 a.2) :
    swept r l b = (taken r (l.filterMap fun a => a.1.map (·, a.2)) b').2 := by
  induction l generalizing b b' with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    have ha := h a (.head _)
    rcases a with ⟨_ | n, t⟩
    · refine ih h2 fun x hx => ?_
      have := h x (.tail _ hx); have := h1 x hx
      split_ifs <;> simp only at * <;> omega
    · have e : charge r b n t = charge r b' n t := by
        have x : r.1.charge b.1 n t = r.1.charge b'.1 n t := by simp only [Rate.charge, ha.1]
        have y : r.2.charge b.2 n t = r.2.charge b'.2 n t := by simp only [Rate.charge, ha.2]
        unfold charge; rw [x, y]
      simp only [swept, List.filterMap_cons, Option.map_some, taken, e]
      split
      · rw [ih h2 fun _ _ => ⟨rfl, rfl⟩]; rfl
      · exact ih h2 fun x hx => h x (.tail _ hx)

/-- The burst is reached: the bound is not empty. -/
example : (taken (⟨10, 360000⟩, ⟨30, 8640000⟩) [(4, 5), (6, 5), (1, 5), (1, 360005)] (0, 0)).2 = 11 := by decide

end Sylvanite.Pw
