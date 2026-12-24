import Moulin.Statement.Select
/-! # The counter of the walks over cells

Steps 2 and 4 of the walk take cells while a test holds. With both tests failing after at most seven steps, the count of
seven never ends a walk. -/
noncomputable section
namespace Moulin.Counters
open Classical Moulin.Select
variable (ρ : Row) (v : Fp)

/-- A walk whose test fails once a measure reaches zero is the same at each count from the measure on. -/
theorem cells_same (go : ℕ → List ℕ → Prop) (μ : ℕ × List ℕ → ℕ)
    (falls : ∀ s : ℕ × List ℕ, go s.1 s.2 → μ (down s.1 1, s.1 :: s.2) < μ s) :
    ∀ (n n' : ℕ) (s : ℕ × List ℕ), μ s ≤ n → μ s ≤ n' → cells ρ v go n s = cells ρ v go n' s := by
  have done (n : ℕ) (s : ℕ × List ℕ) (h : μ s ≤ 0) : cells ρ v go n s = s := by
    cases n with
    | zero => rfl
    | succ n => rw [cells, if_neg fun c => by have := falls s c.1; omega]
  intro n
  induction n with
  | zero => intro n' s h _; rw [done _ _ h, done _ _ h]
  | succ n ih =>
    intro n' s h h'
    cases n' with
    | zero => rw [done _ _ h', done _ _ h']
    | succ n' =>
      rw [cells, cells]
      split
      · rename_i c; have := falls s c.1; exact ih _ _ (by omega) (by omega)
      · rfl

/-- The two sets are the same with any counts of seven or more in steps 2 and 4. -/
theorem select_same (m n : ℕ) (hm : 7 ≤ m) (hn : 7 ≤ n) : select ρ v =
    let a := cells ρ v (fun j _ => j % 8 ≠ 7) m (top ρ v, [])
    let b := octets ρ v 7 (a.1, [])
    ((cells ρ v (fun _ J => J.length < 7) n (b.1, a.2)).2, b.2) := by
  have e₁ (s : ℕ × List ℕ) := cells_same ρ v (fun j _ => j % 8 ≠ 7) (fun s => (s.1 + 1) % 8)
    (fun s h => by simp only [down]; omega) 7 m s (by omega) (by omega)
  have e₂ (s : ℕ × List ℕ) := cells_same ρ v (fun _ J => J.length < 7) (fun s => 7 - s.2.length)
    (fun s h => by simp only [List.length_cons]; omega) 7 n s (by omega) (by omega)
  simp only [select, e₁, e₂]
end Moulin.Counters
