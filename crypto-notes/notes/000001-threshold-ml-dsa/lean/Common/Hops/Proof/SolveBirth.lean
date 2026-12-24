import Common.Hops.Statement.Boxes
/-! # Birthdays on draws -/
noncomputable section
namespace Common.Hop.Made
open Classical
open scoped ENNReal
variable {N : Type}

/-- What the entries from number k on, and under m, can still cost. -/
def rest (m : ℕ) (c : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.Ico k m, i * c
theorem rest_succ (m : ℕ) (c : ℝ≥0∞) (k : ℕ) : rest m c (k + 1) ≤ rest m c k :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.le_succ k))
theorem rest_eq {m k : ℕ} (c : ℝ≥0∞) (h : k < m) : rest m c k = k * c + rest m c (k + 1) :=
  Finset.sum_eq_sum_Ico_succ_bot h _
theorem rest_zero (m : ℕ) {μ : ℝ} (h : 0 ≤ μ) : rest m (.ofReal μ) 0 ≤ .ofReal (m ^ 2 / 2 * μ) := by
  induction m with
  | zero => simp [rest]
  | succ m ih =>
    rw [rest, Finset.sum_Ico_succ_top (Nat.zero_le m)]
    refine (add_le_add ih le_rfl).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast; nlinarith
theorem avg_mem (p : PMF N) {c : ℝ≥0∞} (h : ∀ y, p y ≤ c) (l : List N) :
    ∑' x, p x * (if x ∈ l then 1 else 0) ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons y l ih =>
    calc ∑' x, p x * (if x ∈ y :: l then 1 else 0) ≤ ∑' x, ((if x = y then p x else 0) + p x * (if x ∈ l then 1 else 0)) :=
          ENNReal.tsum_le_tsum fun x => by
            by_cases e : x = y <;> by_cases e' : x ∈ l <;> simp [e, e']
      _ = p y + ∑' x, p x * (if x ∈ l then 1 else 0) := by rw [ENNReal.tsum_add, tsum_ite_eq]
      _ ≤ c + l.length * c := add_le_add (h y) ih
      _ = _ := by push_cast [List.length_cons]; ring
/-- The potential: 1 once the game is won. -/
def owed (m : ℕ) (c : ℝ≥0∞) (s : List N × Bool) : ℝ≥0∞ := if s.2 then 1 else rest m c s.1.length
theorem owed_draw (m : ℕ) (c : ℝ≥0∞) (p : PMF N) (s : List N × Bool) :
    ∑' x, p x * owed m c (x :: s.1, s.2 || decide (s.1.length < m ∧ (∀ y, p y ≤ c) ∧ x ∈ s.1)) ≤ owed m c s := by
  obtain ⟨l, b⟩ := s
  have sure (e : ℝ≥0∞) : ∑' x, p x * e = e := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  cases b
  · by_cases g : l.length < m ∧ ∀ y, p y ≤ c
    · calc _ ≤ ∑' x, (p x * (if x ∈ l then 1 else 0) + p x * rest m c (l.length + 1)) := ENNReal.tsum_le_tsum fun x => by
            by_cases e : x ∈ l <;> simp [owed, e, g.1, g.2]
        _ ≤ _ := by
          rw [ENNReal.tsum_add, sure]
          exact (add_le_add (avg_mem p g.2 l) le_rfl).trans (rest_eq c g.1).ge
    · have no (x : N) : ¬ (l.length < m ∧ (∀ y, p y ≤ c) ∧ x ∈ l) := fun h => g ⟨h.1, h.2.1⟩
      simp only [owed, no, decide_false, Bool.or_false, Bool.false_eq_true, if_false, List.length_cons, sure]
      exact rest_succ ..
  · simp only [owed, Bool.true_or, if_true, sure, le_refl]
theorem avg_drawn {β γ : Type} (p : PMF N) (g : N → β) (f : β → γ) (φ : γ → ℝ≥0∞) :
    avg ((p.bind fun x => .pure (g x)).map f) φ = ∑' x, p x * φ (f (g x)) := by
  rw [PMF.map_bind, avg_bind]; simp only [PMF.pure_map, avg_pure]
theorem birthdays (valued : Valued) (simulates : Simulates) : Birthdays := fun N m μ B hμ => by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), valued]
  refine le_trans (le_of_eq (avg_pure _ _)) (((simulates _ _ _ _ _ (birthday N m μ).law (birthday N m μ).law
    (birthday N m μ).fin (birthday N m μ).fin (B ())).2.2 (fun s => owed m (.ofReal μ) s.1) ?_ ?_
    ⟨([], false), fun _ => none⟩).trans (rest_zero m hμ))
  · rintro a ⟨⟨l, b⟩, T⟩
    change PMF.pure b true ≤ owed m _ (l, b)
    cases b <;> simp [owed]
  · rintro (p | x) ⟨s, T⟩
    · exact (avg_drawn p _ _ _).trans_le (owed_draw m _ p s)
    · refine ((congrArg (avg · _) (PMF.pure_map _ _)).trans (avg_pure _ _)).trans_le ?_
      obtain ⟨l, _ | _⟩ := s
      · exact rest_succ ..
      · exact le_rfl
end Common.Hop.Made
