import RimeCapped.Statement.Constants
/-! # Few hits among independent samples -/
noncomputable section
namespace RimeCapped.Check
open Classical Finset Common
open scoped ENNReal
variable {n c : ℕ} {p : ℝ}

theorem binomial_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binomial n c p :=
  sum_nonneg fun k _ => by have := sub_nonneg.2 h1; positivity
theorem binomial_le_succ (h0 : 0 ≤ p) (h1 : p ≤ 1) : binomial n c p ≤ binomial n (c + 1) p := by
  rw [binomial, binomial, sum_range_succ _ (c + 1)]
  exact le_add_of_nonneg_right (by have := sub_nonneg.2 h1; positivity)
theorem binomial_zero_left : binomial 0 c p = 1 := by
  rw [binomial, sum_range_succ']; simp
theorem binomial_succ_zero : binomial (n + 1) 0 p = (1 - p) * binomial n 0 p := by simp [binomial, pow_succ']
theorem binomial_succ_succ : binomial (n + 1) (c + 1) p = p * binomial n c p + (1 - p) * binomial n (c + 1) p := by
  unfold binomial
  rw [sum_range_succ' _ (c + 1), sum_range_succ' _ (c + 1), mul_add, mul_sum, mul_sum, ← add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ', Nat.add_sub_add_right]
    rcases lt_or_ge k n with h | h
    · rw [show n - k = n - (k + 1) + 1 by omega]; push_cast; ring
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le h)]; push_cast; ring
  · simp [pow_succ']

/-- Independent samples that each meet E with a chance of at least p give at most c hits no more often than trials at the rate p. -/
theorem few_hits {β : Type} (r : PMF β) (E : β → Prop) (h0 : 0 ≤ p) (hp : p ≤ (r.toOuterMeasure {b | E b}).toReal) (n : ℕ) : ∀ c : ℕ,
    mean (each n fun _ => r) (fun s => ind (#{i | E (s i)} ≤ c)) ≤ .ofReal (binomial n c p) := by
  rw [← mean_ind] at hp
  have top := mean_ind_ne_top r E
  set π := (mean r fun b => ind (E b)).toReal with hπ
  have π1 : π ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mean_ind_le_one r E)
  have h1 := hp.trans π1
  have yes : mean r (fun b => ind (E b)) = .ofReal π := (ENNReal.ofReal_toReal top).symm
  have no : mean r (fun b => ind (¬ E b)) = .ofReal (1 - π) := by
    rw [ENNReal.ofReal_sub _ (h0.trans hp), ← yes, ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq top ((add_comm _ _).trans (mean_ind_add_not r E))
  have split (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      mean r (fun x => ind (E x) * .ofReal a + ind (¬ E x) * .ofReal b) = .ofReal (π * a + (1 - π) * b) := by
    have := sub_nonneg.2 π1
    have := h0.trans hp
    rw [mean_add, mean_mul_const, mean_mul_const, yes, no, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  induction n with
  | zero => intro c; rw [binomial_zero_left, ENNReal.ofReal_one]; exact mean_ind_le_one ..
  | succ n ih =>
    have step (g : (Fin (n + 1) → β) → ℝ≥0∞) : mean (each (n + 1) fun _ => r) g =
        mean r fun a => mean (each n fun _ => r) fun v => g (Fin.cons a v) := by
      show mean (r.bind fun a => (each n fun _ => r).bind fun v => PMF.pure (Fin.cons a v)) g = _
      simp
    have count (a : β) (v : Fin n → β) : #{i | E ((Fin.cons a v : Fin (n + 1) → β) i)} = (if E a then 1 else 0) + #{i | E (v i)} := by
      simp only [card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    intro c
    rw [step]
    simp only [count]
    have b0 := fun c => binomial_nonneg (n := n) (c := c) h0 h1
    rcases c with _ | c
    · refine (mean_mono r (g' := fun x => ind (E x) * .ofReal 0 + ind (¬ E x) * .ofReal (binomial n 0 p)) fun a _ => ?_).trans ?_
      · by_cases h : E a
        · simp [h]
        · simpa [h] using ih 0
      · rw [split _ _ le_rfl (b0 0), binomial_succ_zero]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [b0 0])
    · refine (mean_mono r (g' := fun x => ind (E x) * .ofReal (binomial n c p) + ind (¬ E x) * .ofReal (binomial n (c + 1) p))
        fun a _ => ?_).trans ?_
      · by_cases h : E a
        · simpa [h, add_comm 1] using ih c
        · simpa [h] using ih (c + 1)
      · rw [split _ _ (b0 _) (b0 _), binomial_succ_succ]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [binomial_le_succ (n := n) (c := c) h0 h1])
end RimeCapped.Check
