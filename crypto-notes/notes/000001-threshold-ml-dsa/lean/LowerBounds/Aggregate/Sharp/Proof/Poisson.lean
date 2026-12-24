import LowerBounds.Aggregate.Proof.Pass
/-! # A count of independent events against a Poisson variable

Draw each of `n` coordinates uniformly, ask that coordinate `k` lies in a set `A k`, and count the coordinates that lie in a part
`B k` of it. Given the first event, the count is a sum of independent bits. A bit with mean at most `1 - exp(-θ)` is dominated by a
Poisson variable of mean `θ`, so the count is dominated by a Poisson variable whose mean is the sum of these. -/
noncomputable section
namespace LowerBounds.Aggregate.Sharp
open Classical Finset Real LowerBounds.Aggregate.MLDSA

/-- The first `j` terms of the series of `exp x`. -/
def E (j : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range j, x ^ i / i.factorial
/-- The chance that a Poisson variable of mean `x` is below `j`. -/
def below (x : ℝ) (j : ℕ) : ℝ := exp (-x) * E j x

theorem below_zero (x : ℝ) : below x 0 = 0 := by simp [below, E]
theorem below_le_one {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : below x j ≤ 1 := by
  rw [below, exp_neg, inv_mul_le_iff₀ (exp_pos x), mul_one]; exact sum_le_exp_of_nonneg hx j
theorem below_mono {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : below x j ≤ below x (j + 1) :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 j.le_succ) fun _ _ _ => by positivity)
    (exp_pos _).le

theorem E_step (j : ℕ) {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 ≤ θ) :
    E (j + 1) (x + θ) ≤ E (j + 1) x + (exp θ - 1) * E j x := by
  have h1 : ∀ i : ℕ, (x + θ) ^ i / i.factorial =
      ∑ m ∈ range (i + 1), x ^ m / m.factorial * (θ ^ (i - m) / (i - m).factorial) := fun i => by
    rw [add_pow, sum_div]
    refine sum_congr rfl fun m hm => ?_
    rw [Nat.cast_choose ℝ (Nat.lt_succ_iff.1 (mem_range.1 hm))]
    have := (Nat.factorial_pos m).ne'; have := (Nat.factorial_pos (i - m)).ne'; have := (Nat.factorial_pos i).ne'
    field_simp
  have h2 : E (j + 1) (x + θ) =
      ∑ m ∈ range (j + 1), x ^ m / m.factorial * ∑ b ∈ range (j + 1 - m), θ ^ b / b.factorial := by
    rw [E, sum_congr rfl fun i _ => h1 i]
    simp only [mul_sum]
    exact sum_range_diag_flip (j + 1) fun m b => x ^ m / m.factorial * (θ ^ b / b.factorial)
  have h3 : ∑ m ∈ range j, x ^ m / m.factorial * ∑ b ∈ range (j + 1 - m), θ ^ b / b.factorial ≤ E j x * exp θ := by
    rw [E, sum_mul]
    exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hθ _) (by positivity)
  have h4 : E (j + 1) x = E j x + x ^ j / j.factorial := sum_range_succ _ _
  rw [h2, sum_range_succ, h4, Nat.add_sub_cancel_left, sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one]
  linarith

/-- A further mean `θ` lowers the chance at least as much as one more bit of mean `1 - exp(-θ)` does. -/
theorem below_step (j : ℕ) {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 ≤ θ) :
    below (x + θ) (j + 1) ≤ exp (-θ) * below x (j + 1) + (1 - exp (-θ)) * below x j := by
  have h := mul_le_mul_of_nonneg_left (E_step j hx hθ) (mul_pos (exp_pos (-x)) (exp_pos (-θ))).le
  have e : exp (-θ) * exp θ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [below, below, below, neg_add, exp_add]
  refine h.trans (le_of_eq ?_)
  linear_combination exp (-x) * E j x * e

theorem below_anti (j : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : below y j ≤ below x j := by
  cases j with
  | zero => rw [below_zero, below_zero]
  | succ j =>
    have h := below_step j hx (sub_nonneg.2 hxy)
    have e : exp (-(y - x)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    rw [add_sub_cancel] at h
    nlinarith [below_mono hx j]

/-- A uniform pair: first one part, then the other. -/
theorem Pr_prod {X Y : Type} [Fintype X] [Fintype Y] (Q : X × Y → Prop) : Pr Q = Ex fun x => Pr fun y => Q (x, y) := by
  simp only [Pr_eq_Ex]
  unfold Ex
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div, mul_comm]

theorem Pr_mem {α : Type} [Fintype α] (S : Finset α) : (Pr fun t => t ∈ S) = #S / Fintype.card α :=
  congrArg (fun s : Finset α => (#s : ℝ) / Fintype.card α) (by ext t; simp)

theorem Ex_mem {α : Type} [Fintype α] (S : Finset α) : (Ex fun t => if t ∈ S then (1 : ℝ) else 0) = #S / Fintype.card α := by
  rw [← Pr_mem, Pr_eq_Ex]; congr!

theorem count_succ {n : ℕ} (P : Fin (n + 1) → Prop) : count P = (if P 0 then 1 else 0) + count fun k : Fin n => P k.succ := by
  unfold count; convert Fin.card_filter_univ_succ' P

/-- **The count against a Poisson variable.** -/
theorem count_below {α : Type} [Fintype α] [Nonempty α] : ∀ {n : ℕ} (A B : Fin n → Finset α) (θ : Fin n → ℝ),
    (∀ k, B k ⊆ A k) → (∀ k, 0 ≤ θ k) → (∀ k, (#(B k) : ℝ) ≤ (1 - exp (-θ k)) * #(A k)) → ∀ j : ℕ,
    (∏ k, (#(A k) / Fintype.card α : ℝ)) * below (∑ k, θ k) j ≤
      Pr fun w : Fin n → α => (∀ k, w k ∈ A k) ∧ (count fun k => w k ∈ B k) < j
  | _, _, _, _, _, _, _, 0 => by rw [below_zero, mul_zero]; exact Pr_nonneg _
  | 0, A, B, θ, _, _, _, j + 1 => by
    rw [Fin.prod_univ_zero, one_mul, Pr_congr (F := fun _ => True) fun w => iff_true_intro ⟨fun k => k.elim0, by simp [count]⟩,
      Pr_true]
    exact below_le_one (by simp) _
  | n + 1, A, B, θ, hs, h0, hB, j + 1 => by
    have ih := count_below (fun k => A k.succ) (fun k => B k.succ) (fun k => θ k.succ) (fun k => hs k.succ)
      (fun k => h0 k.succ) fun k => hB k.succ
    have x0 : 0 ≤ ∑ k : Fin n, θ k.succ := sum_nonneg fun k _ => h0 _
    have c0 : 0 ≤ ∏ k : Fin n, (#(A k.succ) / Fintype.card α : ℝ) := prod_nonneg fun k _ => by positivity
    have st := below_step j x0 (h0 0)
    have mo := below_mono x0 j
    have a := ih (j + 1)
    have b := ih j
    rw [← Pr_equiv (Fin.consEquiv fun _ => α), Pr_prod, Fin.sum_univ_succ, Fin.prod_univ_succ, add_comm (θ 0)]
    generalize (∏ k : Fin n, (#(A k.succ) / Fintype.card α : ℝ)) = c at *
    generalize (∑ k : Fin n, θ k.succ) = x at *
    have e : ∀ t : α, (if t ∈ B 0 then (1 : ℝ) else 0) * (c * below x j - c * below x (j + 1)) +
        (if t ∈ A 0 then (1 : ℝ) else 0) * (c * below x (j + 1)) ≤
        Pr fun w : Fin n → α => (∀ k, (Fin.consEquiv fun _ => α) (t, w) k ∈ A k) ∧
          (count fun k => (Fin.consEquiv fun _ => α) (t, w) k ∈ B k) < j + 1 := fun t => by
      simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, count_succ, Fin.cons_zero, Fin.cons_succ]
      by_cases hb : t ∈ B 0
      · simp only [hb, hs 0 hb, if_true, true_and, one_mul, sub_add_cancel]
        exact b.trans (Pr_mono fun w hw => ⟨hw.1, by omega⟩)
      · by_cases ha : t ∈ A 0
        · simpa only [hb, ha, if_true, if_false, true_and, one_mul, zero_mul, zero_add] using a
        · simp only [hb, ha, if_false, zero_mul, zero_add]; exact Pr_nonneg _
    refine le_trans ?_ (Ex_mono e)
    rw [Ex_add, Ex_mul_const, Ex_mul_const, Ex_mem, Ex_mem]
    have q0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    have hB0 := div_le_div_of_nonneg_right (hB 0) q0.le
    rw [mul_div_assoc] at hB0
    have u0 : 0 ≤ (#(A 0) / Fintype.card α : ℝ) := by positivity
    generalize (#(A 0) / Fintype.card α : ℝ) = u at *
    generalize (#(B 0) / Fintype.card α : ℝ) = v at *
    nlinarith [mul_le_mul_of_nonneg_left st (mul_nonneg u0 c0), mul_nonneg (mul_nonneg c0 (sub_nonneg.2 hB0)) (sub_nonneg.2 mo)]
end LowerBounds.Aggregate.Sharp
