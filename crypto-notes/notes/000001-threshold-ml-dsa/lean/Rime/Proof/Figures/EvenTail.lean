import Rime.Proof.Figures.PickBase
open Common
namespace Rime.Constants
open Classical Finset Real
open scoped ENNReal
variable {α β ι : Type}
theorem avg_mul (p : PMF α) (c : ℝ≥0∞) (F : α → ℝ≥0∞) : avg p (fun x => c * F x) = c * avg p F := by
  simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem chance_mono {p : PMF α} {E E' : α → Prop} (h : ∀ x, E x → E' x) : chance p E ≤ chance p E' :=
  p.toOuterMeasure.mono h
theorem chance_or (p : PMF α) (E E' : α → Prop) : chance p (fun x => E x ∨ E' x) ≤ chance p E + chance p E' :=
  MeasureTheory.measure_union_le (μ := p.toOuterMeasure) {x | E x} {x | E' x}
theorem chance_some (p : PMF α) (s : Finset ι) (E : ι → α → Prop) :
    chance p (fun x => ∃ i ∈ s, E i x) ≤ ∑ i ∈ s, chance p (E i) := by
  simp only [chance_eq, ← avg_sum]
  refine avg_mono fun x => ?_
  split_ifs with h
  · obtain ⟨i, hi, hx⟩ := h
    exact le_trans (by simp [hx]) (single_le_sum (f := fun i => if E i x then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hi)
  · exact zero_le
theorem tail [Fintype α] [Fintype β] [Nonempty β] [DecidableEq α] [Fintype (α → β)] (S : β → Prop) {p l : ℝ} (k : ℝ)
    (hp : chance (unif β) S ≤ .ofReal p) (p0 : 0 ≤ p) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    chance (unif (α → β)) (fun f => k < #{a | S (f a)}) ≤ .ofReal (exp (Fintype.card α * p * (l + l ^ 2) - l * k)) := by
  have hq : exp l ≤ 1 + (l + l ^ 2) := by
    have := abs_exp_sub_one_sub_id_le (x := l) (by rwa [abs_of_nonneg l0])
    linarith [le_abs_self (exp l - 1 - l)]
  have one : avg (unif β) (fun b => if S b then .ofReal (exp l) else 1) ≤ .ofReal (exp (p * (l + l ^ 2))) := by
    calc _ ≤ avg (unif β) (fun b => 1 + .ofReal (l + l ^ 2) * if S b then 1 else 0) := avg_mono fun b => by
          split_ifs
          · rw [mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
            exact ENNReal.ofReal_le_ofReal hq
          · simp
      _ ≤ 1 + .ofReal (l + l ^ 2) * .ofReal p := by
          rw [avg_add, avg_one, avg_mul, ← chance_eq]; gcongr
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (p * (l + l ^ 2))])
  calc _ ≤ avg (unif (α → β)) (fun f => .ofReal (exp (-(l * k))) * ∏ a, if S (f a) then .ofReal (exp l) else 1) := by
        rw [chance_eq]
        refine avg_mono fun f => ?_
        split_ifs with h
        · rw [prod_ite, prod_const, prod_const_one, mul_one, ← ENNReal.ofReal_pow (exp_pos _).le,
            ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_nat_mul, ← exp_add, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (one_le_exp ?_)
          nlinarith [mul_le_mul_of_nonneg_left h.le l0]
        · exact zero_le
    _ ≤ .ofReal (exp (-(l * k))) * .ofReal (exp (p * (l + l ^ 2))) ^ Fintype.card α := by
        rw [avg_mul, avg_prod fun _ b => if S b then .ofReal (exp l) else 1, prod_const, card_univ]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_nat_mul, ← exp_add]
        congr 2; ring
theorem exp_neg_le {x : ℝ} (n : ℕ) (h : n * 0.6931471808 ≤ x) : exp (-x) ≤ 1 / 2 ^ n := by
  have e : (1 / 2 ^ n : ℝ) = exp (-(n * log 2)) := by rw [exp_neg, exp_nat_mul, exp_log (by norm_num), one_div]
  rw [e]
  have := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n)
  exact exp_le_exp.2 (by linarith)
end Rime.Constants
