import Rime.Proof.Lemmas.Sampler.WAllStmt

open scoped BigOperators
open Finset

namespace Rime.Lemmas.Sampler.WAll
open Rime.Lemmas.Sampler

theorem fdiv_bounds' (a : ℤ) {m : ℤ} (hm : 0 < m) :
    (a : ℝ) / m - 1 < ((Int.fdiv a m : ℤ) : ℝ) ∧ ((Int.fdiv a m : ℤ) : ℝ) ≤ (a : ℝ) / m := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hm.le]
  have h1 := Int.mul_ediv_add_emod a m
  have h2 := Int.emod_nonneg a hm.ne'
  have h3 := Int.emod_lt_of_pos a hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (a : ℝ) = m * ((a / m : ℤ) : ℝ) + ((a % m : ℤ) : ℝ) := by exact_mod_cast h1.symm
  have h2' : (0 : ℝ) ≤ ((a % m : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((a % m : ℤ) : ℝ) < m := by exact_mod_cast h3
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hm']; nlinarith
  · rw [le_div_iff₀ hm']; nlinarith

def qStep (w : ℤ) (qt : ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  (qt.1 + Int.fdiv (-(mulF qt.2 w)) (2 * (i : ℤ)), Int.fdiv (-(mulF qt.2 w)) (2 * (i : ℤ)))

theorem qExp_eq (w : ℤ) : qExp w = ((List.range' 1 80).foldl (qStep w) (one, one)).1 := rfl

noncomputable def Tq (y : ℝ) (i : ℕ) : ℝ := (2 : ℝ) ^ 256 * (-y) ^ i / (i.factorial : ℝ)

theorem one_real' : ((one : ℤ) : ℝ) = (2 : ℝ) ^ 256 := by unfold one; push_cast; ring

theorem step_err (w : ℤ) (hw0 : 0 ≤ w) (t : ℤ) (i : ℕ) (hi : 1 ≤ i) :
    |((Int.fdiv (-(mulF t w)) (2 * (i : ℤ)) : ℤ) : ℝ) - (t : ℝ) * (-((w : ℝ) / (2 * 2 ^ 256))) / i| ≤ 1 := by
  have hO : (0 : ℝ) < 2 ^ 256 := by positivity
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h2i : (0 : ℤ) < 2 * (i : ℤ) := by omega
  obtain ⟨a1, a2⟩ := fdiv_bounds' (t * w) (m := 2 ^ 256) (by positivity)
  have e256 : (((2 : ℤ) ^ 256 : ℤ) : ℝ) = (2 : ℝ) ^ 256 := by push_cast; ring
  rw [e256, Int.cast_mul] at a1 a2
  set fl := ((Int.fdiv (t * w) (2 ^ 256) : ℤ) : ℝ) with hfl
  obtain ⟨b1, b2⟩ := fdiv_bounds' (-(mulF t w)) h2i
  have e2i : (((2 : ℤ) * (i : ℤ) : ℤ) : ℝ) = 2 * (i : ℝ) := by push_cast; ring
  rw [e2i] at b1 b2
  have hm : ((mulF t w : ℤ) : ℝ) = fl := rfl
  push_cast at b1 b2
  rw [hm] at b1 b2
  set u := (t : ℝ) * w / 2 ^ 256 with hu
  have hu' : (t : ℝ) * (-((w : ℝ) / (2 * 2 ^ 256))) / i = -u / (2 * i) := by
    rw [hu]; field_simp
  rw [hu']
  have hpos : (0 : ℝ) < 2 * i := by linarith
  have c1 : -fl / (2 * i) - 1 < ((Int.fdiv (-(mulF t w)) (2 * (i : ℤ)) : ℤ) : ℝ) := b1
  have c2 : ((Int.fdiv (-(mulF t w)) (2 * (i : ℤ)) : ℤ) : ℝ) ≤ -fl / (2 * i) := b2
  have d1 : -u / (2 * i) ≤ -fl / (2 * i) := by
    rw [div_le_div_iff_of_pos_right hpos]; have : (t : ℝ) * w / 2 ^ 256 = u := rfl; linarith
  have d2 : -fl / (2 * i) < -u / (2 * i) + 1 / (2 * i) := by
    rw [← add_div, div_lt_div_iff_of_pos_right hpos]; have : (t : ℝ) * w / 2 ^ 256 = u := rfl; linarith
  have d3 : 1 / (2 * (i : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
  rw [abs_le]; constructor <;> linarith

theorem Tq_succ (y : ℝ) (k : ℕ) : Tq y (k + 1) = Tq y k * (-y) / ((k : ℝ) + 1) := by
  unfold Tq
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem B_step (y : ℝ) (hy0 : 0 ≤ y) (hy2 : y ≤ 2) (k : ℕ) :
    ((min k 3 : ℕ) : ℝ) * y / ((k : ℝ) + 1) + 1 ≤ ((min (k + 1) 3 : ℕ) : ℝ) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k <;> norm_num <;> nlinarith
  · have e1 : min k 3 = 3 := by omega
    have e2 : min (k + 1) 3 = 3 := by omega
    rw [e1, e2]
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast h
    rw [div_add_one hk.ne', div_le_iff₀ hk]
    push_cast
    nlinarith

theorem fold_spec (w : ℤ) (hw0 : 0 ≤ w) (hw4 : w ≤ 4 * one) (k : ℕ) :
    |((((List.range' 1 k).foldl (qStep w) (one, one)).2 : ℤ) : ℝ) -
        Tq ((w : ℝ) / (2 * 2 ^ 256)) k| ≤ ((min k 3 : ℕ) : ℝ) ∧
      ∑ i ∈ range (k + 1), (Tq ((w : ℝ) / (2 * 2 ^ 256)) i - ((min i 3 : ℕ) : ℝ)) ≤
        ((((List.range' 1 k).foldl (qStep w) (one, one)).1 : ℤ) : ℝ) := by
  set y := (w : ℝ) / (2 * 2 ^ 256) with hy
  have hO : (0 : ℝ) < 2 ^ 256 := by positivity
  have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by exact_mod_cast hw0) (by positivity)
  have hy2 : y ≤ 2 := by
    rw [hy, div_le_iff₀ (by positivity)]
    have : (w : ℝ) ≤ 4 * 2 ^ 256 := by
      have := (Int.cast_le (R := ℝ)).2 hw4; rw [Int.cast_mul, one_real'] at this; simpa using this
    linarith
  induction k with
  | zero =>
    simp only [List.range'_zero, List.foldl_nil, one_real', Tq, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one, sub_self, abs_zero, Nat.zero_min, Nat.cast_zero, le_refl,
      true_and, zero_add, range_one, sum_singleton]
    simp
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, one_mul]
    set st := (List.range' 1 k).foldl (qStep w) (one, one) with hst
    have hi : 1 ≤ 1 + k := by omega
    have hstep := step_err w hw0 st.2 (1 + k) hi
    have e1 : ((1 + k : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [e1] at hstep
    have ht : ((qStep w st (1 + k)).2 : ℤ) = Int.fdiv (-(mulF st.2 w)) (2 * ((1 + k : ℕ) : ℤ)) := rfl
    have ht1 : ((qStep w st (1 + k)).1 : ℤ) = st.1 + Int.fdiv (-(mulF st.2 w)) (2 * ((1 + k : ℕ) : ℤ)) := rfl
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have herr : |(((qStep w st (1 + k)).2 : ℤ) : ℝ) - Tq y (k + 1)| ≤ ((min (k + 1) 3 : ℕ) : ℝ) := by
      rw [ht, Tq_succ]
      have hrw : (st.2 : ℝ) * -y / ((k : ℝ) + 1) - Tq y k * -y / ((k : ℝ) + 1) =
          ((st.2 : ℝ) - Tq y k) * (-y) / ((k : ℝ) + 1) := by ring
      have hmid : |((st.2 : ℝ) - Tq y k) * (-y) / ((k : ℝ) + 1)| ≤ ((min k 3 : ℕ) : ℝ) * y / ((k : ℝ) + 1) := by
        rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hy0, abs_of_pos hk]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih1 hy0) hk.le
      have hy' : -((w : ℝ) / (2 * 2 ^ 256)) = -y := by rw [hy]
      rw [hy'] at hstep
      calc _ = |((((Int.fdiv (-(mulF st.2 w)) (2 * ((1 + k : ℕ) : ℤ))) : ℤ) : ℝ) - (st.2 : ℝ) * -y / ((k : ℝ) + 1))
              + ((st.2 : ℝ) * -y / ((k : ℝ) + 1) - Tq y k * -y / ((k : ℝ) + 1))| := by ring_nf
        _ ≤ 1 + ((min k 3 : ℕ) : ℝ) * y / ((k : ℝ) + 1) := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · exact hstep
            · rw [hrw]; exact hmid
        _ ≤ _ := by linarith [B_step y hy0 hy2 k]
    refine ⟨herr, ?_⟩
    rw [sum_range_succ, ht1, Int.cast_add]
    have hlow : Tq y (k + 1) - ((min (k + 1) 3 : ℕ) : ℝ) ≤ (((qStep w st (1 + k)).2 : ℤ) : ℝ) := by
      have := (abs_le.1 herr).1; linarith
    rw [ht] at hlow
    linarith

noncomputable def fexp (y : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, (-y) ^ i / (i.factorial : ℝ)

theorem fexp_succ (y : ℝ) (n : ℕ) : fexp y (n + 1) = fexp y n + (-y) ^ n / (n.factorial : ℝ) := by
  simp [fexp, sum_range_succ]

theorem fexp_pair (y : ℝ) (hy0 : 0 ≤ y) (hy2 : y ≤ 2) (k : ℕ) : fexp y 6 ≤ fexp y (6 + 2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 6 + 2 * (k + 1) = (6 + 2 * k) + 1 + 1 := by ring
    rw [e, fexp_succ y (6 + 2 * k + 1), fexp_succ y (6 + 2 * k)]
    have h1 : (-y) ^ (6 + 2 * k) = y ^ (6 + 2 * k) := by
      rw [show 6 + 2 * k = 2 * (3 + k) by ring, pow_mul, pow_mul, neg_sq]
    have h2 : (-y) ^ (6 + 2 * k + 1) = -(y ^ (6 + 2 * k) * y) := by rw [pow_succ, h1]; ring
    rw [h1, h2]
    have hn : ((6 + 2 * k + 1).factorial : ℝ) = ((6 + 2 * k + 1 : ℕ) : ℝ) * ((6 + 2 * k).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hn]
    have hf : (0 : ℝ) < ((6 + 2 * k).factorial : ℝ) := by positivity
    have hp : 0 ≤ y ^ (6 + 2 * k) := pow_nonneg hy0 _
    have hm : (2 : ℝ) ≤ ((6 + 2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have key : y ^ (6 + 2 * k) * y / (((6 + 2 * k + 1 : ℕ) : ℝ) * ((6 + 2 * k).factorial : ℝ)) ≤
        y ^ (6 + 2 * k) / ((6 + 2 * k).factorial : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hf]
      nlinarith [mul_nonneg (mul_nonneg hp hf.le) (sub_nonneg.2 (le_trans hy2 hm))]
    have : fexp y 6 ≤ fexp y (6 + 2 * k) := ih
    rw [neg_div]
    linarith

theorem fexp6 (y : ℝ) (hy0 : 0 ≤ y) (hy2 : y ≤ 2) : 1 / 20 ≤ fexp y 6 := by
  have e : fexp y 6 - 1 / 20 = 1 / 60 + (2 - y) * y / 6 + (2 - y) ^ 3 * (2 + y) / 24 + (2 - y) ^ 5 / 120 := by
    simp only [fexp, sum_range_succ, sum_range_zero, Nat.factorial]
    push_cast
    ring
  have h : 0 ≤ 1 / 60 + (2 - y) * y / 6 + (2 - y) ^ 3 * (2 + y) / 24 + (2 - y) ^ 5 / 120 := by
    have : 0 ≤ 2 - y := by linarith
    positivity
  linarith

theorem fexp81 (y : ℝ) (hy0 : 0 ≤ y) (hy2 : y ≤ 2) : 1 / 20 ≤ fexp y 81 := by
  have h80 := fexp_pair y hy0 hy2 37
  have e : fexp y 81 = fexp y (6 + 2 * 37) + (-y) ^ 80 / ((80).factorial : ℝ) := fexp_succ y 80
  have hpos : 0 ≤ (-y) ^ 80 / ((80).factorial : ℝ) := by
    rw [show (80 : ℕ) = 2 * 40 by rfl, pow_mul, neg_sq]; positivity
  linarith [fexp6 y hy0 hy2]

theorem qpos : QPos := by
  intro w hw0 hw4
  set y := (w : ℝ) / (2 * 2 ^ 256) with hy
  have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by exact_mod_cast hw0) (by positivity)
  have hy2 : y ≤ 2 := by
    rw [hy, div_le_iff₀ (by positivity)]
    have : (w : ℝ) ≤ 4 * 2 ^ 256 := by
      have := (Int.cast_le (R := ℝ)).2 hw4; rw [Int.cast_mul, one_real'] at this; simpa using this
    linarith
  have hf := (fold_spec w hw0 hw4 80).2
  rw [← qExp_eq, ← hy] at hf
  have hsum : ∑ i ∈ range (80 + 1), (Tq y i - ((min i 3 : ℕ) : ℝ)) ≥ 2 ^ 256 * fexp y 81 - 243 := by
    rw [sum_sub_distrib]
    have h1 : ∑ i ∈ range (80 + 1), Tq y i = 2 ^ 256 * fexp y 81 := by
      rw [fexp, mul_sum]; refine sum_congr rfl fun i _ => ?_; unfold Tq; ring
    have h2 : ∑ i ∈ range (80 + 1), ((min i 3 : ℕ) : ℝ) ≤ 243 := by
      calc ∑ i ∈ range (80 + 1), ((min i 3 : ℕ) : ℝ) ≤ ∑ _i ∈ range (80 + 1), (3 : ℝ) :=
            sum_le_sum fun i _ => by exact_mod_cast Nat.min_le_right i 3
        _ = 243 := by simp; norm_num
    linarith
  have hlow : (1 / 20 : ℝ) * 2 ^ 256 - 243 ≤ ((qExp w : ℤ) : ℝ) := by
    have h81 := fexp81 y hy0 hy2
    have : (1 / 20 : ℝ) * 2 ^ 256 ≤ 2 ^ 256 * fexp y 81 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h81 (by positivity)
    linarith
  have : (0 : ℝ) ≤ ((qExp w : ℤ) : ℝ) := by
    have : (0 : ℝ) ≤ (1 / 20 : ℝ) * 2 ^ 256 - 243 := by norm_num
    linarith
  exact_mod_cast this

end Rime.Lemmas.Sampler.WAll
