import Rime.Proof.Lemmas.Sampler.Analysis1

open scoped BigOperators

namespace Rime.Lemmas.Sampler.Analysis

theorem fdiv_eq {a b : ℤ} (hb : 0 < b) : Int.fdiv a b = a / b := by
  rw [Int.fdiv_eq_ediv]; simp [hb.le]

theorem fdiv_le {a b : ℤ} (hb : 0 < b) : ((Int.fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  rw [fdiv_eq hb, le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem lt_fdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / b - 1 < ((Int.fdiv a b : ℤ) : ℝ) := by
  rw [fdiv_eq hb, sub_lt_iff_lt_add, div_lt_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.lt_ediv_add_one_mul_self a hb

theorem two256_pos : (0 : ℝ) < 2 ^ 256 := by positivity

theorem mulF_le (x y : ℤ) : ((mulF x y : ℤ) : ℝ) ≤ (x : ℝ) * y / 2 ^ 256 := by
  have := fdiv_le (a := x * y) (b := 2 ^ 256) (by positivity)
  unfold mulF; push_cast at this ⊢; norm_num at this ⊢; exact this

theorem lt_mulF (x y : ℤ) : (x : ℝ) * y / 2 ^ 256 - 1 < ((mulF x y : ℤ) : ℝ) := by
  have := lt_fdiv (a := x * y) (b := 2 ^ 256) (by positivity)
  unfold mulF; push_cast at this ⊢; norm_num at this ⊢; exact this

theorem real_exp_bound' {x : ℝ} {n : ℕ} (hx : |x| / n.succ ≤ 1 / 2) :
    |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / m.factorial| ≤ |x| ^ n / n.factorial * 2 := by
  have hxc : ‖(x : ℂ)‖ / n.succ ≤ 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.exp_bound' hxc
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  convert h using 1
  have e : Complex.exp (x : ℂ) - ∑ m ∈ Finset.range n, (x : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp x - ∑ m ∈ Finset.range n, x ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs]

theorem qstep {t w : ℤ} (hw : 0 ≤ w) {i : ℕ} (hi : 1 ≤ i) :
    |((Int.fdiv (-(mulF t w)) (2 * (i : ℤ)) : ℤ) : ℝ) + (t : ℝ) * ((w : ℝ) / 2 ^ 257) / i| < 1 := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have h2i : (0 : ℤ) < 2 * (i : ℤ) := by omega
  have hM1 := mulF_le t w
  have hM2 := lt_mulF t w
  have hf1 := fdiv_le (a := -(mulF t w)) h2i
  have hf2 := lt_fdiv (a := -(mulF t w)) h2i
  push_cast at hf1 hf2
  set M : ℝ := ((mulF t w : ℤ) : ℝ)
  set F : ℝ := ((Int.fdiv (-(mulF t w)) (2 * (i : ℤ)) : ℤ) : ℝ)
  have e : (t : ℝ) * ((w : ℝ) / 2 ^ 257) / i = ((t : ℝ) * w / 2 ^ 256) / (2 * i) := by
    rw [pow_succ]; field_simp
  rw [e, abs_lt]
  have h2i' : (0 : ℝ) < 2 * i := by positivity
  constructor
  ·
    have : -M / (2 * i) ≥ -((t : ℝ) * w / 2 ^ 256) / (2 * i) := by
      apply div_le_div_of_nonneg_right _ h2i'.le; linarith
    have : -((t : ℝ) * w / 2 ^ 256) / (2 * i) = -(((t : ℝ) * w / 2 ^ 256) / (2 * i)) := by ring
    linarith
  ·
    have h3 : -M / (2 * i) < (-((t : ℝ) * w / 2 ^ 256) + 1) / (2 * i) := by
      apply div_lt_div_of_pos_right _ h2i'; linarith
    have h4 : (-((t : ℝ) * w / 2 ^ 256) + 1) / (2 * i) = -(((t : ℝ) * w / 2 ^ 256) / (2 * i)) + 1 / (2 * i) := by
      field_simp
    have h5 : 1 / (2 * (i : ℝ)) ≤ 1 := by
      rw [div_le_one h2i']; have : (1 : ℝ) ≤ i := by exact_mod_cast hi
      linarith
    linarith

noncomputable def tau (x : ℝ) (k : ℕ) : ℝ := 2 ^ 256 * (-x) ^ k / k.factorial

theorem tau_succ (x : ℝ) (k : ℕ) : tau x (k + 1) = -(tau x k) * x / (k + 1) := by
  unfold tau; rw [Nat.factorial_succ]; push_cast; field_simp; ring

def cq (k : ℕ) : ℝ := if k = 0 then 0 else if k = 1 then 1 else 3

def qF (w : ℤ) (qt : ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  (qt.1 + Int.fdiv (-(mulF qt.2 w)) (2 * (i : ℤ)), Int.fdiv (-(mulF qt.2 w)) (2 * (i : ℤ)))

theorem qExp_eq (w : ℤ) : qExp w = ((List.range' 1 80).foldl (qF w) (one, one)).1 := rfl

theorem qloop {w : ℤ} (hw : 0 ≤ w) (hx : (w : ℝ) / 2 ^ 257 ≤ 2) : ∀ k : ℕ,
    |(((List.range' 1 k).foldl (qF w) (one, one)).2 : ℝ) - tau ((w : ℝ) / 2 ^ 257) k| ≤ cq k ∧
    |(((List.range' 1 k).foldl (qF w) (one, one)).1 : ℝ) -
      ∑ i ∈ Finset.range (k + 1), tau ((w : ℝ) / 2 ^ 257) i| ≤ 3 * k
  | 0 => by norm_num [tau, cq, one]
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := qloop hw hx k
    have hx0 : 0 ≤ (w : ℝ) / 2 ^ 257 := by positivity
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      show 1 + 1 * k = k + 1 by omega]
    generalize (List.range' 1 k).foldl (qF w) (one, one) = st at ih1 ih2 ⊢
    generalize hxdef : (w : ℝ) / 2 ^ 257 = x at ih1 ih2 hx hx0 ⊢
    have hs := qstep (t := st.2) hw (i := k + 1) (by omega)
    rw [hxdef] at hs
    simp only [qF]
    generalize hT : ((Int.fdiv (-(mulF st.2 w)) (2 * ((k + 1 : ℕ) : ℤ)) : ℤ) : ℝ) = T at hs
    have hT' : ((Int.fdiv (-(mulF st.2 w)) (2 * ((k + 1 : ℕ) : ℤ)) : ℤ) : ℝ) = T := hT
    push_cast at hs hT' ⊢
    rw [hT']
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hterm : |T - tau x (k + 1)| ≤ cq (k + 1) := by
      rw [tau_succ]
      have e : T - -tau x k * x / (↑k + 1) =
          (T + (st.2 : ℝ) * x / (↑k + 1)) - ((st.2 : ℝ) - tau x k) * x / (↑k + 1) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have hb : |((st.2 : ℝ) - tau x k) * x / (↑k + 1)| ≤ cq k * (2 / (k + 1)) := by
        rw [abs_div, abs_mul, abs_of_nonneg hx0, abs_of_pos hk0, mul_div_assoc]
        exact mul_le_mul ih1 (div_le_div_of_nonneg_right hx hk0.le) (by positivity)
          (by unfold cq; split_ifs <;> norm_num)
      have hc : cq k * (2 / ((k : ℝ) + 1)) + 1 ≤ cq (k + 1) := by
        unfold cq
        rcases Nat.lt_or_ge k 2 with h | h
        · interval_cases k <;> norm_num
        · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h
          simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k + 1 ≠ 0 by omega,
            show k + 1 ≠ 1 by omega, if_false]
          have : 3 * (2 / ((k : ℝ) + 1)) ≤ 2 := by
            rw [mul_div_assoc', div_le_iff₀ hk0]; linarith
          linarith
      have := hs.le
      linarith
    refine ⟨hterm, ?_⟩
    rw [Finset.sum_range_succ]
    have e2 : ((st.1 : ℝ) + T) - (∑ i ∈ Finset.range (k + 1), tau x i + tau x (k + 1)) =
        ((st.1 : ℝ) - ∑ i ∈ Finset.range (k + 1), tau x i) + (T - tau x (k + 1)) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    have : cq (k + 1) ≤ 3 := by unfold cq; split_ifs <;> norm_num
    linarith

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 400 in
theorem two_pow_le_fact81_nat : (2 : ℕ) ^ 338 ≤ Nat.factorial 81 := Nat.le_of_ble_eq_true rfl

theorem two_pow_le_fact81 : (2 : ℝ) ^ 338 ≤ (Nat.factorial 81 : ℝ) := by
  exact_mod_cast two_pow_le_fact81_nat

theorem q_bound {w : ℤ} (hw : 0 ≤ w) (hx : (w : ℝ) / 2 ^ 257 ≤ 2) :
    |((qExp w : ℤ) : ℝ) - 2 ^ 256 * Real.exp (-((w : ℝ) / 2 ^ 257))| ≤ 241 := by
  have h1 := (qloop hw hx 80).2
  rw [← qExp_eq] at h1
  set x : ℝ := (w : ℝ) / 2 ^ 257
  have hx0 : 0 ≤ x := by positivity
  have hsum : ∑ i ∈ Finset.range (80 + 1), tau x i = 2 ^ 256 * ∑ i ∈ Finset.range 81, (-x) ^ i / i.factorial := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by unfold tau; ring)
  rw [hsum] at h1
  have h2 := real_exp_bound' (x := -x) (n := 81) (by rw [abs_neg, abs_of_nonneg hx0]; norm_num; linarith)
  rw [abs_neg, abs_of_nonneg hx0] at h2
  have h3 : x ^ 81 / (Nat.factorial 81 : ℝ) * 2 ≤ 2 ^ 82 / 2 ^ 338 := by
    have hx81 : x ^ 81 ≤ 2 ^ 81 := pow_le_pow_left₀ hx0 hx 81
    calc x ^ 81 / (Nat.factorial 81 : ℝ) * 2 ≤ 2 ^ 81 / (Nat.factorial 81 : ℝ) * 2 := by gcongr
      _ ≤ 2 ^ 81 / 2 ^ 338 * 2 := by gcongr; exact two_pow_le_fact81
      _ = 2 ^ 82 / 2 ^ 338 := by ring
  have h4 : |2 ^ 256 * ∑ i ∈ Finset.range 81, (-x) ^ i / i.factorial - 2 ^ 256 * Real.exp (-x)| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos two256_pos, abs_sub_comm]
    have h338 : (2 : ℝ) ^ 256 * (2 ^ 82 / 2 ^ 338) = 1 := by
      rw [show (338 : ℕ) = 256 + 82 from rfl, pow_add]; field_simp
    calc 2 ^ 256 * |Real.exp (-x) - ∑ i ∈ Finset.range 81, (-x) ^ i / i.factorial|
        ≤ 2 ^ 256 * (2 ^ 82 / 2 ^ 338) := by gcongr; exact h2.trans h3
      _ = 1 := h338
  calc |((qExp w : ℤ) : ℝ) - 2 ^ 256 * Real.exp (-x)|
      ≤ |((qExp w : ℤ) : ℝ) - 2 ^ 256 * ∑ i ∈ Finset.range 81, (-x) ^ i / i.factorial| +
        |2 ^ 256 * ∑ i ∈ Finset.range 81, (-x) ^ i / i.factorial - 2 ^ 256 * Real.exp (-x)| := abs_sub_le _ _ _
    _ ≤ 3 * (80 : ℕ) + 1 := add_le_add h1 h4
    _ = 241 := by norm_num

theorem mulF_nonneg {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mulF x y := by
  unfold mulF; rw [fdiv_eq (by positivity)]; exact Int.ediv_nonneg (mul_nonneg hx hy) (by positivity)

theorem ea_bounds {q : ℤ} (hq0 : 0 ≤ q) (hq1 : (q : ℝ) ≤ 2 ^ 256) : ∀ k : ℕ,
    0 ≤ (ea q (mulF q q) k).2 ∧ (((ea q (mulF q q) k).2 : ℤ) : ℝ) ≤ 2 ^ 256 * ((q : ℝ) / 2 ^ 256) ^ (2 * k + 1) ∧
    |(((ea q (mulF q q) k).2 : ℤ) : ℝ) - 2 ^ 256 * ((q : ℝ) / 2 ^ 256) ^ (2 * k + 1)| ≤ 2 * (k : ℝ) ∧
    0 ≤ (ea q (mulF q q) k).1 ∧ (((ea q (mulF q q) k).1 : ℤ) : ℝ) ≤ 2 ^ 256 * ((q : ℝ) / 2 ^ 256) ^ (k ^ 2) ∧
    |(((ea q (mulF q q) k).1 : ℤ) : ℝ) - 2 ^ 256 * ((q : ℝ) / 2 ^ 256) ^ (k ^ 2)| ≤ (k : ℝ) ^ 2
  | 0 => by
    have h1 : (2 : ℝ) ^ 256 * ((q : ℝ) / 2 ^ 256) ^ (2 * 0 + 1) = q := by
      rw [mul_zero, zero_add, pow_one, mul_div_cancel₀ _ two256_pos.ne']
    have h2 : (2 : ℝ) ^ 256 * ((q : ℝ) / 2 ^ 256) ^ (0 ^ 2) = ((one : ℤ) : ℝ) := by
      norm_num [one]
    show 0 ≤ q ∧ (q : ℝ) ≤ _ ∧ |(q : ℝ) - _| ≤ _ ∧ 0 ≤ one ∧ ((one : ℤ) : ℝ) ≤ _ ∧ |((one : ℤ) : ℝ) - _| ≤ _
    rw [h1, h2]
    refine ⟨hq0, le_rfl, by simp, by norm_num [one], le_rfl, by simp⟩
  | k + 1 => by
    obtain ⟨hA0, hAu, hAe, hE0, hEu, hEe⟩ := ea_bounds hq0 hq1 k
    rw [show ea q (mulF q q) (k + 1) = (mulF (ea q (mulF q q) k).1 (ea q (mulF q q) k).2,
      mulF (ea q (mulF q q) k).2 (mulF q q)) from rfl]
    dsimp only
    have mA1 := mulF_le (ea q (mulF q q) k).2 (mulF q q)
    have mA2 := lt_mulF (ea q (mulF q q) k).2 (mulF q q)
    have mE1 := mulF_le (ea q (mulF q q) k).1 (ea q (mulF q q) k).2
    have mE2 := lt_mulF (ea q (mulF q q) k).1 (ea q (mulF q q) k).2
    have mb1 := mulF_le q q
    have mb2 := lt_mulF q q
    have hb0 : 0 ≤ mulF q q := mulF_nonneg hq0 hq0
    have nA := mulF_nonneg hA0 hb0
    have nE := mulF_nonneg hE0 hA0
    generalize (ea q (mulF q q) k).2 = A at *
    generalize (ea q (mulF q q) k).1 = E at *
    generalize mulF q q = b at *
    generalize mulF A b = A' at *
    generalize mulF E A = E' at *
    push_cast at *
    generalize hK : (2 : ℝ) ^ 256 = K at *
    have hK0 : 0 < K := hK ▸ two256_pos
    generalize hθ : (q : ℝ) / K = θ at *
    have hθ0 : 0 ≤ θ := hθ ▸ div_nonneg (by exact_mod_cast hq0) hK0.le
    have hθ1 : θ ≤ 1 := hθ ▸ (div_le_one hK0).2 hq1
    have hqK : (q : ℝ) = K * θ := by rw [← hθ]; field_simp
    have hpow : ∀ n : ℕ, θ ^ n ≤ 1 := fun n => pow_le_one₀ hθ0 hθ1
    have hpow0 : ∀ n : ℕ, 0 ≤ θ ^ n := fun n => pow_nonneg hθ0 n
    have hbu : (b : ℝ) ≤ K * θ ^ 2 := by
      calc (b : ℝ) ≤ (q : ℝ) * q / K := mb1
        _ = K * θ ^ 2 := by rw [hqK]; field_simp
    have hbl : K * θ ^ 2 - 1 < (b : ℝ) := by
      calc K * θ ^ 2 - 1 = (q : ℝ) * q / K - 1 := by rw [hqK]; field_simp
        _ < _ := mb2
    have hAr : (0 : ℝ) ≤ A := by exact_mod_cast hA0
    have hEr : (0 : ℝ) ≤ E := by exact_mod_cast hE0
    have hbr : (0 : ℝ) ≤ b := by exact_mod_cast hb0
    have hA1 : (A : ℝ) ≤ K := hAu.trans (by have := hpow (2 * k + 1); nlinarith)
    have hE1 : (E : ℝ) ≤ K := hEu.trans (by have := hpow (k ^ 2); nlinarith)
    have hb1 : (b : ℝ) ≤ K := hbu.trans (by have := hpow 2; nlinarith)
    have eA : θ ^ (2 * (k + 1) + 1) = θ ^ (2 * k + 1) * θ ^ 2 := by rw [← pow_add]; ring_nf
    have eE : θ ^ ((k + 1) ^ 2) = θ ^ (k ^ 2) * θ ^ (2 * k + 1) := by rw [← pow_add]; ring_nf
    rw [eA, eE]
    have uA : (A' : ℝ) ≤ K * (θ ^ (2 * k + 1) * θ ^ 2) :=
      calc (A' : ℝ) ≤ (A : ℝ) * b / K := mA1
        _ ≤ (K * θ ^ (2 * k + 1)) * (K * θ ^ 2) / K := by gcongr
        _ = K * (θ ^ (2 * k + 1) * θ ^ 2) := by field_simp
    have keyA : |(A : ℝ) * b / K - K * (θ ^ (2 * k + 1) * θ ^ 2)| ≤ 2 * k + 1 := by
      have e : (A : ℝ) * b / K - K * (θ ^ (2 * k + 1) * θ ^ 2) =
          ((A : ℝ) - K * θ ^ (2 * k + 1)) * (b / K) + θ ^ (2 * k + 1) * ((b : ℝ) - K * θ ^ 2) := by
        field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hbr hK0.le), abs_of_nonneg (hpow0 _)]
      have hbb : (b : ℝ) / K ≤ 1 := (div_le_one hK0).2 hb1
      have hbe : |(b : ℝ) - K * θ ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h1 := hpow (2 * k + 1)
      calc |(A : ℝ) - K * θ ^ (2 * k + 1)| * (b / K) + θ ^ (2 * k + 1) * |(b : ℝ) - K * θ ^ 2|
          ≤ (2 * k) * 1 + 1 * 1 := by gcongr
        _ = 2 * k + 1 := by ring
    have uE : (E' : ℝ) ≤ K * (θ ^ (k ^ 2) * θ ^ (2 * k + 1)) :=
      calc (E' : ℝ) ≤ (E : ℝ) * A / K := mE1
        _ ≤ (K * θ ^ (k ^ 2)) * (K * θ ^ (2 * k + 1)) / K := by gcongr
        _ = K * (θ ^ (k ^ 2) * θ ^ (2 * k + 1)) := by field_simp
    have keyE : |(E : ℝ) * A / K - K * (θ ^ (k ^ 2) * θ ^ (2 * k + 1))| ≤ (k : ℝ) ^ 2 + 2 * k := by
      have e : (E : ℝ) * A / K - K * (θ ^ (k ^ 2) * θ ^ (2 * k + 1)) =
          ((E : ℝ) - K * θ ^ (k ^ 2)) * (A / K) + θ ^ (k ^ 2) * ((A : ℝ) - K * θ ^ (2 * k + 1)) := by
        field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hAr hK0.le), abs_of_nonneg (hpow0 _)]
      have hAA : (A : ℝ) / K ≤ 1 := (div_le_one hK0).2 hA1
      have h1 := hpow (k ^ 2)
      calc |(E : ℝ) - K * θ ^ (k ^ 2)| * (A / K) + θ ^ (k ^ 2) * |(A : ℝ) - K * θ ^ (2 * k + 1)|
          ≤ (k : ℝ) ^ 2 * 1 + 1 * (2 * k) := by gcongr
        _ = (k : ℝ) ^ 2 + 2 * k := by ring
    refine ⟨nA, uA, ?_, nE, uE, ?_⟩
    · rw [abs_le] at keyA ⊢; constructor <;> linarith
    · rw [abs_le] at keyE ⊢; constructor <;> nlinarith

end Rime.Lemmas.Sampler.Analysis
