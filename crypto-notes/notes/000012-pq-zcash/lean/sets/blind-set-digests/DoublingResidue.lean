import Mathlib
/-! Lemma 6: an identity for the distance to the nearest integer, and short multiples of an integer vector modulo q. -/
open Finset
namespace BlindSetDigests.DoublingResidue

/-- distance to the nearest integer -/
noncomputable def nn (t : ℝ) : ℝ := |t - round t|
noncomputable def f (t : ℝ) : ℝ := nn t - 2 * nn t ^ 2

theorem nn_nonneg (t : ℝ) : 0 ≤ nn t := abs_nonneg _
theorem nn_le_half (t : ℝ) : nn t ≤ 1 / 2 := abs_sub_round t
/-- nn is the distance to Z: a lower bound of all |t - z|, attained by definition -/
theorem nn_le (t : ℝ) (z : ℤ) : nn t ≤ |t - z| := round_le t z

theorem nn_eq (t : ℝ) (z : ℤ) (h : |t - z| ≤ 1 / 2) : nn t = |t - z| := by
  apply le_antisymm (nn_le t z)
  by_cases hz : round t = z
  · simp [nn, hz]
  · have h1 : (1 : ℤ) ≤ |round t - z| := Int.one_le_abs (sub_ne_zero.mpr hz)
    have h2 : (1 : ℝ) ≤ |(round t : ℝ) - z| := by exact_mod_cast h1
    have h3 : |(round t : ℝ) - z| ≤ |t - round t| + |t - z| := by
      have := abs_sub_le (round t : ℝ) t z
      rwa [abs_sub_comm (round t : ℝ) t] at this
    unfold nn; linarith

theorem nn_double (t : ℝ) : nn (2 * t) = 2 * nn t ∨ nn (2 * t) = 1 - 2 * nn t := by
  have hh := abs_le.mp (abs_sub_round t)
  rcases le_total (t - round t) (-(1/4)) with h | h
  · right
    have e : |2 * t - ((2 * round t - 1 : ℤ) : ℝ)| = 1 + 2 * (t - round t) := by
      push_cast; rw [abs_of_nonneg (by linarith [hh.1])]; ring
    rw [nn_eq (2 * t) (2 * round t - 1) (by rw [e]; linarith), e, nn, abs_of_nonpos (by linarith)]
    ring
  · rcases le_total (t - round t) (1/4) with h' | h'
    · left
      have e : |2 * t - ((2 * round t : ℤ) : ℝ)| = 2 * |t - round t| := by
        push_cast; rw [← mul_sub, abs_mul]; norm_num
      have : |t - round t| ≤ 1/4 := abs_le.mpr ⟨h, h'⟩
      rw [nn_eq (2 * t) (2 * round t) (by rw [e]; linarith), e, nn]
    · right
      have e : |2 * t - ((2 * round t + 1 : ℤ) : ℝ)| = 1 - 2 * (t - round t) := by
        push_cast; rw [abs_of_nonpos (by linarith [hh.2])]; ring
      rw [nn_eq (2 * t) (2 * round t + 1) (by rw [e]; linarith), e, nn, abs_of_nonneg (by linarith)]

theorem f_nonneg (t : ℝ) : 0 ≤ f t := by
  unfold f; nlinarith [nn_nonneg t, nn_le_half t]
theorem f_le (t : ℝ) : f t ≤ 1 / 8 := by
  unfold f; nlinarith [sq_nonneg (nn t - 1/4)]

/-- the one-step identity -/
theorem f_step (t : ℝ) : f t = nn (2 * t) ^ 2 / 2 + f (2 * t) / 2 := by
  unfold f
  rcases nn_double t with h | h <;> rw [h] <;> ring

theorem f_iter (t : ℝ) (J : ℕ) :
    f t = ∑ j ∈ range J, (1/2 : ℝ) ^ (j+1) * nn (2 ^ (j+1) * t) ^ 2 + (1/2) ^ J * f (2 ^ J * t) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, f_step (2 ^ J * t)]
    have : 2 * (2 ^ J * t) = 2 ^ (J+1) * t := by ring
    rw [this]; ring

/-- the infinite identity: sum over j of 2^-(j+1) nn(2^(j+1) t)^2 = nn t - 2 nn t^2 -/
theorem identity (t : ℝ) :
    HasSum (fun j : ℕ => (1/2 : ℝ) ^ (j+1) * nn (2 ^ (j+1) * t) ^ 2) (nn t - 2 * nn t ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
  have h0 : Filter.Tendsto (fun J : ℕ => (1/2 : ℝ) ^ J * f (2 ^ J * t)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun J : ℕ => (1/2 : ℝ) ^ J) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine squeeze_zero (fun J => mul_nonneg (by positivity) (f_nonneg _)) (fun J => ?_) h1
    have : (0:ℝ) ≤ (1/2 : ℝ) ^ J := by positivity
    nlinarith [f_le (2 ^ J * t)]
  have h2 := (tendsto_const_nhds (x := f t)).sub h0
  rw [sub_zero] at h2
  refine h2.congr (fun J => ?_)
  linarith [f_iter t J]

/-- weights 2, 1/2, ..., 2^-J -/
noncomputable def w (j : ℕ) : ℝ := if j = 0 then 2 else (1/2) ^ j
theorem w_pos (j : ℕ) : 0 < w j := by unfold w; split_ifs <;> positivity
theorem w_sum (J : ℕ) : ∑ j ∈ range (J+1), w j = 3 - (1/2) ^ J := by
  induction J with
  | zero => simp [w]; norm_num
  | succ J ih => rw [sum_range_succ, ih]; simp only [w, Nat.succ_ne_zero, ite_false]; ring
theorem w_sum_sq (J : ℕ) : ∑ j ∈ range (J+1), w j * (2 ^ j) ^ 2 = 2 ^ (J+1) := by
  induction J with
  | zero => simp [w]
  | succ J ih =>
    rw [sum_range_succ, ih]; simp only [w, Nat.succ_ne_zero, ite_false]
    have : (1/2 : ℝ) ^ (J+1) * 2 ^ (J+1) = 1 := by rw [← mul_pow]; norm_num
    calc (2:ℝ) ^ (J+1) + (1/2) ^ (J+1) * (2 ^ (J+1)) ^ 2
        = 2 ^ (J+1) + ((1/2) ^ (J+1) * 2 ^ (J+1)) * 2 ^ (J+1) := by ring
      _ = 2 ^ (J+1+1) := by rw [this]; ring

theorem trunc (t : ℝ) (J : ℕ) : ∑ j ∈ range (J+1), w j * nn (2 ^ j * t) ^ 2 ≤ nn t := by
  rw [sum_range_succ']
  have h := f_iter t J
  have h2 : 0 ≤ (1/2 : ℝ) ^ J * f (2 ^ J * t) := mul_nonneg (by positivity) (f_nonneg _)
  simp only [w, Nat.succ_ne_zero, ite_false, ite_true, pow_zero, one_mul]
  unfold f at h h2
  linarith

/-- the centred residue Int.bmod has absolute value q * ||z/q|| -/
theorem bmod_abs (z : ℤ) (q : ℕ) (hq : 0 < q) : |((z.bmod q : ℤ) : ℝ)| = q * nn (z / q) := by
  obtain ⟨k, hk⟩ : (q : ℤ) ∣ z.bmod q - z := Int.dvd_bmod_sub_self
  have h1 : -((q:ℤ) / 2) ≤ z.bmod q := Int.le_bmod hq
  have h2 : z.bmod q < ((q:ℤ) + 1) / 2 := Int.bmod_lt hq
  have h3 : 2 * |z.bmod q| ≤ q := by
    rcases abs_cases (z.bmod q) with h | h <;> omega
  have h4 : 2 * |((z.bmod q : ℤ) : ℝ)| ≤ q := by exact_mod_cast h3
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hk' : ((z.bmod q : ℤ) : ℝ) - z = q * k := by exact_mod_cast hk
  have e : |(z:ℝ) / q - ((-k : ℤ) : ℝ)| = |((z.bmod q : ℤ) : ℝ)| / q := by
    have : (z:ℝ) / q - ((-k : ℤ) : ℝ) = ((z.bmod q : ℤ) : ℝ) / q := by
      push_cast; field_simp; linarith
    rw [this, abs_div, abs_of_pos hq']
  rw [nn_eq _ (-k) (by rw [e, div_le_iff₀ hq']; linarith), e]
  field_simp

theorem bmod_sq (z : ℤ) (q : ℕ) (hq : 0 < q) : ((z.bmod q : ℤ) : ℝ) ^ 2 = q ^ 2 * nn (z / q) ^ 2 := by
  rw [← sq_abs, bmod_abs z q hq]; ring

theorem nn_div_le (z : ℤ) (q : ℕ) (hq : 0 < q) : q * nn ((z:ℝ) / q) ≤ |(z:ℝ)| := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have := nn_le ((z:ℝ) / q) 0
  rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hq', le_div_iff₀ hq'] at this
  linarith

theorem entry_u (c : ℤ) (q J : ℕ) (hq : 0 < q) :
    ∑ j ∈ range (J+1), w j * (((2 ^ j * c).bmod q : ℤ) : ℝ) ^ 2 ≤ q * |(c:ℝ)| := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h := trunc ((c:ℝ) / q) J
  have e : ∑ j ∈ range (J+1), w j * (((2 ^ j * c).bmod q : ℤ) : ℝ) ^ 2
      = q ^ 2 * ∑ j ∈ range (J+1), w j * nn (2 ^ j * ((c:ℝ) / q)) ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl (fun j _ => ?_)
    rw [bmod_sq _ q hq]; push_cast; rw [mul_div_assoc]; ring
  rw [e]
  have h2 := nn_div_le c q hq
  calc _ ≤ (q:ℝ) ^ 2 * nn ((c:ℝ) / q) := by gcongr
    _ = q * (q * nn ((c:ℝ) / q)) := by ring
    _ ≤ _ := by gcongr

theorem entry_v (q J : ℕ) (hq : 0 < q) :
    ∑ j ∈ range (J+1), w j * (((2 ^ j * (-1)).bmod q : ℤ) : ℝ) ^ 2 ≤ 2 ^ (J+1) := by
  rw [← w_sum_sq]
  refine sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (w_pos j).le)
  have h := nn_div_le (2 ^ j * (-1)) q hq
  rw [← bmod_abs _ q hq] at h
  rw [← sq_abs]
  have e : |(((2 ^ j * (-1) : ℤ)) : ℝ)| = 2 ^ j := by push_cast; simp
  rw [e] at h
  gcongr

variable {U : Type*}
/-- squared l2 norm of z mod+- q over the finite set s (which contains the support) -/
def nq (s : Finset U) (q : ℕ) (z : U → ℤ) : ℤ := ∑ x ∈ s, ((z x).bmod q) ^ 2

/-- Among the multiples of the integer vector u - v by 1, 2, ..., 2^J, one has squared centered norm
at most their weighted mean, which this bounds. Any modulus q ≥ 1. -/
theorem scaleBound (s : Finset U) (q J : ℕ) (hq : 0 < q) (u v : U → ℤ)
    (hv : ∀ x, v x = 0 ∨ v x = 1) (hd : ∀ x, u x = 0 ∨ v x = 0) :
    ∃ j ≤ J, (nq s q (fun x => 2 ^ j * (u x - v x)) : ℝ) ≤
      (q * ∑ x ∈ s, |(u x : ℝ)| + 2 ^ (J+1) * ∑ x ∈ s, (v x : ℝ)) / (3 - (1/2) ^ J) := by
  set B := (q * ∑ x ∈ s, |(u x : ℝ)| + 2 ^ (J+1) * ∑ x ∈ s, (v x : ℝ)) with hB
  have hW : (0:ℝ) < 3 - (1/2) ^ J := by
    have : (1/2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have key : ∑ j ∈ range (J+1), w j * (nq s q (fun x => 2 ^ j * (u x - v x)) : ℝ) ≤ B := by
    simp only [nq, Int.cast_sum, Int.cast_pow, mul_sum]
    rw [sum_comm, hB, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun x _ => ?_)
    rcases hv x with h | h
    · simpa [h] using entry_u (u x) q J hq
    · have hu : u x = 0 := by rcases hd x with h' | h' <;> omega
      simpa [h, hu] using entry_v q J hq
  by_contra hc
  push Not at hc
  have : ∑ j ∈ range (J+1), w j * (B / (3 - (1/2) ^ J)) <
      ∑ j ∈ range (J+1), w j * (nq s q (fun x => 2 ^ j * (u x - v x)) : ℝ) :=
    sum_lt_sum_of_nonempty nonempty_range_add_one (fun j hj =>
      mul_lt_mul_of_pos_left (hc j (Nat.lt_succ_iff.mp (mem_range.mp hj))) (w_pos j))
  rw [← sum_mul, w_sum, mul_div_cancel₀ _ hW.ne'] at this
  linarith

/-- Lemma 6: some power of two times the integer vector z has squared centered norm at most q |z|_1 / 3. -/
theorem doubling_norm_any (s : Finset U) (q : ℕ) (hq : 0 < q) (z : U → ℤ) :
    ∃ j : ℕ, (nq s q (fun x => 2 ^ j * z x) : ℝ) ≤ q * (∑ x ∈ s, |(z x : ℝ)|) / 3 := by
  obtain ⟨m, ⟨j0, hj0⟩, hm⟩ := Int.exists_least_of_bdd
    (P := fun m => ∃ j : ℕ, nq s q (fun x => 2 ^ j * z x) = m)
    ⟨0, fun m ⟨j, hj⟩ => hj ▸ sum_nonneg (fun x _ => sq_nonneg _)⟩ ⟨_, 0, rfl⟩
  refine ⟨j0, ?_⟩
  rw [hj0]
  have h1 : Filter.Tendsto (fun J : ℕ => (1/2 : ℝ) ^ J) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 := (tendsto_const_nhds (x := (q:ℝ) * ∑ x ∈ s, |(z x : ℝ)|)).div
    ((tendsto_const_nhds (x := (3:ℝ))).sub h1) (by norm_num)
  rw [sub_zero] at h2
  refine ge_of_tendsto' h2 (fun J => ?_)
  obtain ⟨j, -, hj⟩ := scaleBound s q J hq z (fun _ => 0) (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
  have h3 : (m:ℝ) ≤ nq s q (fun x => 2 ^ j * z x) := by exact_mod_cast hm _ ⟨j, rfl⟩
  simp only [sub_zero, Int.cast_zero, sum_const_zero, mul_zero, add_zero] at hj
  exact h3.trans hj

/-- for ODD q, doubling keeps an entry nonzero mod q -/
theorem double_ne_zero (q : ℕ) (hq : Odd q) (c : ℤ) (j : ℕ) (h : ¬ (q:ℤ) ∣ c) :
    (2 ^ j * c).bmod q ≠ 0 := by
  intro h0
  have h1 : (q:ℤ) ∣ (2 ^ j * c).bmod q - 2 ^ j * c := Int.dvd_bmod_sub_self
  rw [h0, zero_sub, dvd_neg] at h1
  have h2 : IsCoprime (q:ℤ) (2 ^ j) := by
    have : Nat.Coprime q (2 ^ j) := (Nat.coprime_two_right.mpr hq).pow_right j
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  exact h (h2.dvd_of_dvd_mul_left h1)

#print axioms f_step
#print axioms identity
#print axioms scaleBound
#print axioms doubling_norm_any
#print axioms double_ne_zero
end BlindSetDigests.DoublingResidue
