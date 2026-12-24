import Common.Regularity.Proof.NumEnv

/-! # The sums of powers of the envelopes

A sum over Fq of a function of the size of the frequency is at most its value at 0 and twice its sum over the positive
sizes. That sum splits into a head, which is computed, and a tail, which a sum of inverse squares bounds. -/

noncomputable section
namespace Common.Regularity.Num
open Classical Finset Real

theorem sum_size_le (N : ℕ) [NeZero N] (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ x : ZMod N, f x.valMinAbs.natAbs ≤ f 0 + 2 * ∑ n ∈ Ioc 0 (N / 2), f n := by
  have maps : ∀ x ∈ (univ : Finset (ZMod N)), x.valMinAbs.natAbs ∈ Icc 0 (N / 2) := fun x _ =>
    mem_Icc.2 ⟨Nat.zero_le _, ZMod.natAbs_valMinAbs_le x⟩
  have inner : ∀ j, ∑ x ∈ (univ : Finset (ZMod N)) with x.valMinAbs.natAbs = j, f x.valMinAbs.natAbs =
      #{x : ZMod N | x.valMinAbs.natAbs = j} * f j := fun j => by
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  have pair : ∀ j : ℕ, ({x : ZMod N | x.valMinAbs.natAbs = j} : Finset (ZMod N)) ⊆ {(j : ZMod N), -(j : ZMod N)} := by
    intro j x hx
    obtain rfl := (mem_filter.1 hx).2
    rw [mem_insert, mem_singleton]
    have e := ZMod.coe_valMinAbs x
    rcases Int.natAbs_eq x.valMinAbs with h | h <;> rw [h] at e
    · exact .inl (e.symm.trans (Int.cast_natCast _))
    · exact .inr (e.symm.trans (by rw [Int.cast_neg, Int.cast_natCast]))
  rw [← sum_fiberwise_of_maps_to maps, sum_congr rfl fun j _ => inner j, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),
    mul_sum]
  refine add_le_add (mul_le_of_le_one_left (hf 0) ?_) (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hf j))
  · have := card_le_card (pair 0)
    rw [Nat.cast_zero, neg_zero, insert_eq_of_mem (mem_singleton_self _), card_singleton] at this
    exact_mod_cast this
  · exact_mod_cast (card_le_card (pair j)).trans (card_le_two)

theorem tail_le {c : ℝ} (hc : 0 ≤ c) {k K : ℕ} (hk : 0 < k) (hK : k ≤ K) (m : ℕ) :
    ∑ n ∈ Ioc k K, (c / n) ^ (m + 2) ≤ (c / k) ^ m * c ^ 2 / k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := sum_Ioc_inv_sq_le_sub (α := ℝ) hk.ne' hK
  calc ∑ n ∈ Ioc k K, (c / n) ^ (m + 2) ≤ ∑ n ∈ Ioc k K, (c / k) ^ m * c ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum fun n hn => ?_
        have : (k : ℝ) ≤ n := by exact_mod_cast (mem_Ioc.1 hn).1.le
        rw [pow_add, mul_assoc, div_pow c n 2, div_eq_mul_inv (c ^ 2)]
        gcongr
    _ ≤ (c / k) ^ m * c ^ 2 * (k : ℝ)⁻¹ := by
        rw [← mul_sum]
        gcongr
        exact h.trans (sub_le_self _ (by positivity))
    _ = _ := (div_eq_mul_inv _ _).symm

theorem power_le {phi : ℕ → ℝ} {c : ℝ} {k : ℕ} (h0 : phi 0 = 1) (hp : ∀ n, 0 ≤ phi n) (hc : 0 ≤ c) (hk : 0 < k)
    (hK : k ≤ 4190208) (tail : ∀ n, k < n → phi n = c / n) (m : ℕ) :
    power (fun x => phi x.valMinAbs.natAbs) (m + 2) ≤
      1 + 2 * (∑ n ∈ Ioc 0 k, phi n ^ (m + 2) + (c / k) ^ m * c ^ 2 / k) := by
  refine (sum_size_le q (fun n => phi n ^ (m + 2)) fun n => pow_nonneg (hp n) _).trans ?_
  rw [show q / 2 = 4190208 from rfl, h0, one_pow, ← sum_Ioc_consecutive _ (Nat.zero_le k) hK,
    sum_congr (s₁ := Ioc k 4190208) rfl fun n hn => by rw [tail n (mem_Ioc.1 hn).1]]
  gcongr
  exact tail_le hc hk hK m

theorem inv_sum_le (K : ℕ) (hK : K ≤ 2 ^ 22) : ∑ n ∈ Ioc 0 K, (n : ℝ)⁻¹ ≤ 17 := by
  have h := harmonic_le_one_add_log K
  rw [harmonic_eq_sum_Icc, show Icc 1 K = Ioc 0 K by ext; simp only [mem_Icc, mem_Ioc]; omega] at h
  push_cast at h
  have l : log K ≤ 22 * log 2 := by
    rcases Nat.eq_zero_or_pos K with rfl | hp
    · simp only [Nat.cast_zero, log_zero]; positivity
    · refine (log_le_log (by exact_mod_cast hp) (show (K : ℝ) ≤ 2 ^ 22 by exact_mod_cast hK)).trans_eq ?_
      rw [log_pow]; norm_num
  linarith [log_two_lt_d9]

theorem power_one_le {phi : ℕ → ℝ} {c : ℝ} (h0 : phi 0 = 1) (hp : ∀ n, 0 ≤ phi n) (hc : 0 ≤ c)
    (h : ∀ n, 0 < n → phi n ≤ c / n) : power (fun x => phi x.valMinAbs.natAbs) 1 ≤ 1 + 2 * (c * 17) := by
  refine (sum_size_le q (fun n => phi n ^ 1) fun n => pow_nonneg (hp n) _).trans ?_
  rw [show q / 2 = 4190208 from rfl, h0, one_pow]
  have := mul_le_mul_of_nonneg_left (inv_sum_le 4190208 (by norm_num)) hc
  rw [mul_sum] at this
  gcongr
  refine le_trans (sum_le_sum fun n hn => ?_) this
  rw [pow_one, ← div_eq_mul_inv]
  exact h n (mem_Ioc.1 hn).1

theorem powerY_le (m : ℕ) : power psiY (m + 2) ≤
    1 + 2 * (∑ n ∈ Ioc 0 14, phiY n ^ (m + 2) + (12 / (14 : ℕ)) ^ m * 12 ^ 2 / (14 : ℕ)) :=
  power_le (by simp [phiY]) (fun n => (phiY_range n).1) (by norm_num) (by norm_num) (by norm_num)
    (fun n hn => by rw [phiY, if_neg (by omega), if_neg (by omega)]) m

theorem powerW_le (m : ℕ) : power psiW (m + 2) ≤
    1 + 2 * (∑ n ∈ Ioc 0 35, phiW n ^ (m + 2) + (33 / (35 : ℕ)) ^ m * 33 ^ 2 / (35 : ℕ)) :=
  power_le (by simp [phiW]) (fun n => (phiW_range n).1) (by norm_num) (by norm_num) (by norm_num)
    (fun n hn => by rw [phiW, if_neg (by omega), if_neg (by omega)]) m

theorem phiY_le {n : ℕ} (hn : 0 < n) : phiY n ≤ 12 / n := by
  unfold phiY
  split_ifs with h2 h14
  · interval_cases n <;> norm_num
  · interval_cases n <;> norm_num
  · exact le_rfl

theorem phiW_le {n : ℕ} (hn : 0 < n) : phiW n ≤ 33 / n := by
  unfold phiW
  split_ifs with h10 h35
  · interval_cases n <;> norm_num
  · interval_cases n <;> norm_num
  · exact le_rfl

end Common.Regularity.Num

namespace Common.Regularity
open Finset _root_.Common.Regularity.Num

theorem powers : Powers := by
  refine ⟨⟨(powerY_le 126).trans ?_, (powerW_le 126).trans ?_⟩, ⟨(powerY_le 30).trans ?_, (powerW_le 30).trans ?_⟩,
    ⟨(powerY_le 0).trans ?_, (powerW_le 0).trans ?_⟩,
    (power_one_le (by simp [phiY]) (fun n => (phiY_range n).1) (by norm_num) fun _ => phiY_le).trans (by norm_num),
    (power_one_le (by simp [phiW]) (fun n => (phiW_range n).1) (by norm_num) fun _ => phiW_le).trans (by norm_num)⟩
  all_goals
    simp only [sum_Ioc_succ_top (Nat.zero_le _), Ioc_self, sum_empty, phiY, phiW]
    norm_num

end Common.Regularity
