import Rime.Proof.Lemmas.Sampler.SEx
import Rime.Proof.Lemmas.Sampler.SKRep

open scoped BigOperators Nat
open Finset

namespace Rime.Lemmas.Sampler.S.K
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem muK_eq (m : List ℕ) (b D : ℕ) : muK m b D = mu m b D := by
  unfold muK mu ml; rw [sumTo_eq]; exact Finset.sum_congr rfl fun _ _ => rfl

theorem nbK_eq (m : List ℕ) (b D : ℕ) : nbK m b D = nb m b D := by
  unfold nbK nb ml; rw [sumTo_eq]; exact Finset.sum_congr rfl fun _ _ => rfl

theorem cnt_eq_zero (m : List ℕ) (b D : ℕ) (z : ℤ) (hz : z < 0 ∨ (mu m b D : ℤ) < z) : cnt m b D z = 0 := by
  have h := ex_ind m b D z
  have h0 : ex m b D (fun u => if u = z then (1 : ℝ) else 0) = ex m b D (fun _ => (0 : ℝ)) :=
    ex_congr m b D _ _ fun u h1 h2 => by rw [if_neg]; rintro rfl; omega
  rw [h0, ex_const] at h
  have : (cnt m b D z : ℝ) = 0 := by
    have h2 : (0 : ℝ) < 2 ^ nb m b D := by positivity
    field_simp at h
    linarith
  exact_mod_cast this

theorem sum_cnt (m : List ℕ) (b D : ℕ) :
    ∑ z ∈ range (mu m b D + 1), cnt m b D (z : ℤ) = 2 ^ nb m b D := by
  have h := ex_eq_sum m b D (fun _ => (1 : ℝ))
  rw [ex_const] at h
  simp only [smul_eq_mul, mul_one] at h
  rw [← Finset.sum_div, eq_div_iff (by positivity), one_mul] at h
  exact_mod_cast h.symm

theorem cnt_le (m : List ℕ) (b D : ℕ) (z : ℤ) : cnt m b D z ≤ 2 ^ nb m b D := by
  by_cases hz : z < 0 ∨ (mu m b D : ℤ) < z
  · rw [cnt_eq_zero m b D z hz]; exact Nat.zero_le _
  · push Not at hz
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hz.1
    rw [← sum_cnt m b D]
    exact Finset.single_le_sum (f := fun z : ℕ => cnt m b D (z : ℤ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))

theorem prod_eq_ex (m : List ℕ) (b : ℕ) (X : ℝ) : ∀ D : ℕ,
    ∏ i ∈ range D, (1 + X ^ (2 ^ i)) ^ m.getD (b + i) 0 =
      2 ^ nb m b D * ex m b D (fun u => X ^ u.toNat)
  | 0 => by simp [nb, ex_zero]
  | D + 1 => by
    rw [Finset.prod_range_succ, prod_eq_ex m b X D, ex_succ]
    set k := m.getD (b + D) 0
    have h : ex m b D (fun u => ∑ i ∈ range (k + 1), wB k i • X ^ (u + 2 ^ D * (i : ℤ)).toNat) =
        ex m b D (fun u => ((1 + X ^ (2 ^ D)) ^ k / 2 ^ k) • X ^ u.toNat) := by
      refine ex_congr m b D _ _ fun u h0 _ => ?_
      have e : ∀ i : ℕ, (u + 2 ^ D * (i : ℤ)).toNat = u.toNat + 2 ^ D * i := by
        intro i
        have h1 : (0 : ℤ) ≤ 2 ^ D * (i : ℤ) := by positivity
        have h2 : ((2 ^ D * i : ℕ) : ℤ) = 2 ^ D * (i : ℤ) := by push_cast; ring
        omega
      simp only [e, pow_add, smul_eq_mul]
      rw [add_comm (1 : ℝ), add_pow, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold wB
      rw [one_pow, mul_one, ← pow_mul]
      ring
    rw [h, ex_smul, smul_eq_mul]
    have e2 : nb m b (D + 1) = nb m b D + k := by unfold nb; rw [Finset.sum_range_succ]
    rw [e2, pow_add]
    field_simp

theorem prod_eq_sum (m : List ℕ) (b D : ℕ) (X : ℝ) :
    ∏ i ∈ range D, (1 + X ^ (2 ^ i)) ^ m.getD (b + i) 0 =
      ∑ z ∈ range (mu m b D + 1), (cnt m b D (z : ℤ) : ℝ) * X ^ z := by
  rw [prod_eq_ex, ex_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [smul_eq_mul, Int.toNat_natCast]
  field_simp

theorem cntP_eq (m : List ℕ) (b : ℕ) : ∀ D, cntP m b D = ∏ i ∈ range D, (1 + (2 ^ 80) ^ (2 ^ i)) ^ ml m (b + i)
  | 0 => rfl
  | D + 1 => by
    have : cntP m b (D + 1) = cntP m b D *
        Nat.pow (Nat.succ (Nat.pow 2 (Nat.mul 80 (Nat.pow 2 D)))) (ml m (Nat.add b D)) := rfl
    rw [this, cntP_eq m b D, Finset.prod_range_succ]
    congr 2
    simp only [Nat.pow_eq, Nat.mul_eq, Nat.succ_eq_add_one]
    rw [← pow_mul]; ring

theorem cntP_sum (m : List ℕ) (b D : ℕ) :
    cntP m b D = ∑ z ∈ range (mu m b D + 1), cnt m b D (z : ℤ) * 2 ^ (80 * z) := by
  have key : ∀ X : ℕ, ∏ i ∈ range D, (1 + X ^ (2 ^ i)) ^ m.getD (b + i) 0 =
      ∑ z ∈ range (mu m b D + 1), cnt m b D (z : ℤ) * X ^ z := by
    intro X; exact_mod_cast prod_eq_sum m b D (X : ℝ)
  rw [cntP_eq]
  unfold ml
  rw [key]
  exact Finset.sum_congr rfl fun z _ => by rw [pow_mul]

theorem nb_le (m : List ℕ) (b D : ℕ) (h14 : ∀ l, m.getD l 0 ≤ 14) : nb m b D ≤ 14 * D := by
  unfold nb
  calc ∑ i ∈ range D, m.getD (b + i) 0 ≤ ∑ i ∈ range D, 14 := Finset.sum_le_sum fun i _ => h14 _
    _ = 14 * D := by simp [mul_comm]

theorem cnt_dig (m : List ℕ) (b D : ℕ) (h14 : ∀ l, m.getD l 0 ≤ 14) (hD : D ≤ 5) (M : ℕ) :
    dig 80 (cntP m b D) M = cnt m b D (M : ℤ) := by
  have hlt : ∀ z : ℕ, cnt m b D (z : ℤ) < 2 ^ 80 := by
    intro z
    calc cnt m b D (z : ℤ) ≤ 2 ^ nb m b D := cnt_le m b D _
      _ < 2 ^ 80 := Nat.pow_lt_pow_right (by norm_num) (by have := nb_le m b D h14; omega)
  rw [cntP_sum]
  by_cases hM : M < mu m b D + 1
  · exact dig_sum 80 (fun z => cnt m b D (z : ℤ)) _ (fun n _ => hlt n) M hM
  · rw [cnt_eq_zero m b D M (Or.inr (by push_cast; omega)), dig_eq]
    have h1 := sum_digits_lt 80 (fun z => cnt m b D (z : ℤ)) (mu m b D + 1) (fun n _ => hlt n)
    have h2 : 2 ^ (80 * (mu m b D + 1)) ≤ 2 ^ (80 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le h1 h2)]
    rfl

theorem cnt_one (m : List ℕ) (l k : ℕ) (hk : k ≤ ml m l) : cnt m l 1 (k : ℤ) = (ml m l).choose k := by
  have e : cnt m l 1 (k : ℤ) = ∑ i ∈ range (m.getD (l + 0) 0 + 1),
      (m.getD (l + 0) 0).choose i * cnt m l 0 ((k : ℤ) - 2 ^ 0 * (i : ℤ)) := rfl
  rw [e, Finset.sum_eq_single k]
  · simp [cnt, ml]
  · intro i _ hi
    have : ((k : ℤ) - 2 ^ 0 * (i : ℤ)) ≠ 0 := by simp; omega
    show _ * cnt m l 0 _ = 0
    simp only [cnt]
    rw [if_neg this, mul_zero]
  · intro h
    exfalso; exact h (Finset.mem_range.2 (by unfold ml at hk; simpa using Nat.lt_succ_of_le hk))

end Rime.Lemmas.Sampler.S.K
