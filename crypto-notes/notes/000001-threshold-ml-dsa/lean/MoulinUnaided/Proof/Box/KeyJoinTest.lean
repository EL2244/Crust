import MoulinUnaided.Proof.Box.KeyPlan
open Common Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open Shared.Gauss (times conj)
namespace KeyReal

theorem times_zero (a : Fin 256 → ℤ) : times a (conj a) 0 = ∑ i, a i ^ 2 := by
  rw [times, ← Equiv.sum_comp (Equiv.neg (Fin 256)) fun i => a i ^ 2]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e = 0
  · subst h; simp [conj, sq]
  · rw [if_neg fun x => h (Fin.le_zero_iff.1 x), conj, if_neg h, zero_sub, neg_mul_neg, sq]; rfl
theorem times_le (a : Fin 256 → ℤ) (k : Fin 256) : |times a (conj a) k| ≤ times a (conj a) 0 := by
  have one (e : Fin 256) : 2 * |(if e ≤ k then a (k - e) else -a (k - e)) * conj a e| ≤ a (k - e) ^ 2 + a (-e) ^ 2 := by
    have x : |if e ≤ k then a (k - e) else -a (k - e)| = |a (k - e)| := by split_ifs <;> simp
    have y : |conj a e| = |a (-e)| := by unfold conj; split_ifs with h <;> simp [h]
    rw [abs_mul, x, y, ← sq_abs (a (k - e)), ← sq_abs (a (-e))]
    nlinarith [sq_nonneg (|a (k - e)| - |a (-e)|)]
  have s := sum_le_sum fun e (_ : e ∈ univ) => one e
  rw [sum_add_distrib, ← mul_sum, show ∑ e, a (k - e) ^ 2 = _ from (Equiv.subLeft k).sum_comp fun i => a i ^ 2,
    show ∑ e, a (-e) ^ 2 = _ from Equiv.sum_comp (Equiv.neg _) fun i => a i ^ 2] at s
  have t : |times a (conj a) k| ≤ _ := abs_sum_le_sum_abs _ _
  rw [times_zero]; omega
def selfSum {n : ℕ} (v : Vec n ℤ) (k : Fin 256) : ℤ := ∑ j, times (part v j) (conj (part v j)) k
theorem selfSum_le {n : ℕ} (v : Vec n ℤ) (k : Fin 256) : |selfSum v k| ≤ selfSum v 0 :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => times_le _ k)
theorem selfSum_zero {n c : ℕ} {v : Vec n ℤ} (h : size v ≤ c) : selfSum v 0 ≤ n * (256 * c ^ 2) := by
  have one (i) : v i ^ 2 ≤ (c : ℤ) ^ 2 := by
    rw [← Int.natAbs_sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 ((le_sup (f := fun i => (v i).natAbs) (mem_univ i)).trans h)) 2
  simp only [selfSum, times_zero]
  refine (sum_le_card_nsmul _ _ (256 * (c : ℤ) ^ 2) fun j _ => (sum_le_card_nsmul _ _ _ fun i _ => one _).trans ?_).trans ?_ <;> simp
theorem gram'_eq (c : Moulin.Proof.Class) : ∃ m : ℤ, 0 ≤ m ∧ m ≤ 36 ∧ ∀ s k, gram' c.row s k = selfSum s.1 k + m * selfSum s.2 k := by
  have e (a m : ℤ) (ha : a ≠ 0) (x y : ℤ) : (a * x + a * m * y) / a = x + m * y := by
    rw [mul_assoc, ← mul_add, Int.mul_ediv_cancel_left _ ha]
  cases c
  · exact ⟨16, by norm_num, by norm_num, fun s k => e 25 16 (by norm_num) _ _⟩
  · exact ⟨16, by norm_num, by norm_num, fun s k => e 36 16 (by norm_num) _ _⟩
theorem val_cast {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 16476570255361) : ((x : Moulin.Fp).val : ℤ) = x := by
  rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1
end KeyReal
open MoulinUnaided.Box.KeyReal

theorem tested' : Tested' := fun c s rng hb => by
  obtain ⟨m, m0, m1, e⟩ := gram'_eq c
  have caps : (c.row.cap0 : ℤ) ≤ 250040 := by cases c <;> decide
  have le (k) : |gram' c.row s k| ≤ gram' c.row s 0 := by
    rw [e, e]
    refine (abs_add_le _ _).trans (add_le_add (selfSum_le _ k) ?_)
    rw [abs_mul, abs_of_nonneg m0]
    exact mul_le_mul_of_nonneg_left (selfSum_le _ k) m0
  have g0 := (abs_nonneg _).trans (le 0)
  have x := selfSum_zero rng.1
  have y := selfSum_zero rng.2
  have y0 := (abs_nonneg _).trans (selfSum_le s.2 0)
  have g1 : gram' c.row s 0 < 16476570255361 := by rw [e]; push_cast at x y; nlinarith
  simp only [Moulin.Proof.bits, Prod.mk.injEq, decide_eq_true_eq] at hb
  have a : gram' c.row s 0 ≤ c.row.cap0 := by rw [← val_cast g0 g1]; exact_mod_cast hb.1
  have s0 : 0 ≤ sides (gram' c.row s · ^ 2) := sum_nonneg fun _ _ => sq_nonneg _
  have s1 : sides (gram' c.row s · ^ 2) ≤ 256 * 250040 ^ 2 := by
    refine (sum_le_card_nsmul _ _ (250040 ^ 2) fun k _ => ?_).trans ?_
    · exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ((le k).trans (a.trans caps)) 2)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _).trans_eq (card_fin 256)) (by norm_num)
  exact ⟨a, by rw [← val_cast s0 (s1.trans_lt (by norm_num))]; exact_mod_cast hb.2⟩
end MoulinUnaided.Box
