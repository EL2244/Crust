import Rime.Proof.Lemmas.Sampler.SHermBasic
import Rime.Proof.Lemmas.Sampler.SOrthB
import Rime.Proof.Lemmas.Sampler.SOrthF2
import Rime.Proof.Lemmas.Sampler.SStmt

open scoped BigOperators Nat
open Finset

namespace Rime.Lemmas.Sampler.S.Orth
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem numeric {w : ℝ} (hw : 100 ≤ w) :
    97 * 97 * (96 ! : ℝ) * (4 * (4 ^ 96 * (96 ! : ℝ)) * Real.exp (-(Real.pi ^ 2 * w))) ≤ 1 / 2 ^ 100 := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : (9.8696 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have h1 : (986 : ℝ) ≤ Real.pi ^ 2 * w := by nlinarith
  have h2 : Real.exp (-(Real.pi ^ 2 * w)) ≤ Real.exp (-986) := Real.exp_le_exp.2 (by linarith)
  have h3 : ((27 : ℝ) / 10) ^ 986 ≤ Real.exp 986 := by
    have he : (27 : ℝ) / 10 < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    calc ((27 : ℝ) / 10) ^ 986 ≤ Real.exp 1 ^ 986 := pow_le_pow_left₀ (by norm_num) he.le 986
      _ = Real.exp 986 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp (-986) ≤ ((10 : ℝ) / 27) ^ 986 := by
    rw [Real.exp_neg, show ((10 : ℝ) / 27) ^ 986 = (((27 : ℝ) / 10) ^ 986)⁻¹ by
      rw [← inv_pow, inv_div]]
    exact inv_anti₀ (by positivity) h3
  have hN : (97 * 97 * 96 ! * (4 * (4 ^ 96 * 96 !)) * 2 ^ 100 * 10 ^ 986 : ℕ) ≤ 27 ^ 986 := by
    decide +kernel
  have hR : (97 * 97 * (96 ! : ℝ) * (4 * (4 ^ 96 * (96 ! : ℝ)))) * 2 ^ 100 * 10 ^ 986 ≤ 27 ^ 986 := by
    exact_mod_cast hN
  have hpos : (0 : ℝ) ≤ 97 * 97 * (96 ! : ℝ) * (4 * (4 ^ 96 * (96 ! : ℝ))) := by positivity
  calc 97 * 97 * (96 ! : ℝ) * (4 * (4 ^ 96 * (96 ! : ℝ)) * Real.exp (-(Real.pi ^ 2 * w)))
      = (97 * 97 * (96 ! : ℝ) * (4 * (4 ^ 96 * (96 ! : ℝ)))) * Real.exp (-(Real.pi ^ 2 * w)) := by ring
    _ ≤ (97 * 97 * (96 ! : ℝ) * (4 * (4 ^ 96 * (96 ! : ℝ)))) * ((10 : ℝ) / 27) ^ 986 :=
        mul_le_mul_of_nonneg_left (h2.trans h4) hpos
    _ ≤ 1 / 2 ^ 100 := by
        rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

theorem amgm {a b e η Dn Dm : ℝ} (hη : 0 ≤ η) (hDn : 0 ≤ Dn) (hDm : 0 ≤ Dm)
    (he : e ^ 2 ≤ η ^ 2 * (Dn * Dm)) : |a * b * e| ≤ η / 2 * (a ^ 2 * Dn + b ^ 2 * Dm) := by
  have hr : 0 ≤ η / 2 * (a ^ 2 * Dn + b ^ 2 * Dm) := by positivity
  have key : (a * b * e) ^ 2 ≤ (η / 2 * (a ^ 2 * Dn + b ^ 2 * Dm)) ^ 2 := by
    have h1 : (a * b * e) ^ 2 = a ^ 2 * b ^ 2 * e ^ 2 := by ring
    have h2 : a ^ 2 * b ^ 2 * e ^ 2 ≤ a ^ 2 * b ^ 2 * (η ^ 2 * (Dn * Dm)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    have h3 : a ^ 2 * b ^ 2 * (η ^ 2 * (Dn * Dm)) ≤ (η / 2 * (a ^ 2 * Dn + b ^ 2 * Dm)) ^ 2 := by
      have : 0 ≤ (a ^ 2 * Dn - b ^ 2 * Dm) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg η]
    linarith
  have := sq_le_sq.mp key
  rwa [abs_of_nonneg hr] at this

theorem cnm_le (n m i : ℕ) : i ! * n.choose i * m.choose i ≤ n ! * m ! := by
  rcases Nat.lt_or_ge n i with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  rcases Nat.lt_or_ge m i with h' | h'
  · simp [Nat.choose_eq_zero_of_lt h']
  have e1 : i ! * n.choose i ≤ n ! := by
    have := Nat.choose_mul_factorial_mul_factorial h
    have h2 : 1 ≤ (n - i) ! := Nat.factorial_pos _
    calc i ! * n.choose i ≤ i ! * n.choose i * (n - i) ! := Nat.le_mul_of_pos_right _ h2
      _ = n ! := by rw [← this]; ring
  have e2 : m.choose i ≤ m ! := by
    have := Nat.choose_mul_factorial_mul_factorial h'
    have h2 : 1 ≤ i ! * (m - i) ! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    calc m.choose i ≤ m.choose i * (i ! * (m - i) !) := Nat.le_mul_of_pos_right _ h2
      _ = m ! := by rw [← this]; ring
  exact Nat.mul_le_mul e1 e2

theorem diag_sum (w : ℝ) (n m : ℕ) :
    ∑ i ∈ range (min n m + 1), ((i ! * n.choose i * m.choose i : ℕ) : ℝ) / w ^ i *
        (if n + m - 2 * i = 0 then 1 else 0) = if n = m then (n ! : ℝ) / w ^ n else 0 := by
  by_cases hnm : n = m
  · subst hnm
    rw [if_pos rfl, Finset.sum_eq_single n]
    · rw [if_pos (by omega)]; simp
    · intro i hi hne
      rw [if_neg (by have := Finset.mem_range.1 hi; omega)]; ring
    · intro h; exfalso; exact h (Finset.mem_range.2 (by omega))
  · rw [if_neg hnm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [if_neg (by omega)]; ring

theorem orth1 (hP : PoissonK) {w : ℝ} (hw : 100 ≤ w) (θ : ℝ) (q : ℕ → ℝ) :
    Summable (fun g : ℤ => gN w (θ + g) * (∑ n ∈ range (NN + 1), q n * psi w (θ + g) n) ^ 2) ∧
    ∑' g : ℤ, gN w (θ + g) * (∑ n ∈ range (NN + 1), q n * psi w (θ + g) n) ^ 2 ≤
      (1 + 1 / 2 ^ 100) * ∑ n ∈ range (NN + 1), q n ^ 2 * ((n ! : ℝ) / w ^ n) := by
  have hw0 : 0 < w := by linarith
  set S := range (NN + 1) with hS
  set c : ℕ → ℕ → ℕ → ℝ := fun n m i => ((i ! * n.choose i * m.choose i : ℕ) : ℝ) / w ^ i with hc
  have hpt : ∀ x : ℝ, gN w x * (∑ n ∈ S, q n * psi w x n) ^ 2 =
      ∑ n ∈ S, ∑ m ∈ S, ∑ i ∈ range (min n m + 1), q n * q m * c n m i * (gN w x * psi w x (n + m - 2 * i)) := by
    intro x
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := psi_mul hw0 x n m
    rw [show q n * psi w x n * (q m * psi w x m) = q n * q m * (psi w x n * psi w x m) by ring, this,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc]; ring
  have hsumk : ∀ k, Summable (fun g : ℤ => gN w (θ + g) * psi w (θ + g) k) := fun k => (hP w θ k hw0).1
  have hsum : Summable (fun g : ℤ => gN w (θ + g) * (∑ n ∈ S, q n * psi w (θ + g) n) ^ 2) := by
    simp_rw [hpt]
    refine summable_sum fun n _ => summable_sum fun m _ => summable_sum fun i _ => ?_
    exact (hsumk _).mul_left _
  refine ⟨hsum, ?_⟩
  set G : ℕ → ℕ → ℝ := fun n m => ∑ i ∈ range (min n m + 1), c n m i * Bk w θ (n + m - 2 * i) with hG
  have htsum : ∑' g : ℤ, gN w (θ + g) * (∑ n ∈ S, q n * psi w (θ + g) n) ^ 2 =
      ∑ n ∈ S, ∑ m ∈ S, q n * q m * G n m := by
    simp_rw [hpt]
    rw [Summable.tsum_finsetSum (fun n _ => summable_sum fun m _ => summable_sum fun i _ => (hsumk _).mul_left _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Summable.tsum_finsetSum (fun m _ => summable_sum fun i _ => (hsumk _).mul_left _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Summable.tsum_finsetSum (fun i _ => (hsumk _).mul_left _), hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tsum_mul_left]; unfold Bk; ring
  rw [htsum]
  set ε := 4 * (4 ^ 96 * (96 ! : ℝ)) * Real.exp (-(Real.pi ^ 2 * w)) with hε
  set η := 97 * (96 ! : ℝ) * ε with hη
  set D : ℕ → ℝ := fun n => (n ! : ℝ) / w ^ n with hD
  set E : ℕ → ℕ → ℝ := fun n m => ∑ i ∈ range (min n m + 1),
      c n m i * (Bk w θ (n + m - 2 * i) - (if n + m - 2 * i = 0 then 1 else 0)) with hE
  have hGE : ∀ n m, G n m = (if n = m then D n else 0) + E n m := by
    intro n m
    have := diag_sum w n m
    simp only [hG, hE, hD, hc] at this ⊢
    rw [← this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hs0 : 0 < √w := Real.sqrt_pos.2 hw0
  have hsq : √w ^ 2 = w := Real.sq_sqrt hw0.le
  have hEb : ∀ n ∈ S, ∀ m ∈ S, E n m ^ 2 ≤ η ^ 2 * (D n * D m) := by
    intro n hn m hm
    have hn' : n ≤ 96 := by have := Finset.mem_range.1 hn; unfold NN at this; omega
    have hm' : m ≤ 96 := by have := Finset.mem_range.1 hm; unfold NN at this; omega
    have hterm : ∀ i ∈ range (min n m + 1), |c n m i * (Bk w θ (n + m - 2 * i) -
        (if n + m - 2 * i = 0 then 1 else 0))| ≤ ε * ((n ! * m ! : ℕ) : ℝ) / √w ^ (n + m) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have h2i : 2 * i ≤ n + m := by omega
      have hB := Bk_bound hP (by linarith : (1 : ℝ) ≤ w) θ (k := n + m - 2 * i) (by omega)
      have hpow : w ^ i * √w ^ (n + m - 2 * i) = √w ^ (n + m) := by
        have : w ^ i = √w ^ (2 * i) := by rw [pow_mul, hsq]
        rw [this, ← pow_add]; congr 1; omega
      have hc0 : 0 ≤ c n m i := by simp only [hc]; positivity
      have hcle : ((i ! * n.choose i * m.choose i : ℕ) : ℝ) ≤ ((n ! * m ! : ℕ) : ℝ) := by
        exact_mod_cast cnm_le n m i
      rw [abs_mul, abs_of_nonneg hc0]
      have hsk : 0 < √w ^ (n + m - 2 * i) := pow_pos hs0 _
      have hB' : |Bk w θ (n + m - 2 * i) - (if n + m - 2 * i = 0 then 1 else 0)| ≤ ε / √w ^ (n + m - 2 * i) := by
        rw [le_div_iff₀ hsk]; exact hB
      calc c n m i * |Bk w θ (n + m - 2 * i) - (if n + m - 2 * i = 0 then 1 else 0)|
          ≤ c n m i * (ε / √w ^ (n + m - 2 * i)) := mul_le_mul_of_nonneg_left hB' hc0
        _ = ((i ! * n.choose i * m.choose i : ℕ) : ℝ) * ε / (w ^ i * √w ^ (n + m - 2 * i)) := by
            simp only [hc]; field_simp
        _ = ((i ! * n.choose i * m.choose i : ℕ) : ℝ) * ε / √w ^ (n + m) := by rw [hpow]
        _ ≤ ((n ! * m ! : ℕ) : ℝ) * ε / √w ^ (n + m) := by
            gcongr
        _ = ε * ((n ! * m ! : ℕ) : ℝ) / √w ^ (n + m) := by ring
    have habs : |E n m| ≤ 97 * (ε * ((n ! * m ! : ℕ) : ℝ) / √w ^ (n + m)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      gcongr
      have : min n m + 1 ≤ 97 := by omega
      exact_mod_cast this
    have hf : ((n ! * m ! : ℕ) : ℝ) ≤ (96 ! : ℝ) ^ 2 := by
      have h1 : n ! ≤ 96 ! := Nat.factorial_le hn'
      have h2 : m ! ≤ 96 ! := Nat.factorial_le hm'
      have : n ! * m ! ≤ 96 ! * 96 ! := Nat.mul_le_mul h1 h2
      push_cast; rw [sq]; exact_mod_cast this
    have hε0 : 0 ≤ ε := by positivity
    have hnm0 : (0 : ℝ) ≤ ((n ! * m ! : ℕ) : ℝ) := by positivity
    calc E n m ^ 2 = |E n m| ^ 2 := (sq_abs _).symm
      _ ≤ (97 * (ε * ((n ! * m ! : ℕ) : ℝ) / √w ^ (n + m))) ^ 2 := by
          gcongr
      _ = (97 * ε) ^ 2 * ((n ! * m ! : ℕ) : ℝ) * ((n ! * m ! : ℕ) : ℝ) / (√w ^ (n + m)) ^ 2 := by ring
      _ = (97 * ε) ^ 2 * ((n ! * m ! : ℕ) : ℝ) * ((n ! * m ! : ℕ) : ℝ) / w ^ (n + m) := by
          rw [← pow_mul, mul_comm (n + m) 2, pow_mul, hsq]
      _ ≤ (97 * ε) ^ 2 * (96 ! : ℝ) ^ 2 * ((n ! * m ! : ℕ) : ℝ) / w ^ (n + m) := by
          gcongr
      _ = η ^ 2 * (D n * D m) := by
          simp only [hη, hD]; push_cast; rw [pow_add]; field_simp
  have hη0 : 0 ≤ η := by positivity
  have hD0 : ∀ n, 0 ≤ D n := fun n => by simp only [hD]; positivity
  have hdiag : ∑ n ∈ S, ∑ m ∈ S, q n * q m * (if n = m then D n else 0) = ∑ n ∈ S, q n ^ 2 * D n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_eq_single n]
    · rw [if_pos rfl]; ring
    · intro m _ hmn; rw [if_neg (Ne.symm hmn)]; ring
    · intro h; exact absurd hn h
  have hoff : ∑ n ∈ S, ∑ m ∈ S, q n * q m * E n m ≤ η * 97 * ∑ n ∈ S, q n ^ 2 * D n := by
    have h1 : ∀ n ∈ S, ∀ m ∈ S, q n * q m * E n m ≤ η / 2 * (q n ^ 2 * D n + q m ^ 2 * D m) :=
      fun n hn m hm => (le_abs_self _).trans (amgm hη0 (hD0 n) (hD0 m) (hEb n hn m hm))
    refine (Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => h1 n hn m hm).trans (le_of_eq ?_)
    have hcard : (S.card : ℝ) = 97 := by rw [hS, Finset.card_range]; unfold NN; norm_num
    have e1 : ∀ n ∈ S, ∑ m ∈ S, η / 2 * (q n ^ 2 * D n + q m ^ 2 * D m) =
        (S.card : ℝ) * (η / 2 * (q n ^ 2 * D n)) + η / 2 * ∑ m ∈ S, q m ^ 2 * D m := by
      intro n _
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, hcard]
    ring
  have hnum : η * 97 ≤ 1 / 2 ^ 100 := by
    have := numeric hw
    simp only [hη, hε]
    linarith
  have hQ0 : 0 ≤ ∑ n ∈ S, q n ^ 2 * D n := Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (hD0 n)
  calc ∑ n ∈ S, ∑ m ∈ S, q n * q m * G n m
      = ∑ n ∈ S, ∑ m ∈ S, q n * q m * (if n = m then D n else 0) + ∑ n ∈ S, ∑ m ∈ S, q n * q m * E n m := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hGE]; ring
    _ ≤ ∑ n ∈ S, q n ^ 2 * D n + η * 97 * ∑ n ∈ S, q n ^ 2 * D n := by rw [hdiag]; linarith
    _ ≤ (1 + 1 / 2 ^ 100) * ∑ n ∈ S, q n ^ 2 * D n := by nlinarith

theorem orth_of (hP : PoissonK) : Sampler.S.Orth := by
  intro W T θ q hT hW
  set w := W / T ^ 2 with hw
  have hT2 : 0 < T ^ 2 := by positivity
  have hw100 : 100 ≤ w := by rw [hw, le_div_iff₀ hT2]; linarith
  have hw0 : 0 < w := by linarith
  have hWw : W = T ^ 2 * w := by rw [hw]; field_simp
  set q' : ℕ → ℝ := fun n => q n / T ^ n with hq'
  have hpt : ∀ g : ℤ, T * (gN W (θ + T * g) * (∑ n ∈ range (NN + 1), q n * psi W (θ + T * g) n) ^ 2) =
      gN w (θ / T + g) * (∑ n ∈ range (NN + 1), q' n * psi w (θ / T + g) n) ^ 2 := by
    intro g
    have hx : θ + T * g = T * (θ / T + g) := by field_simp
    rw [hx, hWw, gN_scale hT]
    have : ∀ n, psi (T ^ 2 * w) (T * (θ / T + g)) n = psi w (θ / T + g) n / T ^ n :=
      psi_scale hT.ne' hw0.ne' _
    simp only [this, hq']
    have hs : ∑ n ∈ range (NN + 1), q n * (psi w (θ / T + ↑g) n / T ^ n) =
        ∑ n ∈ range (NN + 1), q n / T ^ n * psi w (θ / T + ↑g) n := by
      refine Finset.sum_congr rfl fun n _ => ?_; ring
    rw [hs]; field_simp
  obtain ⟨hs1, hb1⟩ := orth1 hP hw100 (θ / T) q'
  have hsum : Summable (fun g : ℤ => gN W (θ + T * g) * (∑ n ∈ range (NN + 1), q n * psi W (θ + T * g) n) ^ 2) := by
    have : Summable (fun g : ℤ => T * (gN W (θ + T * g) * (∑ n ∈ range (NN + 1), q n * psi W (θ + T * g) n) ^ 2)) := by
      simp_rw [hpt]; exact hs1
    have := this.mul_left T⁻¹
    simp_rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] at this
    exact this
  refine ⟨hsum, ?_⟩
  rw [← tsum_mul_left]
  simp_rw [hpt]
  refine hb1.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [hq', hWw]
  rw [mul_pow]
  field_simp
  ring

theorem orth : Sampler.S.Orth := orth_of F.poissonK

end Rime.Lemmas.Sampler.S.Orth
