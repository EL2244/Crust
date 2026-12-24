import MoulinTracked.Proof.Lines35.MixPol
import MoulinTracked.Proof.Lines35.MixTab
import Moulin.Proof.Renyi.HClose2

open Finset
open scoped Nat

namespace MoulinTracked.Proof.Lines35.Mix

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

lemma qc {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
lemma qcl {a b : ℚ} (h : a < b) : (a : ℝ) < b := by exact_mod_cast h
lemma dy_nn (p : ℕ × ℕ) : 0 ≤ dy p := by unfold dy; positivity
lemma at1_nn (l : List (ℕ × ℕ)) (i : ℕ) : (0 : ℝ) ≤ at1 l i := by exact_mod_cast dy_nn _

lemma exp_ty4 {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ (ty4 x : ℝ) := by
  have h0' : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have he := H2.Cl.exp_le (x := (x : ℝ)) (by rw [abs_of_nonneg h0']; exact_mod_cast h1)
  rw [abs_of_nonneg h0'] at he
  unfold ty4; push_cast; exact he

lemma exp_pow {X : ℝ} {x : ℚ} {p : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : X ≤ 32 * p * x) :
    Real.exp X ≤ ((ty4 x : ℝ) ^ 32) ^ p := by
  rw [← pow_mul]
  refine (Real.exp_le_exp.2 h).trans ?_
  rw [show (32 : ℝ) * p * x = ((32 * p : ℕ) : ℝ) * x by push_cast; ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_ty4 h0 h1) _

lemma Gn_le (n : ℕ) : Gn (n + 2) ≤ (((2 * ((n + 3) / 2) - 1 : ℕ) : ℝ) * (70711 / 100000)) ^ (n + 2) / (n + 2)! := by
  have h2 : (1 : ℝ) / √2 ≤ 70711 / 100000 := by
    rw [div_le_iff₀ (by positivity)]
    have : (141421 / 100000 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith
  have e : ((evn (n + 2) : ℝ) - 1) = ((2 * ((n + 3) / 2) - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; rfl
  rw [Gn, if_neg (by omega), e, div_eq_mul_one_div _ √2]
  gcongr

lemma Gn_two (n : ℕ) : Gn (n + 2) ≤ 2 ^ (n + 2) := by
  have h3 := Real.pow_div_factorial_le_exp ((n + 2 : ℕ) : ℝ) (Nat.cast_nonneg _) (n + 2)
  rw [← mul_one ((n + 2 : ℕ) : ℝ), Real.exp_nat_mul, mul_one] at h3
  have h4 := Real.exp_one_lt_d9
  have h5 : ((2 * ((n + 3) / 2) - 1 : ℕ) : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega)
  calc _ ≤ (((n + 2 : ℕ) : ℝ) * (70711 / 100000)) ^ (n + 2) / (n + 2)! := (Gn_le n).trans (by gcongr)
    _ = ((n + 2 : ℕ) : ℝ) ^ (n + 2) / (n + 2)! * (70711 / 100000) ^ (n + 2) := by rw [mul_pow]; ring
    _ ≤ Real.exp 1 ^ (n + 2) * (70711 / 100000) ^ (n + 2) := by gcongr
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _

lemma rq_cast (t : ℚ) : (rq t : ℝ) = ∑ n ∈ range 10, (((2 * ((n + 3) / 2) - 1 : ℕ) : ℝ) * (70711 / 100000)) ^ (n + 2) /
    (n + 2)! * (t : ℝ) ^ n + 4 * (2 * (t : ℝ)) ^ 10 / (1 - 2 * t) := by
  simp only [rq, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_sub, Rat.cast_one]

lemma rq_nn {t : ℚ} (h0 : 0 ≤ t) (h1 : 2 * t < 1) : (0 : ℝ) ≤ rq t := by
  have a := qc h0; have b := qcl h1
  push_cast at a b
  have : (0 : ℝ) < 1 - 2 * t := by linarith
  rw [rq_cast]; positivity

lemma gsum {x : ℝ} {t : ℚ} (h0 : 0 ≤ x) (hx : x ≤ t) (h1 : 2 * t < 1) (q : ℕ) :
    ∑ k ∈ range q, Gn k * x ^ k ≤ 1 + x ^ 2 * rq t := by
  have b := qcl h1
  push_cast at b
  have t0 : (0 : ℝ) ≤ t := h0.trans hx
  calc _ ≤ ∑ k ∈ range (10 + q + 1 + 1), Gn k * x ^ k := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
        fun k _ _ => mul_nonneg (Gn_nonneg k) (by positivity)
    _ = 1 + x ^ 2 * ∑ k ∈ range (10 + q), Gn (k + 2) * x ^ k := by
        rw [sum_range_succ', sum_range_succ', mul_sum, sum_congr rfl fun k _ => (by ring :
          Gn (k + 1 + 1) * x ^ (k + 1 + 1) = x ^ 2 * (Gn (k + 2) * x ^ k))]
        simp [Gn, add_comm]
    _ ≤ _ := by
        refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)) 1
        rw [sum_range_add, rq_cast]
        refine add_le_add (sum_le_sum fun k _ => mul_le_mul (Gn_le k) (pow_le_pow_left₀ h0 hx k) (by positivity)
          (by positivity)) ?_
        calc _ ≤ ∑ k ∈ range q, 4 * (2 * (t : ℝ)) ^ 10 * (2 * t) ^ k := sum_le_sum fun k _ =>
              (mul_le_mul (Gn_two _) (pow_le_pow_left₀ h0 hx _) (by positivity) (by positivity)).trans_eq (by ring)
          _ ≤ 4 * (2 * (t : ℝ)) ^ 10 * (1 - 2 * (t : ℝ))⁻¹ := by
              rw [← mul_sum]
              exact mul_le_mul_of_nonneg_left ((hasSum_geometric_of_lt_one (by positivity) b).summable.sum_le_tsum _
                (fun n _ => by positivity) |>.trans_eq (tsum_geometric_of_lt_one (by positivity) b)) (by positivity)
          _ = _ := (div_eq_mul_inv _ _).symm

lemma mult_le {p J : ℕ} {m : ℚ} (h : ((p * J)! : ℚ) ≤ (J ! * m) ^ p) :
    (Nat.multinomial univ (fun _ : Fin p => J) : ℝ) ≤ (m : ℝ) ^ p := by
  have e : ((J ! : ℝ)) ^ p * Nat.multinomial univ (fun _ : Fin p => J) = (p * J)! := by
    have := Nat.multinomial_spec univ fun _ : Fin p => J
    rw [prod_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have h' := qc h
  push_cast at h'
  rw [← e, mul_pow] at h'
  exact le_of_mul_le_mul_left h' (by positivity)

theorem lam1_ok {p J : ℕ} {r : List (ℕ × ℕ)} (h : Lam1Q p J r) : LamOK 675840 J p (at1 r 3) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have t0 : (0 : ℝ) < at1 r 1 := by exact_mod_cast h1
  have x3 := qc h3; have x5 := qc h5
  push_cast at x3 x5
  refine ⟨at1_nn r 3, at1 r 1, t0, le_trans ?_ (pow_le_pow_left₀ (by have := at1_nn r 0; positivity) x5 p)⟩
  have hS : (∑ n ∈ range (p * J + 1), Gn n * (at1 r 1 : ℝ) ^ n) ^ 675840 ≤ ((ty4 (at1 r 2) : ℝ) ^ 32) ^ p := by
    refine le_trans ?_ (exp_pow (dy_nn _) h4 x3)
    rw [show (675840 : ℝ) = (675840 : ℕ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun k _ => mul_nonneg (Gn_nonneg k) (by positivity))
      ((gsum t0.le le_rfl h2 _).trans (by rw [add_comm]; exact Real.add_one_le_exp _)) _
  rw [mul_pow, div_pow (_ * _), mul_pow, ← pow_mul (at1 r 1 : ℝ), mul_comm J p, mul_div_assoc, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (mult_le h0) (div_le_div_of_nonneg_right hS (by positivity))
    (div_nonneg (Even.pow_nonneg (by decide) _) (by positivity)) (pow_nonneg (at1_nn r 0) p)) (by positivity)

theorem lam2_ok {p J : ℕ} {z : ℚ} (hz : 1 ≤ z) {r : List (ℕ × ℕ)} (h : Lam2Q z p J r) :
    PolOK 675840 J p (1650 / 675840) z (at1 r 1) := by
  have z1 : (1 : ℝ) ≤ z := by exact_mod_cast hz
  refine ⟨at1_nn r 1, by linarith, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.2 (n / 4) (by omega)
  set u := at1 r (2 * (n / 4) + 2)
  set x := at1 r (2 * (n / 4) + 3)
  set n1 := 4 * (n / 4) + 3 with hn1
  have u0 : (0 : ℝ) < u := by exact_mod_cast h1
  have nn : (n : ℝ) ≤ n1 := by exact_mod_cast (by omega : n ≤ n1)
  have R0 := rq_nn (t := u * n1 / 675840) (by positivity) h2
  have x3 := qc h3; have x5 := qc h5
  rw [Rat.cast_mul, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_mul] at x3
  push_cast [-Nat.cast_add, -Nat.cast_mul] at x3 x5
  refine ⟨u, (rq (u * n1 / 675840) : ℚ), u0, R0, fun y y0 hy => gsum y0 (hy.trans ?_) h2 _, ?_⟩
  · push_cast; gcongr
  · have he : Real.exp ((u : ℝ) ^ 2 * (3 + 1650 / 675840 * (n : ℝ) ^ 2) / (675840 : ℕ) * (rq (u * n1 / 675840) : ℚ)) ≤
        ((ty4 x : ℝ) ^ 32) ^ p := by
      refine exp_pow (dy_nn _) h4 (le_trans (mul_le_mul_of_nonneg_right ?_ R0) x3)
      push_cast; gcongr
    have hJ : (J : ℝ) / Real.exp 1 ≤ J * (36788 / 100000) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg J)
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have m0 := at1_nn r 0
    calc _ ≤ (at1 r 0 : ℝ) ^ p * ((ty4 x : ℝ) ^ 32) ^ p * ((J * (36788 / 100000)) ^ J / (u : ℝ) ^ J) ^ p := by
          have := mult_le h.1
          gcongr
      _ = ((at1 r 0 : ℝ) * (ty4 x : ℝ) ^ 32 * ((J * (36788 / 100000)) ^ J / (u : ℝ) ^ J)) ^ p := by
          rw [mul_pow (_ * _), mul_pow (at1 r 0 : ℝ)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (x5.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ z1 (by omega)) (at1_nn r 1))) p

lemma sum_ss (k : ℕ) (f : ℝ → ℝ) : ∑ e : Fin k → Bool, f (ss e) = ∑ j ∈ range (k + 1), k.choose j * f (k - 2 * j) := by
  have h := sum_powerset_apply_card (fun j : ℕ => f (k - 2 * j)) (x := (univ : Finset (Fin k)))
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [← h]
  refine sum_bij' (fun e _ => univ.filter fun j => e j = false) (fun T _ j => decide (j ∉ T)) (fun _ _ => by simp)
    (fun _ _ => mem_univ _) (fun e _ => funext fun j => by cases h : e j <;> simp [h]) (fun T _ => by ext j; simp)
    fun e _ => ?_
  congr 1
  have : ∀ j, sgn e j = 1 - 2 * if e j = false then 1 else 0 := fun j => by unfold sgn; cases e j <;> norm_num
  simp only [ss, this, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem psi_ok {z : ℚ} (hz : 0 ≤ z) {t E ψ : ℕ → ℚ} {k : ℕ} (h : PsiQ z (t k) (E k) (ψ k) k) :
    PsiOK z (fun k => t k) (fun k => ψ k) k := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have z0 : (0 : ℝ) ≤ z := by exact_mod_cast hz
  refine ⟨show (0 : ℝ) < t k by exact_mod_cast h1, ?_⟩
  beta_reduce
  have hE := (exp_ty4 (sq_nonneg _) h2).trans (qc h3)
  have h4' := qc h4
  push_cast [apply_ite (Rat.cast : ℚ → ℝ)] at hE h4'
  rw [sum_ss k fun s => Real.exp ((t k * s) ^ 2) * if s = 0 then (1 : ℝ) else (z : ℝ)]
  refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h4'
  have e1 : ((k : ℝ) - 2 * j) ^ 2 = ((k - 2 * j + (2 * j - k)) ^ 2 : ℕ) := by
    rcases le_total (2 * j) k with h | h
    · rw [Nat.sub_eq_zero_of_le h, add_zero]; push_cast [h]; ring
    · rw [Nat.sub_eq_zero_of_le h, zero_add]; push_cast [h]; ring
  have e2 : ((k : ℝ) - 2 * j = 0) ↔ k = 2 * j := by rw [sub_eq_zero]; exact_mod_cast Iff.rfl
  simp only [e2]
  refine mul_le_mul_of_nonneg_right ?_ (by split_ifs; exacts [zero_le_one, z0])
  rw [mul_pow, e1, mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hE _

end MoulinTracked.Proof.Lines35.Mix
