import Graupel.Keygen.Whole.Proof.Laws.Plan
import Graupel.Keygen.Whole.Proof.Laws.TailMatrixNet
/-! # Key generation: the projection matrix stretches no vector much -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Real Common Common.Subgaussian
open Checks (Bits)
open scoped ENNReal
namespace MatrixTail

/-- A ternary entry has the proxy 1/2. -/
theorem proxy_ternary : Proxy1 (unif (Fin 4)) (fun b => (Projection.ternary b : ℝ)) (1 / 2) := by
  intro l
  have e : ∑ b : Fin 4, exp (l * (Projection.ternary b : ℝ)) = 4 * cosh (l / 2) ^ 2 := by
    have h1 : exp l = exp (l / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    have h2 : exp (-l) = exp (-(l / 2)) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    have h3 : exp (l / 2) * exp (-(l / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    simp only [Fin.sum_univ_four, Projection.ternary, cosh_eq]
    simp
    rw [h1, h2]; nlinarith
  have b : cosh (l / 2) ^ 2 ≤ exp (1 / 2 * l ^ 2 / 2) :=
    (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq (l / 2)) 2).trans_eq (by
      rw [← exp_nat_mul]; congr 1; push_cast; ring)
  rw [mean_unif, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le, e, Fintype.card_fin,
    ENNReal.div_le_iff (by norm_num) (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)

/-- The entries of a uniform matrix are independent. -/
theorem proxy_matrix {m n : ℕ} {β : Type} [Fintype β] [Nonempty β] {f : β → ℝ} {v : ℝ} (h : Proxy1 (unif β) f v) :
    Proxy (unif (Fin m → Fin n → β)) (fun u (p : Fin m × Fin n) => f (u p.1 p.2)) v := by
  intro a
  calc mean (unif (Fin m → Fin n → β)) (fun u => .ofReal (exp (∑ p : Fin m × Fin n, a p * f (u p.1 p.2))))
      = ∏ i, mean (pi fun _ : Fin n => unif β) fun w => .ofReal (exp (∑ j, a (i, j) * f (w j))) := by
        rw [unif_pi, ← pi_eq_each, unif_pi, ← pi_eq_each, ← mean_pi_prod]
        simp only [Fintype.sum_prod_type, ofReal_exp_sum]
    _ ≤ ∏ i, ENNReal.ofReal (exp (v * (∑ j, a (i, j) ^ 2) / 2)) := prod_le_prod' fun i _ => h.pi fun j => a (i, j)
    _ = _ := by rw [← ofReal_exp_sum, Fintype.sum_prod_type, mul_sum, sum_div]

/-- The first n columns of the projection matrix. -/
theorem proxy_entry {n : ℕ} (hn : n ≤ 61440) :
    Proxy (unif Bits) (fun u (p : Fin 512 × Fin n) => (entry u p.1 p.2 : ℝ)) (1 / 2) :=
  proxy_comp (proxy_matrix (m := 512) (n := 61440) proxy_ternary)
    (e := fun p : Fin 512 × Fin n => (p.1, Fin.ofNat 61440 p.2)) fun p q h => by
      have h2 := congrArg (fun z => z.2.val) h
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (p.2.2.trans_le hn), Nat.mod_eq_of_lt (q.2.2.trans_le hn)] at h2
      exact Prod.ext (Prod.ext_iff.1 h).1 (Fin.ext h2)

theorem theta_le {s : ℝ} (hs : 2 ≤ s) : Gauss.theta s 0 ≤ 2.51 * s := by
  have h1 := (Gauss.theta_mem (a := 2) (by norm_num) hs 0).2
  have h2 : Gauss.delta 2 ≤ 1 / 1024 := Gauss.delta_two_le.trans <|
    (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (-(112.9) : ℝ) ≤ -(10 : ℕ))).trans_eq (by
      rw [rpow_neg (by norm_num), rpow_natCast]; norm_num)
  have h3 : √(2 * π) ≤ 2.507 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith [pi_lt_d4]
  have h4 : s * √(2 * π) * (1 + Gauss.delta 2) ≤ s * 2.507 * (1 + 1 / 1024) := by
    have := Gauss.delta_nonneg 2
    gcongr
  nlinarith

/-- The last step of both bounds. -/
theorem figure {s c a b : ℝ} {k : ℕ} (hs : 2 ≤ s) (hc : 2.51 * s ≤ exp c) (h : a + k * c - b ≤ -98) :
    exp a * Gauss.theta s 0 ^ k * exp (-b) ≤ 2 ^ (-141 : ℝ) := by
  have ht := Gauss.theta_pos (show 0 < s by linarith) 0
  calc exp a * Gauss.theta s 0 ^ k * exp (-b) ≤ exp a * exp c ^ k * exp (-b) := by
        gcongr; exact (theta_le hs).trans hc
    _ = exp (a + k * c - b) := by rw [← exp_nat_mul, ← exp_add, ← exp_add, sub_eq_add_neg]
    _ ≤ _ := by
        rw [rpow_def_of_pos (by norm_num)]
        exact exp_le_exp.2 (by nlinarith [log_two_lt_d9])

theorem all_columns : mean (unif Bits) (fun u => ind (¬ Stretch u 61440 208)) ≤ .ofReal (2 ^ (-141 : ℝ)) := by
  have h := tail (U := fun (u : Bits) (r : Fin 512) (j : Fin 61440) => (entry u r j : ℝ)) (proxy_entry le_rfl) (by norm_num)
    (lam := 208 ^ 2) (K := 70) (ρ := 11.32) (s := 4) (t := 0.3714) (by norm_num) (by rw [Fintype.card_fin]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [Fintype.card_fin]; norm_num)
  refine (mean_ind_mono _ fun u _ hu => ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · by_contra hn
    exact hu fun w => dual (fun (r : Fin 512) (j : Fin 61440) => (entry u r j : ℝ)) (by norm_num)
      (fun y => not_lt.1 fun hy => hn ⟨y, hy⟩) w
  · rw [Fintype.card_fin, Fintype.card_fin]
    refine figure (c := 2.32) (by norm_num) (le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 8)) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial]

theorem first_columns : mean (unif Bits) (fun u => ind (¬ Stretch u 128 38)) ≤ .ofReal (2 ^ (-141 : ℝ)) := by
  have h := tail (U := fun (u : Bits) (j : Fin 128) (r : Fin 512) => (entry u r j : ℝ))
    (proxy_transpose (U := fun (u : Bits) (r : Fin 512) (j : Fin 128) => (entry u r j : ℝ)) (proxy_entry (by norm_num)))
    (by norm_num)
    (lam := 38 ^ 2) (K := 16) (ρ := 5.66) (s := 2) (t := 3.93) (by norm_num) (by rw [Fintype.card_fin]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [Fintype.card_fin]; norm_num)
  refine (mean_ind_mono _ fun u _ hu => ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · by_contra hn
    refine hu fun w => not_lt.1 fun hw => hn ⟨w, hw.trans_eq (sum_congr rfl fun r _ => ?_)⟩
    rw [sum_congr rfl fun j _ => mul_comm _ (w j)]
  · rw [Fintype.card_fin, Fintype.card_fin]
    refine figure (c := 1.63) (by norm_num) (le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 8)) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial]
end MatrixTail

theorem tailMatrix : TailMatrix := by
  have two : (2 : ℝ) ^ (-141 : ℝ) + 2 ^ (-141 : ℝ) = 2 ^ (-140 : ℝ) := by
    rw [← two_mul, show (-140 : ℝ) = 1 + -141 by norm_num, rpow_add (by norm_num), rpow_one]
  refine ((mean_ind_mono _ fun u _ hu => not_and_or.1 hu).trans (mean_ind_or_le _ _ _)).trans ?_
  rw [← two, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add MatrixTail.all_columns MatrixTail.first_columns
end Graupel.Keygen.Whole
