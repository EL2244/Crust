import Sylvanite.Proof.Math.Privacy.Poisson
import Sylvanite.Proof.Math.Privacy.Close
/-!
# Norm tails of discrete Gaussians
-/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Real

variable {ι : Type} [Fintype ι] {η : ℝ}

theorem rho_anti {x y : ℝ} (h : x ≤ y) : rho y ≤ rho x :=
  ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by have := pi_pos; nlinarith))

/-- Chernoff bound for the scaled squared distance to the centre. -/
theorem dGaussVec_norm_tail {s : ι → ℝ} (hη : 0 < η) (hs : ∀ i, η ≤ s i) (he : eps1 η < 1)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (c : ι → ℝ) (T : ℝ) :
    Pr (dGaussVec s c) (fun x => T < ∑ i, (x i - c i) ^ 2 / s i ^ 2) ≤
      ENNReal.ofReal (((1 + eps1 η) / ((1 - eps1 η) * √(1 - θ))) ^ Fintype.card ι *
        exp (-π * θ * T)) := by
  classical
  have hs0 : ∀ i, 0 < s i := fun i => hη.trans_le (hs i)
  have e0 := eps1_nonneg η
  have e1 : 0 < 1 - eps1 η := by linarith
  have hr : 0 < √(1 - θ) := sqrt_pos.2 (by linarith)
  have hr1 : √(1 - θ) ≤ 1 := sqrt_le_one.2 (by linarith)
  have hr2 : √(1 - θ) ^ 2 = 1 - θ := sq_sqrt (by linarith)
  set Z := ∑' y : ι → ℤ, rho (∑ i, (y i - c i) ^ 2 / s i ^ 2) with hZ
  calc Pr (dGaussVec s c) (fun x => T < ∑ i, (x i - c i) ^ 2 / s i ^ 2)
      ≤ ∑' x : ι → ℤ, rho (θ * T) * Z⁻¹ *
          rho (∑ i, (x i - c i) ^ 2 / (s i / √(1 - θ)) ^ 2) := by
        rw [Pr_eq_tsum]
        refine ENNReal.tsum_le_tsum fun x => ?_
        split_ifs with hx
        · rw [dGaussVec_apply hs0, ← hZ, mul_right_comm, ← rho_add]
          gcongr
          apply rho_anti
          have : ∑ i, (x i - c i) ^ 2 / (s i / √(1 - θ)) ^ 2 =
              (1 - θ) * ∑ i, (x i - c i) ^ 2 / s i ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [div_pow, hr2, div_div_eq_mul_div]; ring
          rw [this]; nlinarith [mul_le_mul_of_nonneg_left hx.le h0]
        · exact bot_le
    _ = rho (θ * T) * ∏ i, ((∑' n : ℤ, rho ((n - c i) ^ 2 / s i ^ 2))⁻¹ *
          ∑' n : ℤ, rho ((n - c i) ^ 2 / (s i / √(1 - θ)) ^ 2)) := by
        rw [ENNReal.tsum_mul_left, tsum_rho_vec (fun i => s i / √(1 - θ)), hZ, tsum_rho_vec,
          ENNReal.prod_inv_distrib, Finset.prod_mul_distrib, mul_assoc]
        intro i _ j _ _; exact Or.inl (tsum_rho_ne_zero _)
    _ ≤ rho (θ * T) * ∏ _i : ι,
          ENNReal.ofReal ((1 + eps1 η) / ((1 - eps1 η) * √(1 - θ))) := by
        gcongr with i
        have hi := hs0 i
        have hle : η ≤ s i / √(1 - θ) := (hs i).trans (by rw [le_div_iff₀ hr]; nlinarith)
        calc _ ≤ (ENNReal.ofReal (s i * (1 - eps1 η)))⁻¹ *
              ENNReal.ofReal (s i / √(1 - θ) * (1 + eps1 η)) := by
              gcongr
              · exact (tsum_rho_one_dim hη (hs i) _).1
              · exact (tsum_rho_one_dim hη hle _).2
          _ = _ := by
              rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp
    _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity), rho,
          ← ENNReal.ofReal_mul (exp_pos _).le, mul_comm, mul_assoc]

/-- The scaled squared distance has mean about n / 2π; it exceeds n / 2 with probability at most
(13/20)^n. -/
theorem dGaussVec_half_tail {s : ι → ℝ} (hη : 0 < η) (hs : ∀ i, η ≤ s i)
    (he : eps1 η ≤ 1 / 1024) (c : ι → ℝ) :
    Pr (dGaussVec s c) (fun x => (Fintype.card ι : ℝ) / 2 < ∑ i, (x i - c i) ^ 2 / s i ^ 2) ≤
      ENNReal.ofReal ((13 / 20) ^ Fintype.card ι) := by
  have e0 := eps1_nonneg η
  refine (dGaussVec_norm_tail hη hs (by linarith) (θ := 1 / 2) (by norm_num) (by norm_num) c
    _).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : exp (-π * (1 / 2) * ((Fintype.card ι : ℝ) / 2)) = exp (-(π / 4)) ^ Fintype.card ι := by
    rw [← exp_nat_mul]; congr 1; ring
  have h2 : (2.189 : ℝ) ≤ exp (π / 4) := by
    have := Real.sum_le_exp_of_nonneg (x := 0.785) (by norm_num) 5
    have h3 : exp 0.785 ≤ exp (π / 4) := exp_le_exp.2 (by have := pi_gt_d2; linarith)
    simp only [Finset.sum_range_succ, Nat.factorial] at this
    refine le_trans ?_ (this.trans h3)
    norm_num
  have h4 : (0.707 : ℝ) ≤ √(1 - 1 / 2) := le_sqrt_of_sq_le (by norm_num)
  have e1 : 0 < 1 - eps1 η := by linarith
  rw [h1, ← mul_pow, exp_neg]
  gcongr
  calc (1 + eps1 η) / ((1 - eps1 η) * √(1 - 1 / 2)) * (exp (π / 4))⁻¹
      ≤ (1 + 1 / 1024) / ((1 - 1 / 1024) * 0.707) * (2.189 : ℝ)⁻¹ := by gcongr
    _ ≤ 13 / 20 := by norm_num

theorem ofReal_tail_le {n : ℕ} (hn : 208 ≤ n) :
    ENNReal.ofReal ((13 / 20) ^ n) ≤ ENNReal.ofReal ((1 / 2) ^ 128) := by
  refine ENNReal.ofReal_le_ofReal ?_
  calc (13 / 20 : ℝ) ^ n ≤ (13 / 20) ^ 208 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ ≤ _ := by
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by decide +kernel : 13 ^ 208 * 2 ^ 128 ≤ 1 ^ 128 * 20 ^ 208)

/-- Norm tail of a centred Gaussian of constant width. -/
theorem gaussOn_norm_tail {G : Type} [AddCommGroup G] (coord : G ≃+ (ι → ℤ)) {s : ℝ}
    (hη : 0 < η) (hs : η ≤ s) (he : eps1 η ≤ 1 / 1024) :
    Pr (gaussOn coord fun _ => s) (fun x => Fintype.card ι * s ^ 2 / 2 < sqNorm (coord x)) ≤
      ENNReal.ofReal ((13 / 20) ^ Fintype.card ι) := by
  have hs0 := hη.trans_le hs
  rw [gaussOn, Pr_map]
  refine (Pr_mono _ fun x _ hx => ?_).trans
    (dGaussVec_half_tail (s := fun _ => s) hη (fun _ => hs) he 0)
  simp only [AddEquiv.apply_symm_apply, sqNorm] at hx
  simp only [Pi.zero_apply, sub_zero, ← Finset.sum_div]
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- Norm tail of a = n + c₀, Gaussian on ℤ^ι + c₀ about a centre δ in [-1/2, 1/2]^ι. -/
theorem coset_norm_tail {s : ℝ} (hη : 0 < η) (hs : η ≤ s) (he : eps1 η ≤ 1 / 1024)
    (c₀ δ : ι → ℝ) (hδ : ∀ i, |δ i| ≤ 1 / 2) :
    Pr (dGaussVec (fun _ => s) fun i => δ i - c₀ i)
        (fun n => Fintype.card ι * (s / √2 + 1 / 2) ^ 2 < ∑ i, (n i + c₀ i) ^ 2) ≤
      ENNReal.ofReal ((13 / 20) ^ Fintype.card ι) := by
  have hs0 := hη.trans_le hs
  refine (Pr_mono _ fun n _ hn => ?_).trans
    (dGaussVec_half_tail (s := fun _ => s) hη (fun _ => hs) he fun i => δ i - c₀ i)
  by_contra hc
  rw [not_lt, ← Finset.sum_div, div_le_iff₀ (by positivity)] at hc
  set t := s / √2 with ht
  have t0 : 0 < t := by positivity
  have t2 : s ^ 2 = 2 * t ^ 2 := by
    rw [ht, div_pow, sq_sqrt (by norm_num)]; ring
  have term : ∀ i, ((n i : ℝ) + c₀ i) ^ 2 ≤
      (1 + 1 / (2 * t)) * (n i - (δ i - c₀ i)) ^ 2 + (t / 2 + 1 / 4) := fun i => by
    set a := (n i : ℝ) - (δ i - c₀ i) with ha
    have e : (n i : ℝ) + c₀ i = a + δ i := by rw [ha]; ring
    have h1 : 2 * (a * δ i) ≤ |a| := by
      have := le_abs_self (a * δ i)
      rw [abs_mul] at this
      nlinarith [abs_nonneg a, hδ i]
    have h2 : |a| ≤ 1 / (2 * t) * a ^ 2 + t / 2 := by
      have : 1 / (2 * t) * a ^ 2 + t / 2 - |a| = (|a| - t) ^ 2 / (2 * t) := by
        rw [← sq_abs a]; field_simp; ring
      have h3 : 0 ≤ (|a| - t) ^ 2 / (2 * t) := by positivity
      linarith
    have h3 : δ i ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (δ i), hδ i]
    rw [e]; nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have h5 : (1 + 1 / (2 * t)) * ∑ i, ((n i : ℝ) - (δ i - c₀ i)) ^ 2 ≤
      (1 + 1 / (2 * t)) * (Fintype.card ι / 2 * s ^ 2) := by gcongr
  have h6 : (1 + 1 / (2 * t)) * ((Fintype.card ι : ℝ) / 2 * s ^ 2) + Fintype.card ι * (t / 2 + 1 / 4)
      = Fintype.card ι * (t + 1 / 2) ^ 2 := by rw [t2]; field_simp; ring
  linarith

end Sylvanite.Privacy
