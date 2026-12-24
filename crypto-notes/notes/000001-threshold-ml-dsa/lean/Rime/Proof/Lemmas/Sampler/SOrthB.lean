import Rime.Proof.Lemmas.Sampler.SOrthA
import Rime.Proof.Lemmas.Sampler.SOrthStmt

open scoped BigOperators Nat
open Finset

namespace Rime.Lemmas.Sampler.S.Orth
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem term_le {k : ℕ} (hk : k ≤ 192) {x : ℝ} (hx : 1 ≤ x) :
    x ^ k * Real.exp (-(x ^ 2 / 2)) ≤ 4 ^ 96 * (96 ! : ℝ) * Real.exp (-(x ^ 2 / 4)) := by
  have h1 : x ^ k ≤ x ^ 192 := pow_le_pow_right₀ hx hk
  have h2 : x ^ 192 = 4 ^ 96 * (x ^ 2 / 4) ^ 96 := by ring
  have h3 := pow_le_fact_mul_exp' (by positivity : (0 : ℝ) ≤ x ^ 2 / 4) 96
  have h4 : Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 2)) = Real.exp (-(x ^ 2 / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he : 0 ≤ Real.exp (-(x ^ 2 / 2)) := (Real.exp_pos _).le
  calc x ^ k * Real.exp (-(x ^ 2 / 2)) ≤ x ^ 192 * Real.exp (-(x ^ 2 / 2)) := mul_le_mul_of_nonneg_right h1 he
    _ = 4 ^ 96 * (x ^ 2 / 4) ^ 96 * Real.exp (-(x ^ 2 / 2)) := by rw [h2]
    _ ≤ 4 ^ 96 * ((96 ! : ℝ) * Real.exp (x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 2)) := by gcongr
    _ = 4 ^ 96 * (96 ! : ℝ) * (Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 2))) := by ring
    _ = _ := by rw [h4]

noncomputable def gM (M r : ℝ) (ω : ℤ) : ℝ := if ω = 0 then 0 else M * r ^ ω.natAbs

theorem hasSum_gM {M r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : HasSum (gM M r) (2 * (M * r / (1 - r))) := by
  have hg : HasSum (fun n : ℕ => M * r ^ (n + 1)) (M * r / (1 - r)) := by
    have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (M * r)
    have e1 : (fun n : ℕ => M * r ^ (n + 1)) = fun i => M * r * r ^ i := by funext n; ring
    rw [e1, div_eq_mul_inv]; exact this
  have hpos : HasSum (fun n : ℕ => gM M r (n : ℤ)) (M * r / (1 - r)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    have h0 : ∑ i ∈ range 1, gM M r ((i : ℕ) : ℤ) = 0 := by simp [gM]
    rw [h0, sub_zero]
    have e : (fun n : ℕ => gM M r (((n + 1 : ℕ)) : ℤ)) = fun n : ℕ => M * r ^ (n + 1) := by
      funext n; unfold gM; rw [if_neg (by omega)]; congr 2
    rw [e]; exact hg
  have hneg : HasSum (fun n : ℕ => gM M r (-((n : ℤ) + 1))) (M * r / (1 - r)) := by
    have e : (fun n : ℕ => gM M r (-((n : ℤ) + 1))) = fun n : ℕ => M * r ^ (n + 1) := by
      funext n; unfold gM; rw [if_neg (by omega)]; congr 2
    rw [e]; exact hg
  have := HasSum.of_nat_of_neg_add_one hpos hneg
  rw [show 2 * (M * r / (1 - r)) = M * r / (1 - r) + M * r / (1 - r) by ring]
  exact this

theorem coef_le {w : ℝ} (hw : 1 ≤ w) {k : ℕ} (hk : k ≤ 192) (θ : ℝ) (ω : ℤ) (hω : ω ≠ 0) :
    ‖(-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) ^ k *
        ((Real.exp (-(2 * Real.pi ^ 2 * w * (ω : ℝ) ^ 2)) : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (θ : ℂ))‖ * √w ^ k ≤
      4 ^ 96 * (96 ! : ℝ) * Real.exp (-(Real.pi ^ 2 * w)) ^ ω.natAbs := by
  have hpi := Real.pi_pos
  have hw0 : 0 < w := by linarith
  have hs1 : 1 ≤ √w := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hw
  have hω1 : (1 : ℝ) ≤ |(ω : ℝ)| := by
    have : 1 ≤ |ω| := Int.one_le_abs hω
    exact_mod_cast this
  have hn1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (θ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have : (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (θ : ℂ)).re = 0 := by simp
    rw [this, Real.exp_zero]
  have hn2 : ‖(-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) ^ k‖ = (2 * Real.pi * |(ω : ℝ)|) ^ k := by
    rw [norm_pow]; congr 1
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  have hn3 : ‖(((Real.exp (-(2 * Real.pi ^ 2 * w * (ω : ℝ) ^ 2)) : ℝ) : ℂ))‖ =
      Real.exp (-(2 * Real.pi ^ 2 * w * (ω : ℝ) ^ 2)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [norm_mul, norm_mul, hn1, hn2, hn3, mul_one]
  set x := 2 * Real.pi * |(ω : ℝ)| * √w with hx
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ 2 * Real.pi * |(ω : ℝ)| * √w := by gcongr
  have hsq : √w ^ 2 = w := Real.sq_sqrt hw0.le
  have hx2 : x ^ 2 / 2 = 2 * Real.pi ^ 2 * w * (ω : ℝ) ^ 2 := by
    rw [hx, mul_pow, mul_pow, mul_pow, hsq, sq_abs]; ring
  have hx4 : x ^ 2 / 4 = Real.pi ^ 2 * w * (ω : ℝ) ^ 2 := by
    rw [hx, mul_pow, mul_pow, mul_pow, hsq, sq_abs]; ring
  have ht := term_le hk hx1
  rw [hx2, hx4] at ht
  have hL : (2 * Real.pi * |(ω : ℝ)|) ^ k * Real.exp (-(2 * Real.pi ^ 2 * w * (ω : ℝ) ^ 2)) * √w ^ k =
      x ^ k * Real.exp (-(2 * Real.pi ^ 2 * w * (ω : ℝ) ^ 2)) := by rw [hx, mul_pow]; ring
  rw [hL]
  refine ht.trans ?_
  gcongr
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hab : ((ω.natAbs : ℕ) : ℝ) ≤ (ω : ℝ) ^ 2 := by
    have h1 : ((ω.natAbs : ℕ) : ℝ) = |(ω : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1, ← sq_abs]
    nlinarith
  have : 0 ≤ Real.pi ^ 2 * w := by positivity
  nlinarith

theorem Bk_bound (hP : PoissonK) {w : ℝ} (hw : 1 ≤ w) (θ : ℝ) {k : ℕ} (hk : k ≤ 192) :
    |Bk w θ k - (if k = 0 then 1 else 0)| * √w ^ k ≤ 4 * (4 ^ 96 * (96 ! : ℝ)) * Real.exp (-(Real.pi ^ 2 * w)) := by
  have hw0 : 0 < w := by linarith
  have hpi := Real.pi_pos
  obtain ⟨-, hS⟩ := hP w θ k hw0
  set c : ℤ → ℂ := fun ω : ℤ => (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) ^ k *
      ((Real.exp (-(2 * Real.pi ^ 2 * w * (ω : ℝ) ^ 2)) : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (θ : ℂ)) with hc
  have hc0 : c 0 = if k = 0 then 1 else 0 := by
    simp only [hc]
    split_ifs with h
    · subst h; simp
    · simp [zero_pow h]
  have hU := hS.update 0 0
  rw [hc0] at hU
  set r := Real.exp (-(Real.pi ^ 2 * w)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 / 2 := by
    have : Real.pi ^ 2 * w ≥ 1 := by nlinarith [Real.pi_gt_three]
    have h2 : Real.exp (-(Real.pi ^ 2 * w)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
    linarith
  have hsk : 0 < √w ^ k := pow_pos (Real.sqrt_pos.2 hw0) k
  set M := 4 ^ 96 * (96 ! : ℝ) with hM
  have hG := hasSum_gM (M := M / √w ^ k) hr0 (by linarith)
  have hle : ∀ ω, ‖Function.update c 0 0 ω‖ ≤ gM (M / √w ^ k) r ω := by
    intro ω
    by_cases hω : ω = 0
    · subst hω; simp [gM]
    · rw [Function.update_of_ne hω, gM, if_neg hω, div_mul_eq_mul_div, le_div_iff₀ hsk]
      exact coef_le hw hk θ ω hω
  have hB := hU.norm_le_of_bounded hG hle
  have hB' : |Bk w θ k - (if k = 0 then 1 else 0)| ≤ 2 * (M / √w ^ k * r / (1 - r)) := by
    have e : ((0 : ℂ) - (if k = 0 then (1 : ℂ) else 0)) + ((Bk w θ k : ℝ) : ℂ) =
        (((Bk w θ k - (if k = 0 then 1 else 0)) : ℝ) : ℂ) := by
      split_ifs <;> push_cast <;> ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at hB
    exact hB
  have h1r : 1 / 2 ≤ 1 - r := by linarith
  calc |Bk w θ k - (if k = 0 then 1 else 0)| * √w ^ k ≤ 2 * (M / √w ^ k * r / (1 - r)) * √w ^ k :=
        mul_le_mul_of_nonneg_right hB' hsk.le
    _ = 2 * M * r / (1 - r) := by field_simp
    _ ≤ 2 * M * r / (1 / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) h1r
    _ = 4 * M * r := by ring
    _ = _ := by ring

end Rime.Lemmas.Sampler.S.Orth
