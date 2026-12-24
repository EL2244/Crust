import Moulin.Model.Window.Gate
open Moulin.Proof.Renyi

open scoped ENNReal BigOperators Classical Matrix
open Finset

namespace Moulin.Proof.Window

variable {τ : Ty} (P : Par τ) (k : Cst)

lemma Cst.rho_sq : k.ρ ^ 2 = k.r' / (1 + k.r') := by
  unfold Cst.ρ; rw [Real.sq_sqrt (div_nonneg k.r'_pos.le (by linarith [k.r'_pos]))]

lemma Cst.sc_sq : k.sc ^ 2 = k.ρ ^ 2 / k.α := by
  unfold Cst.sc
  rw [inv_pow, Real.sq_sqrt (by have := k.α_pos; have := k.r'_pos; positivity), Cst.rho_sq]
  have := k.α_pos; have := k.r'_pos
  field_simp
  ring

lemma Cst.sc_pos : 0 < k.sc := by
  unfold Cst.sc; have := k.α_pos; have := k.r'_pos; positivity

lemma Cst.rho_sq_pos : 0 < k.ρ ^ 2 := by
  rw [Cst.rho_sq]; have := k.r'_pos; positivity

lemma epsP_eq (hP : 3 ≤ τ.Pm) : 1 / (1 - 1 / (τ.Pm : ℝ)) = 1 + epsP τ := by
  unfold epsP
  have : (3 : ℝ) ≤ τ.Pm := by exact_mod_cast hP
  have h1 : (τ.Pm : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (τ.Pm : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma epsP_nn (hP : 3 ≤ τ.Pm) : 0 ≤ epsP τ := by
  unfold epsP; have : (3 : ℝ) ≤ τ.Pm := by exact_mod_cast hP
  apply div_nonneg zero_le_one; linarith

lemma epsP_le (hP : 3 ≤ τ.Pm) : epsP τ ≤ 1 / 2 := by
  unfold epsP; have : (3 : ℝ) ≤ τ.Pm := by exact_mod_cast hP
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma place_dot (j : τ.J) (w : τ.κ → ℝ) (x : τ.ι → ℝ) :
    x ⬝ᵥ P.place j w = ∑ kk, x (P.I j kk) * w kk := by
  unfold Par.place dotProduct
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun kk _ => ?_
  rw [sum_eq_single (P.I j kk)]
  · simp
  · intro a _ ha; rw [if_neg (Ne.symm ha), mul_zero]
  · simp

lemma place_sq (j : τ.J) (w : τ.κ → ℝ) : Renyi.sq (P.place j w) = ∑ kk, w kk ^ 2 := by
  unfold Renyi.sq
  have h : ∀ a, P.place j w a ^ 2 = ∑ kk, if P.I j kk = a then w kk ^ 2 else 0 := by
    intro a
    unfold Par.place
    by_cases ha : ∃ kk, P.I j kk = a
    · obtain ⟨k1, hk1⟩ := ha
      rw [sum_eq_single k1, sum_eq_single k1]
      · simp [hk1]
      · intro b _ hb; rw [if_neg]; intro e; exact hb (P.I_inj j (e.trans hk1.symm))
      · simp
      · intro b _ hb; rw [if_neg]; intro e; exact hb (P.I_inj j (e.trans hk1.symm))
      · simp
    · push_neg at ha
      simp [ha]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun kk _ => ?_
  rw [sum_eq_single (P.I j kk)]
  · simp
  · intro a _ ha; rw [if_neg (Ne.symm ha)]
  · simp

theorem S_eq (hP : 3 ≤ τ.Pm) (j : τ.J) {c : τ.Ch} (hc : P.adm c) (s : τ.Z) (X : τ.ι → ℤ) :
    Sst (k.ρ ^ 2) (P.place j fun kk => k.sc * (P.vX s c kk : ℝ) / (1 - 1 / (τ.Pm : ℝ)))
        (fun i => k.sc * X i) =
      (1 + epsP τ) * ((P.Y s c (P.sl j X) : ℝ) / k.nat) -
        (epsP τ + epsP τ ^ 2) * (∑ kk, ((P.vX s c kk : ℤ) : ℝ) ^ 2) / (2 * k.α) := by
  have he := epsP_eq hP
  have hw : (fun kk => k.sc * (P.vX s c kk : ℝ) / (1 - 1 / (τ.Pm : ℝ))) =
      fun kk => k.sc * (1 + epsP τ) * (P.vX s c kk : ℝ) := by
    funext kk; rw [← he]; ring
  rw [hw]
  unfold Sst
  rw [place_dot, place_sq]
  have hvX : ∀ kk, (P.vX s c kk : ℤ) = P.kap kk * P.cs c s kk := fun kk => by simp [Par.vX, hc]
  unfold Par.Y Par.sl Cst.nat
  simp only [hvX]
  push_cast
  have hs := Cst.sc_sq k
  have hα := k.α_pos
  have hr := Cst.rho_sq_pos k
  simp only [mul_pow]
  have h1 : ∑ x, k.sc * ((X (P.I j x) : ℤ) : ℝ) * (k.sc * (1 + epsP τ) * (((P.kap x : ℤ) : ℝ) * ((P.cs c s x : ℤ) : ℝ))) =
      k.sc ^ 2 * (1 + epsP τ) * ∑ x, ((X (P.I j x) : ℤ) : ℝ) * (((P.kap x : ℤ) : ℝ) * ((P.cs c s x : ℤ) : ℝ)) := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  have h2 : ∑ x, k.sc ^ 2 * (1 + epsP τ) ^ 2 * (((P.kap x : ℤ) : ℝ) ^ 2 * ((P.cs c s x : ℤ) : ℝ) ^ 2) =
      k.sc ^ 2 * (1 + epsP τ) ^ 2 * ∑ x, ((P.kap x : ℤ) : ℝ) ^ 2 * ((P.cs c s x : ℤ) : ℝ) ^ 2 := by
    rw [mul_sum]
  have hρ0 : k.ρ ≠ 0 := fun h => by simp [h] at hr
  rw [h1, h2, hs]
  field_simp
  ring

noncomputable def Par.Sx (j : τ.J) (s : τ.Z) (c : τ.Ch) (X : τ.ι → ℤ) : ℝ :=
  Sst (k.ρ ^ 2) (P.place j fun kk => k.sc * (P.vX s c kk : ℝ) / (1 - 1 / (τ.Pm : ℝ)))
    (fun i => k.sc * X i)
noncomputable def Par.Sp (j : τ.J) (s : τ.Z) (c : τ.Ch) (X : τ.ι → ℤ) : ℝ :=
  (P.Y s c (P.sl j X) : ℝ) / k.nat

theorem S_near (hP : 3 ≤ τ.Pm) (j : τ.J) {c : τ.Ch} (hc : P.adm c) (s : τ.Z) (X : τ.ι → ℤ)
    (hb : ∑ kk, ((P.vX s c kk : ℤ) : ℝ) ^ 2 ≤ k.b ^ 2 * k.α) (hcap : |P.Sx k j s c X| ≤ k.cap) :
    |P.Sx k j s c X - P.Sp k j s c X| ≤
      (epsP τ * k.cap + (epsP τ + epsP τ ^ 2) * k.b ^ 2 / 2) / (1 - epsP τ) := by
  have e := S_eq P k hP j hc s X
  have hε0 := epsP_nn hP
  have hε1 := epsP_le hP
  have hα := k.α_pos
  set ε := epsP τ
  set S := P.Sx k j s c X
  set S' := P.Sp k j s c X
  set q := (∑ kk, ((P.vX s c kk : ℤ) : ℝ) ^ 2) / (2 * k.α) with hq
  have hS : S = (1 + ε) * S' - (ε + ε ^ 2) * q := by
    simp only [S, S', Par.Sx, Par.Sp, e, hq]; ring
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ k.b ^ 2 / 2 := by
    rw [hq, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hD : (S - S') * (1 + ε) = ε * S - (ε + ε ^ 2) * q := by rw [hS]; ring
  have hnum : |ε * S - (ε + ε ^ 2) * q| ≤ ε * k.cap + (ε + ε ^ 2) * k.b ^ 2 / 2 := by
    have h1 : |ε * S| ≤ ε * k.cap := by rw [abs_mul, abs_of_nonneg hε0]; exact mul_le_mul_of_nonneg_left hcap hε0
    have h2 : (ε + ε ^ 2) * q ≤ (ε + ε ^ 2) * k.b ^ 2 / 2 := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hq1 (by positivity)
    have h3 : 0 ≤ (ε + ε ^ 2) * q := by positivity
    calc |ε * S - (ε + ε ^ 2) * q| ≤ |ε * S| + |(ε + ε ^ 2) * q| := abs_sub _ _
      _ ≤ ε * k.cap + (ε + ε ^ 2) * k.b ^ 2 / 2 := by rw [abs_of_nonneg h3]; linarith
  have h1e : 0 < 1 - ε := by linarith
  have hN : 0 ≤ ε * k.cap + (ε + ε ^ 2) * k.b ^ 2 / 2 := le_trans (abs_nonneg _) hnum
  have hSS : |S - S'| = |ε * S - (ε + ε ^ 2) * q| / (1 + ε) := by
    rw [← hD, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)]; field_simp
  rw [hSS, div_le_div_iff₀ (by linarith) h1e]
  nlinarith [abs_nonneg (ε * S - (ε + ε ^ 2) * q)]

theorem S_ge (hP : 3 ≤ τ.Pm) (j : τ.J) {c : τ.Ch} (hc : P.adm c) (s : τ.Z) (X : τ.ι → ℤ)
    (hb : ∑ kk, ((P.vX s c kk : ℤ) : ℝ) ^ 2 ≤ k.b ^ 2 * k.α)
    (h : (1 + epsP τ) * k.b ^ 2 / 2 ≤ P.Sp k j s c X) : P.Sp k j s c X ≤ P.Sx k j s c X := by
  have e := S_eq P k hP j hc s X
  have hε0 := epsP_nn hP
  have hα := k.α_pos
  have hq1 : (∑ kk, ((P.vX s c kk : ℤ) : ℝ) ^ 2) / (2 * k.α) ≤ k.b ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have : P.Sx k j s c X = (1 + epsP τ) * P.Sp k j s c X -
      (epsP τ + epsP τ ^ 2) * ((∑ kk, ((P.vX s c kk : ℤ) : ℝ) ^ 2) / (2 * k.α)) := by
    simp only [Par.Sx, Par.Sp, e]; ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hq1 (by positivity : (0 : ℝ) ≤ epsP τ + epsP τ ^ 2)]

theorem v_le (hP : 3 ≤ τ.Pm) (j : τ.J) (s : τ.Z) (c : τ.Ch)
    (hb : P.adm c → ∑ kk, ((P.kap kk * P.cs c s kk : ℤ) : ℝ) ^ 2 ≤ k.b ^ 2 * k.α) :
    Renyi.sq (P.place j fun kk => k.sc * (P.vX s c kk : ℝ) / (1 - 1 / (τ.Pm : ℝ))) ≤
      (k.b / (1 - 1 / (τ.Pm : ℝ))) ^ 2 * k.ρ ^ 2 := by
  rw [place_sq]
  have he := epsP_eq hP
  have hs := Cst.sc_sq k
  have hα := k.α_pos
  have hvb : ∑ kk, ((P.vX s c kk : ℤ) : ℝ) ^ 2 ≤ k.b ^ 2 * k.α := by
    by_cases hc : P.adm c
    · simpa [Par.vX, hc] using hb hc
    · simp only [Par.vX, hc, if_false, Int.cast_zero]; simp; positivity
  have : ∀ kk, (k.sc * (P.vX s c kk : ℝ) / (1 - 1 / (τ.Pm : ℝ))) ^ 2 =
      k.sc ^ 2 * (1 + epsP τ) ^ 2 * ((P.vX s c kk : ℤ) : ℝ) ^ 2 := by
    intro kk; rw [← he]; ring
  simp_rw [this]
  rw [← mul_sum, hs, div_pow, ← he]
  have h1 : (1 / (1 - 1 / (τ.Pm : ℝ))) ^ 2 = 1 / (1 - 1 / (τ.Pm : ℝ)) ^ 2 := by rw [div_pow, one_pow]
  rw [h1]
  have hpos : 0 < (1 - 1 / (τ.Pm : ℝ)) ^ 2 := by
    have : (3 : ℝ) ≤ τ.Pm := by exact_mod_cast hP
    have : 1 / (τ.Pm : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  rw [show k.ρ ^ 2 / k.α * (1 / (1 - 1 / (τ.Pm : ℝ)) ^ 2) * ∑ kk, ((P.vX s c kk : ℤ) : ℝ) ^ 2 =
      (k.ρ ^ 2 / (1 - 1 / (τ.Pm : ℝ)) ^ 2) * ((∑ kk, ((P.vX s c kk : ℤ) : ℝ) ^ 2) / k.α) by ring]
  rw [show k.b ^ 2 / (1 - 1 / (τ.Pm : ℝ)) ^ 2 * k.ρ ^ 2 =
      (k.ρ ^ 2 / (1 - 1 / (τ.Pm : ℝ)) ^ 2) * k.b ^ 2 by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ hα]; exact hvb

end Moulin.Proof.Window
