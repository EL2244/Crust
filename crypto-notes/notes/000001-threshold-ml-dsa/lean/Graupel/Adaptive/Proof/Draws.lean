import Graupel.Adaptive.Proof.Bayes
import Graupel.Adaptive.Proof.Second
noncomputable section
namespace Graupel.Adaptive
open Classical Real Finset Function Common Common.Gauss
open scoped ENNReal
variable {N : ℕ} {σ : ℝ} {β : Type}

theorem sigma_pos (hσ : √2 ≤ σ) : 0 < σ := lt_of_lt_of_le (by positivity) hσ
theorem one_le_width (hσ : √2 ≤ σ) (i : ℕ) : 1 ≤ σ * √((i + 1) / (i + 2)) := by
  have h0 := sigma_pos hσ
  have h1 : 2 ≤ σ ^ 2 := by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h2 : (1 : ℝ) / 2 ≤ (i + 1) / (i + 2) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  refine (pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, sq_sqrt (by positivity)]
  nlinarith
theorem one_le_factor {α : ℝ} (hα : 1 ≤ α) : 1 ≤ (1 + delta α) / (1 - delta α) := by
  rw [le_div_iff₀ (by linarith [delta_lt_one hα])]; linarith [delta_nonneg α]
theorem band_succ (σ : ℝ) (m : ℕ) : band σ (m + 2) =
    band σ (m + 1) * ((1 + delta (σ * √((m + 1) / (m + 2)))) / (1 - delta (σ * √((m + 1) / (m + 2))))) := by
  simp only [band, show m + 2 - 1 = m + 1 from rfl, Nat.add_sub_cancel, prod_range_succ]
theorem one_le_band (hσ : √2 ≤ σ) (m : ℕ) : 1 ≤ band σ m :=
  prod_induction _ (1 ≤ ·) (fun _ _ a b => one_le_mul_of_one_le_of_one_le a b) le_rfl fun i _ =>
    one_le_factor (one_le_width hσ i)
theorem band_mono (hσ : √2 ≤ σ) {m n : ℕ} (h : m + 1 ≤ n) : band σ (m + 1) ≤ band σ n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    rw [band_succ]
    exact ih.trans (le_mul_of_one_le_right (zero_le_one.trans (one_le_band hσ _)) (one_le_factor (one_le_width hσ l)))
theorem left_zero (hσ : 0 < σ) (m : ℕ) : left σ 0 m = σ * √m := by
  rw [left, zero_pow two_ne_zero, sub_zero, sqrt_mul (Nat.cast_nonneg m), sqrt_sq hσ.le, mul_comm]

theorem total_band (hσ : √2 ≤ σ) (c : Fin N → ℝ) : ∀ (m : ℕ) (H : Finset (Fin N)), #H = m + 1 →
    RatioLe (.ofReal (band σ (m + 1))) (total (fun i => gauss σ (c i)) H) (gauss (left σ 0 (m + 1)) (∑ j ∈ H, c j)) ∧
    RatioLe (.ofReal (band σ (m + 1))) (gauss (left σ 0 (m + 1)) (∑ j ∈ H, c j)) (total (fun i => gauss σ (c i)) H)
  | 0, H, h => by
    obtain ⟨i, rfl⟩ := card_eq_one.1 h
    have : total (fun i => gauss σ (c i)) {i} = gauss σ (c i) := by
      rw [total_erase _ (mem_singleton_self i), erase_singleton, total_empty]
      exact ext_mean fun g => by simp [conv]
    simp [this, band, left_zero (sigma_pos hσ), RatioLe.refl]
  | m + 1, H, h => by
    have h0 := sigma_pos hσ
    obtain ⟨i, hi⟩ : H.Nonempty := card_pos.1 (by omega)
    have ih := total_band hσ c m (H.erase i) (by rw [card_erase_of_mem hi]; omega)
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have step := conv_gauss (a := left σ 0 (m + 1)) (b := σ) (c := left σ 0 (m + 2)) (α := σ * √((m + 1) / (m + 2)))
      (by rw [left_zero h0]; positivity) h0 (by rw [left_zero h0]; positivity)
      (by rw [left_zero h0, left_zero h0, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]; push_cast; ring)
      (one_le_width hσ m)
      (by
        rw [left_zero h0, left_zero h0, sqrt_div (by positivity)]; push_cast
        have : 0 < √((m : ℝ) + 2) := by positivity
        exact le_of_eq (by field_simp)) (∑ j ∈ H.erase i, c j) (c i)
    rw [sum_erase_add _ _ hi] at step
    rw [total_erase _ hi, band_succ, ENNReal.ofReal_mul (zero_le_one.trans (one_le_band hσ _))]
    exact ⟨by simpa using (ih.1.conv (RatioLe.refl _)).trans step.1,
      by simpa [mul_comm] using step.2.trans (ih.2.conv (RatioLe.refl _))⟩

theorem ratio_of_weights {p g : PMF β} {T K ρ : ℝ≥0∞} {w : β → ℝ≥0∞} (hT : T ≠ ⊤) (K0 : K ≠ 0) (hK : K ≠ ⊤)
    (hp : ∀ x, T * p x = w x) (up : ∀ x, w x ≤ ρ * (K * g x)) (dn : ∀ x, K * g x ≤ ρ * w x) :
    RatioLe (ρ * ρ) p g ∧ RatioLe (ρ * ρ) g p := by
  simp only [← hp] at up dn
  have s1 := ENNReal.tsum_le_tsum up
  have s2 := ENNReal.tsum_le_tsum dn
  simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] at s1 s2
  have T0 : T ≠ 0 := fun z => K0 (nonpos_iff_eq_zero.1 (by simpa [z] using s2))
  refine ⟨fun x => (ENNReal.mul_le_mul_iff_right T0 hT).1 ((up x).trans ?_),
    fun x => (ENNReal.mul_le_mul_iff_right K0 hK).1 ((dn x).trans ?_)⟩
  · calc ρ * (K * g x) ≤ ρ * (ρ * T * g x) := by gcongr
      _ = _ := by ring
  · calc ρ * (T * p x) ≤ ρ * (ρ * K * p x) := by gcongr
      _ = _ := by ring

theorem gauss_mul {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (h2 : s ^ 2 = a ^ 2 + b ^ 2) (u v : ℝ) (R x : ℤ) :
    gauss a u x * gauss b v (R - x) =
      .ofReal (rho s (R - (u + v)) * theta (a * b / s) (u + (R - (u + v)) * a ^ 2 / s ^ 2) / (theta a u * theta b v)) *
        gauss (a * b / s) (u + (R - (u + v)) * a ^ 2 / s ^ 2) x := by
  have hw : 0 < a * b / s := by positivity
  have ta := theta_pos ha u
  have tb := theta_pos hb v
  have tw := theta_pos hw (u + (R - (u + v)) * a ^ 2 / s ^ 2)
  rw [gauss_apply ha.ne', gauss_apply hb.ne', gauss_apply hw.ne', ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) ta).le,
    ← ENNReal.ofReal_mul (div_pos (mul_pos (rho_pos _ _) tw) (mul_pos ta tb)).le]
  have e : rho a (x - u) * rho b ((R - x : ℤ) - v) =
      rho s (R - (u + v)) * rho (a * b / s) (x - (u + (R - (u + v)) * a ^ 2 / s ^ 2)) := by
    rw [rho, rho, rho, rho, ← exp_add, ← exp_add]
    congr 1
    have h3 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    rw [div_pow, h2]; push_cast; field_simp; ring
  congr 1
  rw [div_mul_div_comm, e]
  generalize theta (a * b / s) _ = t at tw ⊢
  generalize rho (a * b / s) _ = r
  field_simp

theorem post_band (hσ : √2 ≤ σ) (c : Fin N → ℝ) {M : ℕ} (H : Finset (Fin N)) (R : ℤ) (i : Fin N) (hi : i ∈ H) (h2 : 2 ≤ #H)
    (hM : #H ≤ M) : RatioLe (.ofReal (band σ M ^ 2)) (post (fun i => gauss σ (c i)) H R i) (link σ 0 c 0 H R i) ∧
      RatioLe (.ofReal (band σ M ^ 2)) (link σ 0 c 0 H R i) (post (fun i => gauss σ (c i)) H R i) := by
  have h0 := sigma_pos hσ
  obtain ⟨m, hm⟩ : ∃ m, #H = m + 2 := ⟨#H - 2, by omega⟩
  have t := total_band hσ c m (H.erase i) (by rw [card_erase_of_mem hi]; omega)
  have b : ENNReal.ofReal (band σ (m + 1)) ≤ .ofReal (band σ M) := ENNReal.ofReal_le_ofReal (band_mono hσ (by omega))
  have pa : 0 < left σ 0 (m + 1) := by rw [left_zero h0]; positivity
  have pb : 0 < left σ 0 (m + 2) := by rw [left_zero h0]; positivity
  have e := gauss_mul h0 pa pb (by
    rw [left_zero h0, left_zero h0, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]; push_cast; ring)
    (c i) (∑ j ∈ H.erase i, c j) R
  rw [add_sum_erase _ _ hi] at e
  rw [sq, ENNReal.ofReal_mul (zero_le_one.trans (one_le_band hσ _))]
  simp only [link, hm, add_zero, show m + 2 - 1 = m + 1 from rfl]
  exact ratio_of_weights (PMF.apply_ne_top _ _) (ENNReal.ofReal_pos.2 (div_pos (mul_pos (rho_pos _ _)
      (theta_pos (div_pos (mul_pos h0 pa) pb) _)) (mul_pos (theta_pos h0 _) (theta_pos pa _)))).ne' ENNReal.ofReal_ne_top
    (total_mul_post _ hi R)
    (fun x => le_of_le_of_eq (by rw [weight, mul_left_comm]; exact mul_le_mul_right ((t.1.mono b) _) _) (congrArg _ (e x)))
    (fun x => (e x).ge.trans (by rw [weight, mul_left_comm]; exact mul_le_mul_right ((t.2.mono b) _) _))

/-- A bound on each step gives a bound on all corruptions, for a measure of distance that multiplies along steps. -/
theorem falls_steps (D : ∀ {γ : Type}, PMF γ → PMF γ → ℝ≥0∞ → Prop) {r : ℝ≥0∞}
    (stay : ∀ (v : Shown N) (n : ℕ), D (PMF.pure v) (PMF.pure v) (r ^ n))
    (seq : ∀ (p p' : PMF ℤ) (f f' : ℤ → PMF (Shown N)) (s : ℝ≥0∞), D p p' r → (∀ x, D (f x) (f' x) s) →
      D (p.bind f) (p'.bind f') (r * s))
    {s s' : Finset (Fin N) → ℤ → Fin N → PMF ℤ} {M : ℕ}
    (h : ∀ H R i, i ∈ H → 2 ≤ #H → #H ≤ M → D (s H R i) (s' H R i) r) (nx : Shown N → Option (Fin N)) :
    ∀ (k : ℕ) (H : Finset (Fin N)) (R : ℤ) (v : Shown N), #H ≤ M →
      D (falls s nx k H R v) (falls s' nx k H R v) (r ^ (#H - 1))
  | 0, _, _, v, _ => stay v _
  | k + 1, H, R, v, hM => by
    simp only [falls]
    cases nx v with
    | none => exact stay v _
    | some i =>
      by_cases g : i ∈ H ∧ 2 ≤ #H
      swap
      · simp only [if_neg g]; exact stay v _
      simp only [if_pos g]
      have ce := card_erase_of_mem g.1
      rw [show #H - 1 = #(H.erase i) - 1 + 1 by omega, pow_succ']
      exact seq _ _ _ _ _ (h H R i g.1 g.2 hM) fun x => falls_steps D stay seq h nx k _ _ _ (by omega)

theorem draws_holds : Draws := by
  intro N σ c H next k hσ hH
  obtain ⟨m, hm⟩ : ∃ m, #H = m + 1 := ⟨#H - 1, by have := card_pos.2 hH; omega⟩
  have b1 := one_le_band hσ #H
  have b2 : 1 ≤ band σ #H ^ 2 := one_le_pow₀ b1
  have r1 : 1 ≤ ENNReal.ofReal (band σ #H ^ 2) := ENNReal.one_le_ofReal.2 b2
  have t := total_band hσ c m H hm
  rw [← hm] at t
  have up : ENNReal.ofReal (band σ #H) ≤ .ofReal (band σ #H ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)
  have ratio {s s'} := falls_steps (N := N) (fun p p' r => RatioLe r p p') (r := .ofReal (band σ #H ^ 2))
    (fun v n => RatioLe.of_eq rfl (one_le_pow₀ r1)) (fun p p' f f' s h h' => h.bind fun x _ => h' x) (s := s) (s' := s') (M := #H)
  have pw (r : ℝ≥0∞) : r ^ #H = r * r ^ (#H - 1) := by rw [← pow_succ', hm, Nat.add_sub_cancel]
  rw [real_eq, chain, add_zero, pow_mul, ENNReal.ofReal_pow (by linarith), pw]
  refine ⟨(t.1.mono up).bind fun R _ => (ratio (fun H' R i a b d => (post_band hσ c H' R i a b d).1) _ k H R [] le_rfl).map _,
    (t.2.mono up).bind fun R _ => (ratio (fun H' R i a b d => (post_band hσ c H' R i a b d).2) _ k H R [] le_rfl).map _,
    fun n hn => ?_⟩
  have ha : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have s1 := one_le_second b2 hn
  rw [ENNReal.ofReal_pow (by linarith), pw]
  refine (renyi_bind_le_mul ha _ _ fun R _ => (renyi_map ha ..).trans
    (falls_steps (N := N) (fun p p' r => renyi n p p' ≤ r) (r := .ofReal (second n (band σ #H ^ 2)))
      (fun v l => (renyi_self ha _).le.trans (one_le_pow₀ (ENNReal.one_le_ofReal.2 s1)))
      (fun p p' f f' s h h' => (renyi_bind_le_mul ha _ _ fun x _ => h' x).trans (mul_le_mul_left h _))
      (fun H' R i a b d => renyi_le_second b2 (post_band hσ c H' R i a b d).1 (post_band hσ c H' R i a b d).2 hn)
      (next R) k H R [] le_rfl)).trans (mul_le_mul_left (renyi_le_second b2 (t.1.mono up) (t.2.mono up) hn) _)

end Graupel.Adaptive
