import MomentMatching.Proof.Coupling
/-! # The second moment of the likelihood ratio -/

section
open scoped ENNReal BigOperators
open MeasureTheory
namespace MomentMatching.Proof

theorem SR_eq_Q {Ω : Type} (P Q : PMF Ω) {α : ℝ} (hα : 1 < α) (L : Ω → ℝ) (hL : ∀ z, 0 ≤ L z)
    (hPQ : ∀ z, P z = ENNReal.ofReal (L z) * Q z) :
    SR α P Q = ∑' z, Q z * ENNReal.ofReal (L z ^ α) := by
  unfold SR
  refine tsum_congr fun z => ?_
  have ha0 : 0 < α := by linarith
  by_cases hq : Q z = 0
  · rw [hPQ z, hq, mul_zero, ENNReal.zero_rpow_of_pos ha0, zero_mul, zero_mul]
  · have hqt : Q z ≠ ⊤ := PMF.apply_ne_top Q z
    rw [hPQ z, ENNReal.mul_rpow_of_nonneg _ _ ha0.le, ENNReal.ofReal_rpow_of_nonneg (hL z) ha0.le,
      mul_assoc, ← ENNReal.rpow_add _ _ hq hqt, add_sub_cancel, ENNReal.rpow_one, mul_comm]

theorem sum_rpow_eq {Ω : Type} (Q : PMF Ω) {α : ℝ} (hα : 1 < α) (L : Ω → ℝ) (hL : ∀ z, 0 ≤ L z)
    (h1 : ∑' z, Q z * ENNReal.ofReal (L z) = 1) :
    ∑' z, Q z * ENNReal.ofReal (L z ^ α) =
      1 + ∑' z, Q z * ENNReal.ofReal (Renyi.Psi α (L z)) := by
  have hΨ : ∀ z, 0 ≤ Renyi.Psi α (L z) := fun z => Renyi.Psi_nonneg hα.le (hL z)
  have key : ∀ z, ENNReal.ofReal (L z ^ α) + ENNReal.ofReal (α - 1) =
      ENNReal.ofReal (Renyi.Psi α (L z)) + ENNReal.ofReal α * ENNReal.ofReal (L z) := by
    intro z
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (hL z) _) (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (hΨ z) (mul_nonneg (by linarith) (hL z))]
    congr 1
    unfold Renyi.Psi; ring
  have hsum : ∑' z, Q z * ENNReal.ofReal (L z ^ α) + ENNReal.ofReal (α - 1) =
      ∑' z, Q z * ENNReal.ofReal (Renyi.Psi α (L z)) + ENNReal.ofReal α := by
    have e1 : ∑' z, Q z * (ENNReal.ofReal (L z ^ α) + ENNReal.ofReal (α - 1)) =
        ∑' z, Q z * ENNReal.ofReal (L z ^ α) + ENNReal.ofReal (α - 1) := by
      simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have e2 : ∑' z, Q z * (ENNReal.ofReal (Renyi.Psi α (L z)) + ENNReal.ofReal α * ENNReal.ofReal (L z)) =
        ∑' z, Q z * ENNReal.ofReal (Renyi.Psi α (L z)) + ENNReal.ofReal α := by
      simp only [mul_add, ENNReal.tsum_add]
      congr 1
      simp only [mul_left_comm (Q _) (ENNReal.ofReal α), ENNReal.tsum_mul_left, h1, mul_one]
    rw [← e1, ← e2]
    exact tsum_congr fun z => by rw [key z]
  have hα1 : ENNReal.ofReal α = 1 + ENNReal.ofReal (α - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]; congr 1; ring
  have h2 : ∑' z, Q z * ENNReal.ofReal (L z ^ α) + ENNReal.ofReal (α - 1) =
      (1 + ∑' z, Q z * ENNReal.ofReal (Renyi.Psi α (L z))) + ENNReal.ofReal (α - 1) := by
    rw [hsum, hα1]; ring
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h2

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators
open MeasureTheory Filter
namespace MomentMatching.Proof

theorem regions {Ω : Type} (Q : PMF Ω) (Ψv : Ω → ℝ≥0∞) (yv : Ω → ℝ) (y : ℕ → ℝ)
    (htop : Tendsto y atTop atTop) (c0 : ℝ≥0∞) (S2 : Ω → ℝ≥0∞) (g : ℕ → ℝ≥0∞) (tail : ℕ → ℝ≥0∞)
    (h0 : ∀ z, yv z ≤ y 0 → Ψv z ≤ c0 * S2 z)
    (hi : ∀ z n, y n < yv z → yv z ≤ y (n + 1) → Ψv z ≤ g (n + 1))
    (ht : ∀ n, ∑' z, (if y n < yv z then Q z else 0) ≤ tail n) :
    ∑' z, Q z * Ψv z ≤ c0 * ∑' z, Q z * S2 z + ∑' n, tail n * g (n + 1) := by
  have hex : ∀ z, ∃ n, yv z ≤ y n := fun z => (htop.eventually (eventually_ge_atTop (yv z))).exists
  classical
  let N : Ω → ℕ := fun z => Nat.find (hex z)
  have hN : ∀ z, yv z ≤ y (N z) := fun z => Nat.find_spec (hex z)
  have hNmin : ∀ z n, N z = n + 1 → y n < yv z := fun z n hn => by
    have := Nat.find_min (hex z) (show n < N z by omega)
    exact lt_of_not_ge this
  have pt : ∀ z, Q z * Ψv z ≤ (if N z = 0 then c0 * (Q z * S2 z) else 0) +
      ∑' n, (if N z = n + 1 then Q z * g (n + 1) else 0) := by
    intro z
    rcases h : N z with _ | n
    · simp only [if_true, Nat.zero_ne_add_one, if_false, tsum_zero, add_zero]
      have := h0 z (h ▸ hN z)
      calc Q z * Ψv z ≤ Q z * (c0 * S2 z) := by gcongr
        _ = c0 * (Q z * S2 z) := by ring
    · simp only [Nat.add_one_ne_zero, if_false, zero_add]
      refine le_trans ?_ (ENNReal.le_tsum n)
      simp only [if_true]
      have := hi z n (hNmin z n h) (h ▸ hN z)
      gcongr
  calc ∑' z, Q z * Ψv z
      ≤ ∑' z, ((if N z = 0 then c0 * (Q z * S2 z) else 0) +
          ∑' n, (if N z = n + 1 then Q z * g (n + 1) else 0)) := ENNReal.tsum_le_tsum pt
    _ = ∑' z, (if N z = 0 then c0 * (Q z * S2 z) else 0) +
          ∑' n, ∑' z, (if N z = n + 1 then Q z * g (n + 1) else 0) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_comm]
    _ ≤ c0 * ∑' z, Q z * S2 z + ∑' n, tail n * g (n + 1) := by
        gcongr with n
        · rw [← ENNReal.tsum_mul_left]
          exact ENNReal.tsum_le_tsum fun z => by split_ifs <;> simp
        · calc ∑' z, (if N z = n + 1 then Q z * g (n + 1) else 0)
              ≤ ∑' z, (if y n < yv z then Q z else 0) * g (n + 1) := by
                refine ENNReal.tsum_le_tsum fun z => ?_
                split_ifs with h1 h2
                · exact le_rfl
                · exact absurd (hNmin z n h1) h2
                · exact bot_le
                · exact bot_le
            _ = (∑' z, (if y n < yv z then Q z else 0)) * g (n + 1) := ENNReal.tsum_mul_right
            _ ≤ tail n * g (n + 1) := by gcongr; exact ht n

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators
open MeasureTheory
namespace MomentMatching.Proof
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Fg_eq_ofReal (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) [Nonempty κ] (f : ℝ → ℝ)
    (hf0 : ∀ u, 0 ≤ f u) (hfm : Measurable f) (K k : ℝ) (hk : 0 ≤ k) (hfe : ∀ u, |f u| ≤ K * Real.exp (k * |u|))
    (Y : ι → ℝ) : Fg a (prodE f) Y = ENNReal.ofReal (FgR a (prodR f) Y) := by
  unfold Fg FgR prodE prodR
  have hint := integrable_prod_uOf a ha Y Finset.univ (fun _ => f) K k hk (fun _ u => hfe u) (fun _ => hfm)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun p => Finset.prod_nonneg fun i _ => hf0 _)]
  refine lintegral_congr fun p => ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hf0 _]

theorem mink3 {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω] (Q : PMF Ω)
    (f a b c : Ω → ℝ) (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z) (hc : ∀ z, 0 ≤ c z)
    (hf : ∀ z, |f z| ≤ a z + b z + c z) :
    (∑' z, Q z * ENNReal.ofReal (f z ^ 2)) ^ (1 / 2 : ℝ) ≤
      (∑' z, Q z * ENNReal.ofReal (a z ^ 2)) ^ (1 / 2 : ℝ) + (∑' z, Q z * ENNReal.ofReal (b z ^ 2)) ^ (1 / 2 : ℝ) +
        (∑' z, Q z * ENNReal.ofReal (c z ^ 2)) ^ (1 / 2 : ℝ) := by
  have hT : ∀ g : Ω → ℝ≥0∞, ∑' z, Q z * g z = ∫⁻ z, g z ∂Q.toMeasure := fun g => by
    rw [lintegral_countable']
    exact tsum_congr fun z => by rw [PMF.toMeasure_apply_singleton Q z (measurableSet_singleton z), mul_comm]
  have hsq : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (x ^ 2) = ENNReal.ofReal x ^ (2 : ℝ) := fun x hx => by
    rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.rpow_two]
  have ef : ∑' z, Q z * ENNReal.ofReal (f z ^ 2) = ∫⁻ z, ENNReal.ofReal |f z| ^ (2 : ℝ) ∂Q.toMeasure := by
    rw [hT]; exact lintegral_congr fun z => by rw [← hsq _ (abs_nonneg _), sq_abs]
  have ea : ∑' z, Q z * ENNReal.ofReal (a z ^ 2) = ∫⁻ z, ENNReal.ofReal (a z) ^ (2 : ℝ) ∂Q.toMeasure := by
    rw [hT]; exact lintegral_congr fun z => hsq _ (ha z)
  have eb : ∑' z, Q z * ENNReal.ofReal (b z ^ 2) = ∫⁻ z, ENNReal.ofReal (b z) ^ (2 : ℝ) ∂Q.toMeasure := by
    rw [hT]; exact lintegral_congr fun z => hsq _ (hb z)
  have ec : ∑' z, Q z * ENNReal.ofReal (c z ^ 2) = ∫⁻ z, ENNReal.ofReal (c z) ^ (2 : ℝ) ∂Q.toMeasure := by
    rw [hT]; exact lintegral_congr fun z => hsq _ (hc z)
  rw [ef, ea, eb, ec]
  have hm : ∀ g : Ω → ℝ≥0∞, AEMeasurable g Q.toMeasure := fun g => (measurable_of_countable g).aemeasurable
  calc (∫⁻ z, ENNReal.ofReal |f z| ^ (2 : ℝ) ∂Q.toMeasure) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ z, (ENNReal.ofReal (a z) + ENNReal.ofReal (b z) + ENNReal.ofReal (c z)) ^ (2 : ℝ) ∂Q.toMeasure) ^
          (1 / 2 : ℝ) := by
        gcongr with z
        rw [← ENNReal.ofReal_add (ha z) (hb z), ← ENNReal.ofReal_add (by linarith [ha z, hb z]) (hc z)]
        exact ENNReal.ofReal_le_ofReal (hf z)
    _ ≤ (∫⁻ z, (ENNReal.ofReal (a z) + ENNReal.ofReal (b z)) ^ (2 : ℝ) ∂Q.toMeasure) ^ (1 / 2 : ℝ) +
          (∫⁻ z, ENNReal.ofReal (c z) ^ (2 : ℝ) ∂Q.toMeasure) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_Lp_add_le (p := 2) (hm _) (hm _) (by norm_num)
    _ ≤ _ := by
        gcongr
        exact ENNReal.lintegral_Lp_add_le (p := 2) (hm _) (hm _) (by norm_num)

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators
open MeasureTheory
namespace MomentMatching.Proof

theorem e1_gap {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 100) : e1r ε + 1 - 2 / e1r ε ≤ 6.1 * ε := by
  unfold e1r
  have hp : 0 < 1 - ε := by linarith
  have hq : 0 < 1 + ε := by linarith
  rw [div_div_eq_mul_div, div_add_one hp.ne', div_sub_div _ _ hp.ne' hq.ne', div_le_iff₀ (by positivity)]
  have h3 : 0 ≤ ε * (0.1 + 2 * ε - 6.1 * ε ^ 2) := mul_nonneg h0 (by nlinarith)
  nlinarith

theorem one_le_e1r {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 100) : 1 ≤ e1r ε := by
  unfold e1r; rw [le_div_iff₀ (by linarith)]; linarith

theorem comp1 {Ω T : Type} [MeasurableSpace T] (Q : PMF Ω) (N : Measure T) [IsProbabilityMeasure N]
    (Yv : Ω → T) (Fr : T → ℝ) (hF0 : ∀ y, 0 ≤ Fr y) (hFm : Measurable Fr) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100) (Lsum : ℝ≥0∞)
    (h1 : ENNReal.ofReal (1 / e1r ε) * ∫⁻ y, ENNReal.ofReal (Fr y) ∂N ≤
      ∑' z, Q z * ENNReal.ofReal (Fr (Yv z)))
    (h2 : ∑' z, Q z * ENNReal.ofReal (Fr (Yv z)) ^ 2 ≤ ENNReal.ofReal (e1r ε) * ∫⁻ y, ENNReal.ofReal (Fr y) ^ 2 ∂N)
    (hN1 : ∫⁻ y, ENNReal.ofReal (Fr y) ∂N = 1)
    (hD : (∫⁻ y, ENNReal.ofReal ((Fr y - 1) ^ 2) ∂N) ^ (1 / 2 : ℝ) ≤ Lsum) :
    ∑' z, Q z * ENNReal.ofReal ((Fr (Yv z) - 1) ^ 2) ≤ ENNReal.ofReal (e1r ε) * Lsum ^ 2 + ENNReal.ofReal (6.1 * ε) := by
  have he1 := one_le_e1r hε0 hε1
  have pt : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal ((x - 1) ^ 2) + 2 * ENNReal.ofReal x = ENNReal.ofReal x ^ 2 + 1 := by
    intro x hx
    rw [← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity) zero_le_one]
    congr 1; ring
  have hN2 : ∫⁻ y, ENNReal.ofReal (Fr y) ^ 2 ∂N = ∫⁻ y, ENNReal.ofReal ((Fr y - 1) ^ 2) ∂N + 1 := by
    have e := lintegral_congr (μ := N) fun y => pt (Fr y) (hF0 y)
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), hN1,
      lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one, mul_one] at e
    have : ∫⁻ y, ENNReal.ofReal ((Fr y - 1) ^ 2) ∂N + 2 = (∫⁻ y, ENNReal.ofReal ((Fr y - 1) ^ 2) ∂N + 1) + 1 := by
      rw [add_assoc, one_add_one_eq_two]
    rw [this] at e
    exact ((ENNReal.add_left_inj ENNReal.one_ne_top).1 e).symm
  have hD2 : ∫⁻ y, ENNReal.ofReal ((Fr y - 1) ^ 2) ∂N ≤ Lsum ^ 2 := by
    have := ENNReal.rpow_le_rpow hD (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.rpow_two] at this
  have hQ : ∑' z, Q z * ENNReal.ofReal ((Fr (Yv z) - 1) ^ 2) + 2 * ∑' z, Q z * ENNReal.ofReal (Fr (Yv z)) =
      ∑' z, Q z * ENNReal.ofReal (Fr (Yv z)) ^ 2 + 1 := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← PMF.tsum_coe Q, ← ENNReal.tsum_add]
    refine tsum_congr fun z => ?_
    rw [mul_left_comm, ← mul_add, pt _ (hF0 _), mul_add, mul_one]
  have hB : ENNReal.ofReal (1 / e1r ε) ≤ ∑' z, Q z * ENNReal.ofReal (Fr (Yv z)) := by
    simpa [hN1] using h1
  set A := ∑' z, Q z * ENNReal.ofReal ((Fr (Yv z) - 1) ^ 2)
  have hle : A + 2 * ENNReal.ofReal (1 / e1r ε) ≤
      ENNReal.ofReal (e1r ε) * Lsum ^ 2 + ENNReal.ofReal (e1r ε + 1) := by
    calc A + 2 * ENNReal.ofReal (1 / e1r ε) ≤ A + 2 * ∑' z, Q z * ENNReal.ofReal (Fr (Yv z)) := by gcongr
      _ = ∑' z, Q z * ENNReal.ofReal (Fr (Yv z)) ^ 2 + 1 := hQ
      _ ≤ ENNReal.ofReal (e1r ε) * (Lsum ^ 2 + 1) + 1 := by
          gcongr
          calc ∑' z, Q z * ENNReal.ofReal (Fr (Yv z)) ^ 2 ≤ ENNReal.ofReal (e1r ε) * ∫⁻ y, ENNReal.ofReal (Fr y) ^ 2 ∂N := h2
            _ = ENNReal.ofReal (e1r ε) * (∫⁻ y, ENNReal.ofReal ((Fr y - 1) ^ 2) ∂N + 1) := by rw [hN2]
            _ ≤ ENNReal.ofReal (e1r ε) * (Lsum ^ 2 + 1) := by gcongr
      _ = ENNReal.ofReal (e1r ε) * Lsum ^ 2 + ENNReal.ofReal (e1r ε + 1) := by
          rw [mul_add, mul_one, add_assoc, ENNReal.ofReal_add (by linarith) zero_le_one, ENNReal.ofReal_one]
  have h2e : 2 * ENNReal.ofReal (1 / e1r ε) = ENNReal.ofReal (2 / e1r ε) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [h2e] at hle
  have hA := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hle
  have hgap := e1_gap hε0 hε1
  have hpos : 2 / e1r ε ≤ e1r ε + 1 := by
    have : 2 / e1r ε ≤ 2 := div_le_self (by norm_num) he1
    linarith
  calc A ≤ ENNReal.ofReal (e1r ε) * Lsum ^ 2 + ENNReal.ofReal (e1r ε + 1) - ENNReal.ofReal (2 / e1r ε) := hA
    _ ≤ ENNReal.ofReal (e1r ε) * Lsum ^ 2 + (ENNReal.ofReal (e1r ε + 1) - ENNReal.ofReal (2 / e1r ε)) :=
        add_tsub_le_assoc
    _ = ENNReal.ofReal (e1r ε) * Lsum ^ 2 + ENNReal.ofReal (e1r ε + 1 - 2 / e1r ε) := by
        rw [ENNReal.ofReal_sub _ (by positivity)]
    _ ≤ ENNReal.ofReal (e1r ε) * Lsum ^ 2 + ENNReal.ofReal (6.1 * ε) := by
        gcongr

theorem minkN2 {T : Type} [MeasurableSpace T] (N : Measure T) (f a b : T → ℝ) (ha : Measurable a)
    (hb : Measurable b) (hf : ∀ y, |f y| ≤ |a y| + |b y|) :
    (∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂N) ^ (1 / 2 : ℝ) ≤
      (∫⁻ y, ENNReal.ofReal (a y ^ 2) ∂N) ^ (1 / 2 : ℝ) + (∫⁻ y, ENNReal.ofReal (b y ^ 2) ∂N) ^ (1 / 2 : ℝ) := by
  have hsq : ∀ x : ℝ, ENNReal.ofReal (x ^ 2) = ENNReal.ofReal |x| ^ (2 : ℝ) := fun x => by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) (by norm_num), Real.rpow_two, sq_abs]
  simp only [hsq]
  calc (∫⁻ y, ENNReal.ofReal |f y| ^ (2 : ℝ) ∂N) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ y, (ENNReal.ofReal |a y| + ENNReal.ofReal |b y|) ^ (2 : ℝ) ∂N) ^ (1 / 2 : ℝ) := by
        gcongr with y
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hf y)
    _ ≤ _ := ENNReal.lintegral_Lp_add_le (p := 2) (by fun_prop) (by fun_prop) (by norm_num)

theorem sq_of_rpow_half {g X : ℝ≥0∞} (h : g ^ (1 / 2 : ℝ) ≤ X) : g ≤ X ^ 2 := by
  have := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two] at this

theorem comp2 {Ω T : Type} [MeasurableSpace T] (Q : PMF Ω) (N : Measure T) (Yv : Ω → T)
    (Fp F Fm : T → ℝ) (hp : Measurable Fp) (hF : Measurable F) (hm : Measurable Fm)
    (hle : ∀ y, Fm y ≤ Fp y) (e : ℝ) (X : ℝ≥0∞) (Fd : T → ℝ≥0∞) (hd : ∀ y, Fd y = ENNReal.ofReal (Fp y - Fm y))
    (h2 : ∑' z, Q z * Fd (Yv z) ^ 2 ≤ ENNReal.ofReal e * ∫⁻ y, Fd y ^ 2 ∂N)
    (hD2 : (∫⁻ y, ENNReal.ofReal ((Fp y - F y) ^ 2) ∂N) ^ (1 / 2 : ℝ) ≤ X)
    (hD3 : (∫⁻ y, ENNReal.ofReal ((F y - Fm y) ^ 2) ∂N) ^ (1 / 2 : ℝ) ≤ X) :
    ∑' z, Q z * ENNReal.ofReal ((Fp (Yv z) - Fm (Yv z)) ^ 2) ≤ ENNReal.ofReal e * (2 * X) ^ 2 := by
  have e1 : ∀ y, Fd y ^ 2 = ENNReal.ofReal ((Fp y - Fm y) ^ 2) := fun y => by
    rw [hd, ← ENNReal.ofReal_pow (sub_nonneg.2 (hle y))]
  simp only [e1] at h2
  refine h2.trans ?_
  gcongr
  refine sq_of_rpow_half ((minkN2 N _ (fun y => Fp y - F y) (fun y => F y - Fm y) (hp.sub hF) (hF.sub hm)
    fun y => ?_).trans ?_)
  · calc |Fp y - Fm y| = |(Fp y - F y) + (F y - Fm y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  · rw [two_mul]; exact add_le_add hD2 hD3

theorem comp3 {Ω T : Type} [MeasurableSpace T] (Q : PMF Ω) (N : Measure T) [IsProbabilityMeasure N]
    (Yv : Ω → T) (Fp F : T → ℝ) (hp : Measurable Fp) (hF : Measurable F) (hp0 : ∀ y, 0 ≤ Fp y) (e : ℝ)
    (X Lsum : ℝ≥0∞)
    (h2 : ∑' z, Q z * ENNReal.ofReal (Fp (Yv z)) ^ 2 ≤ ENNReal.ofReal e * ∫⁻ y, ENNReal.ofReal (Fp y) ^ 2 ∂N)
    (hD2 : (∫⁻ y, ENNReal.ofReal ((Fp y - F y) ^ 2) ∂N) ^ (1 / 2 : ℝ) ≤ X)
    (hD1 : (∫⁻ y, ENNReal.ofReal ((F y - 1) ^ 2) ∂N) ^ (1 / 2 : ℝ) ≤ Lsum) (hsum : Lsum + X ≤ 1) :
    ∑' z, Q z * ENNReal.ofReal (Fp (Yv z) ^ 2) ≤ ENNReal.ofReal e * 4 := by
  have e1 : ∀ y, ENNReal.ofReal (Fp y) ^ 2 = ENNReal.ofReal (Fp y ^ 2) := fun y => by
    rw [← ENNReal.ofReal_pow (hp0 y)]
  simp only [e1] at h2
  refine h2.trans ?_
  gcongr
  have hA := minkN2 N Fp (fun y => (Fp y - F y) + (F y - 1)) (fun _ => 1) ((hp.sub hF).add (hF.sub_const 1))
    measurable_const fun y => by
      have h := abs_add_le ((Fp y - F y) + (F y - 1)) (1 : ℝ)
      rw [abs_one] at h ⊢
      calc |Fp y| = |((Fp y - F y) + (F y - 1)) + 1| := by ring_nf
        _ ≤ _ := h
  have hB := minkN2 N (fun y => (Fp y - F y) + (F y - 1)) (fun y => Fp y - F y) (fun y => F y - 1)
    (hp.sub hF) (hF.sub_const 1) fun y => abs_add_le _ _
  have h1 : (∫⁻ _y, ENNReal.ofReal ((1 : ℝ) ^ 2) ∂N) ^ (1 / 2 : ℝ) = 1 := by simp
  rw [h1] at hA
  have hC : (∫⁻ y, ENNReal.ofReal (((Fp y - F y) + (F y - 1)) ^ 2) ∂N) ^ (1 / 2 : ℝ) ≤ Lsum + X :=
    hB.trans (by rw [add_comm Lsum X]; exact add_le_add hD2 hD1)
  have : (∫⁻ y, ENNReal.ofReal (Fp y ^ 2) ∂N) ^ (1 / 2 : ℝ) ≤ 2 :=
    hA.trans ((add_le_add hC le_rfl).trans (by
      calc Lsum + X + 1 ≤ 1 + 1 := add_le_add hsum le_rfl
        _ = 2 := one_add_one_eq_two))
  have := sq_of_rpow_half this
  calc ∫⁻ y, ENNReal.ofReal (Fp y ^ 2) ∂N ≤ 2 ^ 2 := this
    _ = 4 := by norm_num

theorem sand_abs {L F Fp Fm l1 : ℝ} (hl1 : 1 ≤ l1) (hm0 : 0 ≤ Fm) (h1 : Fm ≤ F) (h2 : F ≤ Fp)
    (hup : L ≤ l1 * Fp) (hlo : Fm / l1 ≤ L) :
    |L - 1| ≤ |F - 1| + (Fp - Fm) + (l1 - 1) * Fp := by
  have hl0 : 0 < l1 := by linarith
  have hp0 : 0 ≤ Fp := by linarith
  rcases le_or_gt 1 L with hL | hL
  · rw [abs_of_nonneg (by linarith)]
    have : F - 1 ≤ |F - 1| := le_abs_self _
    nlinarith
  · rw [abs_of_neg (by linarith)]
    have hq : Fm / l1 ≥ Fm - (l1 - 1) * Fp := by
      rw [ge_iff_le, le_div_iff₀ hl0]
      have := mul_nonneg (sub_nonneg.2 hl1) (show 0 ≤ l1 * Fp - Fm by nlinarith)
      nlinarith
    have : 1 - F ≤ |F - 1| := by rw [abs_sub_comm]; exact le_abs_self _
    nlinarith

theorem l2bound {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω] (Q : PMF Ω)
    (Lv F Fp Fm : Ω → ℝ) (l1 : ℝ) (hl1 : 1 ≤ l1) (hm0 : ∀ z, 0 ≤ Fm z) (h1 : ∀ z, Fm z ≤ F z)
    (h2 : ∀ z, F z ≤ Fp z) (hup : ∀ z, Lv z ≤ l1 * Fp z) (hlo : ∀ z, Fm z / l1 ≤ Lv z) (c1 c2 c3 : ℝ≥0∞)
    (hc1 : ∑' z, Q z * ENNReal.ofReal ((F z - 1) ^ 2) ≤ c1)
    (hc2 : ∑' z, Q z * ENNReal.ofReal ((Fp z - Fm z) ^ 2) ≤ c2)
    (hc3 : ∑' z, Q z * ENNReal.ofReal (Fp z ^ 2) ≤ c3) :
    (∑' z, Q z * ENNReal.ofReal ((Lv z - 1) ^ 2)) ^ (1 / 2 : ℝ) ≤
      c1 ^ (1 / 2 : ℝ) + c2 ^ (1 / 2 : ℝ) + ENNReal.ofReal (l1 - 1) * c3 ^ (1 / 2 : ℝ) := by
  have hM := mink3 Q (fun z => Lv z - 1) (fun z => |F z - 1|) (fun z => Fp z - Fm z) (fun z => (l1 - 1) * Fp z)
    (fun z => abs_nonneg _) (fun z => by linarith [h1 z, h2 z])
    (fun z => mul_nonneg (by linarith) (by linarith [hm0 z, h1 z, h2 z]))
    (fun z => sand_abs hl1 (hm0 z) (h1 z) (h2 z) (hup z) (hlo z))
  refine hM.trans ?_
  have e1 : ∀ z, ENNReal.ofReal (|F z - 1| ^ 2) = ENNReal.ofReal ((F z - 1) ^ 2) := fun z => by rw [sq_abs]
  have e3 : ∑' z, Q z * ENNReal.ofReal (((l1 - 1) * Fp z) ^ 2) =
      ENNReal.ofReal ((l1 - 1) ^ 2) * ∑' z, Q z * ENNReal.ofReal (Fp z ^ 2) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]; ring
  simp only [e1, e3]
  gcongr
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
  gcongr

theorem psi_convex {α : ℝ} (hα : 1 ≤ α) : ConvexOn ℝ (Set.Ici 0) (Renyi.Psi α) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := (convexOn_rpow hα).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold Renyi.Psi
  have : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by linear_combination hab
  rw [this]
  nlinarith [h]

theorem psi_le_max {α lo hi L : ℝ} (hα : 1 ≤ α) (hlo : 0 ≤ lo) (h1 : lo ≤ L) (h2 : L ≤ hi) :
    Renyi.Psi α L ≤ max (Renyi.Psi α lo) (Renyi.Psi α hi) :=
  (psi_convex hα).le_max_of_mem_Icc (Set.mem_Ici.2 hlo) (Set.mem_Ici.2 (hlo.trans (h1.trans h2))) ⟨h1, h2⟩

end MomentMatching.Proof
end
