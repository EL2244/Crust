import Whiteout.Proof.Base.Entropy
import Whiteout.Proof.Base.Widths
import Whiteout.Proof.General.Reductions
/-! # Deferral from smoothing -/

section
open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Good
open Whiteout.Base.Good

theorem ncard_comp {α : Type} [Finite α] (e : α → α) (he : Function.Injective e) (E : α → Prop) :
    {x | E (e x)}.ncard ≤ {x | E x}.ncard :=
  Set.ncard_le_ncard_of_injOn e (fun _ hx => hx) he.injOn (Set.toFinite _)

end Whiteout.General.Good
end

section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace Whiteout.General.DeferSmooth
open AdaptiveHints.Proof
noncomputable def sc (g : ℕ) (s : ℝ) : ℝ := √(g : ℝ) * s / √((g + 1 : ℕ) : ℝ)

lemma sc_ge {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (hs : 0 ≤ s) : s / √2 ≤ sc g s := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have h1 : 0 < √((g + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  unfold sc
  rw [div_le_div_iff₀ (by positivity) h1]
  have : √((g + 1 : ℕ) : ℝ) ≤ √(g : ℝ) * √2 := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by push_cast; linarith)
  nlinarith

lemma phi1_mul {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (hs : 0 < s) (r R : ℝ) :
    phi1 s r * phi1 (√(g : ℝ) * s) (R - r) =
      phi1 (√((g + 1 : ℕ) : ℝ) * s) R * phi1 (sc g s) (r - R / ((g + 1 : ℕ) : ℝ)) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hg1 : (0 : ℝ) < ((g + 1 : ℕ) : ℝ) := by positivity
  have ha : 0 < √(g : ℝ) := Real.sqrt_pos.2 hg0
  have hb : 0 < √((g + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hg1
  have hπ : 0 < √(2 * Real.pi) := by positivity
  have e : rho s r * rho (√(g : ℝ) * s) (R - r) =
      rho (√((g + 1 : ℕ) : ℝ) * s) R * rho (sc g s) (r - R / ((g + 1 : ℕ) : ℝ)) := by
    unfold rho sc
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [mul_pow, div_pow, Real.sq_sqrt hg0.le, Real.sq_sqrt hg1.le]
    push_cast
    field_simp
    ring
  unfold phi1
  rw [div_mul_div_comm, div_mul_div_comm, e]
  congr 1
  unfold sc
  field_simp

lemma dpm_mul_le {α : ℝ} (hα : 1 ≤ α) {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (hs : α ≤ s / √2) (r R : ℤ) :
    dpm s 0 r * dpm (√(g : ℝ) * s) 0 (R - r) ≤ ((1 + delta α) / (1 - delta α)) ^ 2 *
      (dpm (√((g + 1 : ℕ) : ℝ) * s) 0 R * dpm (sc g s) ((R : ℝ) / ((g + 1 : ℕ) : ℝ)) r) := by
  have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hs0 : 0 < s := by
    by_contra h
    have : s / √2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
    linarith
  have h1 : α ≤ s := hs.trans (div_le_self hs0.le h2)
  have hm : ∀ k : ℕ, 1 ≤ k → α ≤ √(k : ℝ) * s := fun k hk =>
    h1.trans (le_mul_of_one_le_left hs0.le (Real.one_le_sqrt.2 (by exact_mod_cast hk)))
  have a := (dpm_mem hα h1 0 r).2
  have b := (dpm_mem hα (hm g hg) 0 (R - r)).2
  have c := (dpm_mem hα (hm (g + 1) (by omega)) 0 R).1
  have d := (dpm_mem hα (hs.trans (sc_ge hg hs0.le)) ((R : ℝ) / ((g + 1 : ℕ) : ℝ)) r).1
  have hp := one_add_delta_pos α
  have hq := one_sub_delta_pos hα
  have key := phi1_mul hg hs0 r R
  simp only [sub_zero] at a b c
  rw [Int.cast_sub] at b
  rw [inv_mul_le_iff₀ hp] at c d
  have pc : 0 ≤ phi1 (√((g + 1 : ℕ) : ℝ) * s) R := by
    unfold phi1; have := rho_pos (√((g + 1 : ℕ) : ℝ) * s) R; positivity
  have pa : 0 ≤ phi1 s r := by unfold phi1; have := rho_pos s r; positivity
  have pd : 0 ≤ phi1 (sc g s) (r - R / ((g + 1 : ℕ) : ℝ)) := by
    have := (Real.sqrt_nonneg 2); have h3 : 0 ≤ sc g s := by unfold sc; positivity
    unfold phi1; have := rho_pos (sc g s) (r - R / ((g + 1 : ℕ) : ℝ)); positivity
  calc _ ≤ ((1 - delta α)⁻¹ * phi1 s r) * ((1 - delta α)⁻¹ * phi1 (√(g : ℝ) * s) (R - r)) :=
        mul_le_mul a b (dpm_nonneg _ _ _) (by positivity)
    _ = (1 - delta α)⁻¹ ^ 2 * (phi1 s r * phi1 (√(g : ℝ) * s) (R - r)) := by ring
    _ ≤ (1 - delta α)⁻¹ ^ 2 * (((1 + delta α) * dpm (√((g + 1 : ℕ) : ℝ) * s) 0 R) *
          ((1 + delta α) * dpm (sc g s) ((R : ℝ) / ((g + 1 : ℕ) : ℝ)) r)) := by
        rw [key]
        exact mul_le_mul_of_nonneg_left (mul_le_mul c d pd (pc.trans c)) (by positivity)
    _ = _ := by field_simp

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma D_mul_le {α : ℝ} (hα : 1 ≤ α) {g : ℕ} (hg : 1 ≤ g) {s : ι → ℝ} (hs : ∀ i, α ≤ s i / √2)
    (r R : ι → ℤ) :
    D s 0 {r} * D (fun i => √(g : ℝ) * s i) 0 {R - r} ≤
      ENNReal.ofReal (Real.exp (2 * r0 α (Fintype.card ι))) *
        (D (fun i => √((g + 1 : ℕ) : ℝ) * s i) 0 {R} *
          D (fun i => sc g (s i)) (fun i => (R i : ℝ) / ((g + 1 : ℕ) : ℝ)) {r}) := by
  simp only [D_singleton]
  rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => dpm_nonneg _ _ _),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => dpm_nonneg _ _ _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.exp (2 * r0 α (Fintype.card ι)) = ∏ _i : ι, ((1 + delta α) / (1 - delta α)) ^ 2 := by
    rw [two_mul, Real.exp_add, exp_r0 hα, Finset.prod_const, Finset.card_univ, ← div_pow, ← pow_mul,
      ← pow_add, two_mul]
  rw [e, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (dpm_nonneg _ _ _) (dpm_nonneg _ _ _))
    fun i _ => dpm_mul_le hα hg (hs i) (r i) (R i)

end

noncomputable def cD (α ε : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2 * r0 α m)) * ENNReal.ofReal ((1 + ε) / (1 - ε))

variable {τ : Ty}

theorem defer_of_smoothAt (P : Par τ) (sb : τ.Kc → τ.κ → ℝ)
    (hD : ∀ kc g, 1 ≤ g → (P.Dm kc g).toMeasure = D (fun i => √(g : ℝ) * sb kc i) 0)
    {T : Type} {s' : T → τ.κ → ℝ} {ε α : ℝ} (hL : SmoothAt P.Abar s' ε) (hα : 1 ≤ α)
    (h : ∀ kc m, P.allowed kc m → 1 < m - P.f →
      (∃ t, ∀ i, s' t i ≤ sb kc i / √2) ∧ ∀ i, α ≤ sb kc i / √2) :
    Defer P (cD α ε (Fintype.card τ.κ)) := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 * r0 α (Fintype.card τ.κ))) := by
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_exp (by have := r0_nonneg hα (Fintype.card τ.κ); linarith)
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + ε) / (1 - ε)) := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ (by linarith [hL.lt_one])]
    linarith [hL.nonneg]
  have hs2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hpt : ∀ kc g, 1 ≤ g → ∀ x, P.Dm kc g x = D (fun i => √(g : ℝ) * sb kc i) 0 {x} :=
    fun kc g hg x => by rw [← hD kc g hg, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have e1 : ∀ kc, (fun i => √((1 : ℕ) : ℝ) * sb kc i) = sb kc := fun kc => by funext i; simp
  have hpos : ∀ kc, (∀ i, α ≤ sb kc i / √2) → ∀ i, 0 ≤ sb kc i := fun kc hα' i => by
    by_contra hn
    have : sb kc i / √2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_le.1 hn).le (by positivity)
    linarith [hα' i]
  refine ⟨one_le_mul h1 h2, fun kc m ha hm w => ?_, fun kc m g ha hg hgm w R => ?_⟩
  · obtain ⟨⟨t, ht⟩, hα'⟩ := h kc m ha hm
    have hp := Base.Good.point_mass hL t (sb := sb kc)
      (fun i => (ht i).trans (div_le_self (hpos kc hα' i) hs2)) 0 w
    rw [← e1 kc, ← hD kc 1 le_rfl,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet] at hp
    refine hp.trans ?_
    rw [div_eq_mul_inv, cD]
    exact mul_le_mul_left (le_mul_of_one_le_left zero_le h1) _
  · obtain ⟨⟨t, ht⟩, hα'⟩ := h kc m ha (by omega)
    set u : τ.κ → ℝ := fun i => (R i : ℝ) / ((g + 1 : ℕ) : ℝ)
    set s2 : τ.κ → ℝ := fun i => sc g (sb kc i)
    have hp := Base.Good.point_mass hL t (sb := s2)
      (fun i => (ht i).trans (sc_ge hg (hpos kc hα' i))) u w
    set K := ENNReal.ofReal (Real.exp (2 * r0 α (Fintype.card τ.κ)))
    calc ∑' r, (if P.Abar r = w then P.Dm kc 1 r * P.Dm kc g (R - r) else 0)
        ≤ ∑' r, (K * P.Dm kc (g + 1) R) * Set.indicator {z | P.Abar z = w} (fun r => D s2 u {r}) r := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          by_cases hr : P.Abar r = w
          · rw [if_pos hr, Set.indicator_of_mem (by exact hr), hpt kc 1 le_rfl, hpt kc g hg,
              hpt kc (g + 1) (by omega), e1, mul_assoc]
            exact D_mul_le hα hg hα' r R
          · rw [if_neg hr]; exact zero_le
      _ = (K * P.Dm kc (g + 1) R) * D s2 u {z | P.Abar z = w} := by
          rw [ENNReal.tsum_mul_left,
            Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
      _ ≤ (K * P.Dm kc (g + 1) R) * (ENNReal.ofReal ((1 + ε) / (1 - ε)) / Fintype.card τ.G) :=
          mul_le_mul_right hp _
      _ = _ := by rw [cD, div_eq_mul_inv]; ring

theorem cD_le : cD 3 (1 / 2 ^ 240) 2816 ≤ ENNReal.ofReal (Real.exp (1 / 2 ^ 238)) := by
  have h1 := Base.Good.r0_three_le'
  have hε : (1 / 2 ^ 240 : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ^ 2 ≤ 2 ^ 240 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith
  have h2 := Base.Good.log_ratio_le (ε := 1 / 2 ^ 240) (by positivity) hε
  have hr : (0 : ℝ) < (1 + 1 / 2 ^ 240) / (1 - 1 / 2 ^ 240) := div_pos (by positivity) (by linarith)
  rw [cD, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_log hr, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e1 : (1 / 2 ^ 240 : ℝ) = 4 * (1 / 2 ^ 242) := by
    rw [show (242 : ℕ) = 240 + 2 from rfl, pow_add]; field_simp; norm_num
  have e2 : (1 / 2 ^ 238 : ℝ) = 16 * (1 / 2 ^ 242) := by
    rw [show (242 : ℕ) = 238 + 4 from rfl, pow_add]; field_simp; norm_num
  have hp : (0 : ℝ) < 1 / 2 ^ 242 := by positivity
  generalize Real.log ((1 + 1 / 2 ^ 240) / (1 - 1 / 2 ^ 240)) = x at *
  rw [e1] at h2
  rw [e2]
  linarith

theorem cD_pow_le {n : ℕ} (hn : n ≤ 2 ^ 207) :
    cD 3 (1 / 2 ^ 240) 2816 ^ n ≤ ENNReal.ofReal (Real.exp (1 / 2 ^ 31)) := by
  refine (pow_le_pow_left' cD_le n).trans ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hn' : (n : ℝ) ≤ 2 ^ 207 := by exact_mod_cast hn
  have e : (2 : ℝ) ^ 207 * (1 / 2 ^ 238) = 1 / 2 ^ 31 := by
    rw [show (238 : ℕ) = 207 + 31 from rfl, pow_add]; field_simp
  rw [← e]
  exact mul_le_mul_of_nonneg_right hn' (by positivity)

theorem three_le {s : ℝ} (h : 100 ≤ s) : 3 ≤ s / √2 := by
  have h2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [le_div_iff₀ (by positivity)]; linarith

end Whiteout.General.DeferSmooth
end
