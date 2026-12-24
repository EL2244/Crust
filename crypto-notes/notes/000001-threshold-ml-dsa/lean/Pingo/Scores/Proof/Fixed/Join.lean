import Pingo.Scores.Proof.Fixed.Plan
import Pingo.Scores.Proof.Meets
import Pingo.Squares.Main
import Common.Tools.Renyi

/-! # Lemma F from its parts -/
noncomputable section
namespace Pingo.Scores.Fixed
open MeasureTheory Finset Classical Real JointTest JointTest.Proof Pingo.Coin Pingo.Relation
open Pingo.Scores.Proof
open Common
open scoped ENNReal Matrix

section Mixtures
variable {X β : Type} [MeasurableSpace X] {a : ℝ}

theorem rpow_lintegral_le (ha : 1 < a) (ν : Measure X) [IsProbabilityMeasure ν] {f : X → ℝ≥0∞} (hf : Measurable f)
    (top : ∀ x, f x ≠ ⊤) : (∫⁻ x, f x ∂ν) ^ (1 - a) ≤ ∫⁻ x, f x ^ (1 - a) ∂ν := by
  have a0 : 0 < a := by linarith
  have a1 : 0 < a - 1 := by linarith
  by_cases t : ∫⁻ x, f x ^ (1 - a) ∂ν = ⊤
  · rw [t]; exact le_top
  have nz : ∀ᵐ x ∂ν, f x ≠ 0 := (ae_lt_top (hf.pow_const _) t).mono fun x hx z => by
    rw [z, ENNReal.zero_rpow_of_neg (by linarith)] at hx; exact hx.false
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.conjExponent ha)
    (f := fun x => f x ^ ((1 - a) / a)) (g := fun x => f x ^ ((a - 1) / a)) (hf.pow_const _).aemeasurable (hf.pow_const _).aemeasurable
  rw [lintegral_congr_ae (g := fun _ => 1) (nz.mono fun x hx => by
    rw [Pi.mul_apply, ← ENNReal.rpow_add _ _ hx (top x), ← add_div, sub_add_sub_cancel, sub_self, zero_div, ENNReal.rpow_zero]),
    lintegral_const, measure_univ, mul_one] at h
  simp only [← ENNReal.rpow_mul, Real.conjExponent, div_mul_cancel₀ _ a0.ne', one_div_div,
    show (a - 1) / a * (a / (a - 1)) = 1 by field_simp, ENNReal.rpow_one] at h
  have k := ENNReal.rpow_le_rpow h a0.le
  rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ a0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel a0.ne',
    ENNReal.rpow_one, div_mul_cancel₀ _ a0.ne'] at k
  rw [← neg_sub, ENNReal.rpow_neg, neg_sub]
  by_cases z : (∫⁻ x, f x ∂ν) ^ (a - 1) = ⊤
  · rw [z]; simp
  · rw [← mul_one (_)⁻¹]
    refine (mul_le_mul_right k _).trans ?_
    rw [mul_left_comm]; exact mul_le_of_le_one_right' (ENNReal.inv_mul_le_one _)

theorem renyi_mix [Inhabited β] [Countable β] (ha : 1 < a) (p : PMF β) (ν : Measure X) [IsProbabilityMeasure ν] {k : X → PMF β}
    (hk : ∀ b, Measurable fun x => k x b) {r : ℝ≥0∞} (h : ∀ᵐ x ∂ν, renyi a p (k x) ≤ r) : renyi a p (mix ν k) ≤ r := by
  refine le_trans ?_ ((lintegral_mono_ae h).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
  simp only [renyi_eq_sum]
  rw [lintegral_tsum fun b => (((hk b).pow_const _).const_mul _).aemeasurable]
  refine ENNReal.tsum_le_tsum fun b => ?_
  rw [lintegral_const_mul _ ((hk b).pow_const _), mix_apply _ hk]
  exact mul_le_mul_right (rpow_lintegral_le ha ν (hk b) fun _ => PMF.apply_ne_top _ _) _

theorem renyi_le_of_ratio (ha : 1 < a) (p : PMF β) {q q' : PMF β} {k : ℝ≥0∞} (k0 : k ≠ 0) (kt : k ≠ ⊤) (h : RatioLe k q q') :
    renyi a p q' ≤ k ^ (a - 1) * renyi a p q := by
  rw [renyi, renyi, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have a1 : 0 < a - 1 := by linarith
  have e := ENNReal.rpow_le_rpow (h x) a1.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ a1.le] at e
  have n0 : k ^ (a - 1) ≠ 0 := by simp [k0, kt]
  have nt := ENNReal.rpow_ne_top_of_nonneg a1.le kt
  rw [← ENNReal.mul_div_mul_left _ _ n0 nt, mul_div_assoc]
  exact mul_le_mul_right (ENNReal.div_le_div_left e _) _

theorem mean_lintegral_le {S : Type} (p : PMF S) (ν : S → Measure X) {μ : Measure X} {k : ℝ≥0∞}
    (h : ∀ t, MeasurableSet t → mean p (fun s => ν s t) ≤ k * μ t) (f : X → ℝ≥0∞) :
    mean p (fun s => ∫⁻ x, f x ∂ν s) ≤ k * ∫⁻ x, f x ∂μ := by
  have le : (Measure.sum fun s => p s • ν s) ≤ k • μ := Measure.le_iff.2 fun t ht => by
    rw [Measure.sum_apply _ ht]; exact h t ht
  have := lintegral_mono' (f := f) le le_rfl
  rwa [lintegral_sum_measure, lintegral_smul_measure, funext fun s => lintegral_smul_measure (p s) f] at this
end Mixtures

theorem two_rpow_le_of {x y : ℝ} (n k : ℕ) (hn : n ≠ 0) (hy : 0 ≤ y) (e : x * n = -k) (h : (2 ^ k)⁻¹ ≤ y ^ n) :
    (2 : ℝ) ^ (-81.6 + x) ≤ 2 ^ (-81.6 : ℝ) * y := by
  rw [rpow_add two_pos]
  refine mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ hn hy ?_) (by positivity)
  rwa [← rpow_natCast ((2 : ℝ) ^ x), ← rpow_mul zero_le_two, e, rpow_neg zero_le_two, rpow_natCast]

theorem total_price : ENNReal.ofReal (1 + 2 ^ (-86.7 : ℝ)) ^ (16384 - 1 : ℝ) *
    (.ofReal (exp (16383 * ((2 ^ (-81.72 : ℝ) + 2 ^ (-87.7 : ℝ)) / (1 - 2⁻¹ ^ 9)))) * .ofReal (exp (16383 * 2 ^ (-86.5 : ℝ)))) ≤
    .ofReal (exp (16383 * 2 ^ (-81.6 : ℝ))) := by
  have a := two_rpow_le_of (x := -0.12) (y := 0.9203) 25 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := two_rpow_le_of (x := -6.1) (y := 0.01459) 10 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := two_rpow_le_of (x := -5.1) (y := 0.02917) 10 51 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := two_rpow_le_of (x := -4.9) (y := 0.0335) 10 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (-81.6 + -0.12 : ℝ) = -81.72 by norm_num] at a
  rw [show (-81.6 + -6.1 : ℝ) = -87.7 by norm_num] at b
  rw [show (-81.6 + -5.1 : ℝ) = -86.7 by norm_num] at c
  rw [show (-81.6 + -4.9 : ℝ) = -86.5 by norm_num] at d
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity)
    ((add_comm _ _).trans_le (add_one_le_exp _)) (by norm_num)) (by positivity)).trans ?_)
  rw [← exp_mul, ← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have p : (0 : ℝ) < 2 ^ (-81.6 : ℝ) := by positivity
  have : (2 ^ (-81.72 : ℝ) + 2 ^ (-87.7 : ℝ)) / (1 - 2⁻¹ ^ 9 : ℝ) ≤ 2 ^ (-81.6 : ℝ) * 0.9368 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  nlinarith

theorem centre_price : ((2 : ℝ) ^ (-46.9 : ℝ)) ^ 2 ≤ 2⁻¹ ^ 80 ∧ 64 * ((2 : ℝ) ^ (-46.9 : ℝ)) ^ 2 + 2⁻¹ ^ 92 ≤ 2 ^ (-87.7 : ℝ) := by
  have e : ((2 : ℝ) ^ (-46.9 : ℝ)) ^ 2 = 2 ^ (-93.8 : ℝ) := by rw [← rpow_natCast, ← rpow_mul zero_le_two]; norm_num
  have a : (2 : ℝ) ^ (-87.7 : ℝ) = 2 ^ (-93.8 : ℝ) * (2 ^ (0.1 : ℝ) * 2 ^ (6 : ℕ)) := by
    rw [← rpow_natCast, ← rpow_add two_pos, ← rpow_add two_pos]; norm_num
  have b : (1.07 : ℝ) ≤ 2 ^ (0.1 : ℝ) := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by
    rw [← rpow_natCast ((2 : ℝ) ^ (0.1 : ℝ)), ← rpow_mul zero_le_two]; norm_num)
  have c : (2⁻¹ : ℝ) ^ 94 ≤ 2 ^ (-93.8 : ℝ) := by
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [e, a, show (2⁻¹ : ℝ) ^ 92 = 4 * 2⁻¹ ^ 94 by norm_num]
  exact ⟨Glaze.Proof.two_rpow_le 80 (by norm_num), by nlinarith [pow_pos (show (0 : ℝ) < 2⁻¹ by norm_num) 94]⟩

theorem priced_of (hN : NoncePrice) (hS : ScorePrice) : Priced := by
  intro d m W _ I P s M μ _ ok R c sh hn meets hc
  have a1 : (1 : ℝ) < 16384 := by norm_num
  have h1 : (1 / 2 ^ 110 : ℝ) < 1 := by norm_num
  let K (g : Glaze.Vec (m + 1)) : PMF ((Fin d → ℤ) × ℤ) := do
    let y ← nonceLaw I P g
    pure (y, ← (c y).elim (pure 0) fun c => scoreLaw ((atChallenge P c).padded g))
  have mK : ∀ z, Measurable fun g => K g z := fun z => by
    have e : ∀ g, K g z = nonceLaw I P g z.1 * ((c z.1).elim (pure 0) fun c => scoreLaw ((atChallenge P c).padded g) : PMF ℤ) z.2 :=
      fun g => pair_apply _ _ _ _
    simp only [e]
    refine (measurable_nonceLaw hn sh.smooth h1 _).mul ?_
    cases c z.1 with
    | none => exact measurable_const
    | some c' => exact (measurable_scoreLaw _).comp (measurable_padded _)
  haveI := meets.latent.1
  have ratio : RatioLe (.ofReal (1 + 2 ^ (-86.7 : ℝ))) (R.law.bind fun x => mix (R.behind x) K) (exactShows I P μ c) := fun z => by
    rw [PMF.bind_apply, exactShows, mix_apply _ mK]
    simp only [mix_apply _ mK]
    exact mean_lintegral_le _ _ meets.latent.2 _
  refine (renyi_le_of_ratio a1 _ (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top ratio).trans
    ((mul_le_mul_right (renyi_bind_right a1 _ fun x hx => renyi_mix a1 _ _ mK ?_) _).trans total_price)
  filter_upwards [meets.centre x hx, meets.units x hx] with g g1 g2
  refine (renyi_bind_le_mul a1 _ _ fun y _ => (renyi_bind_left a1 _ _ _).trans ?_).trans (mul_le_mul_left
    ((hN _ _ _ I P s M g _ _ _ _ _ sh (by positivity) (Glaze.Proof.two_rpow_le 80 (by norm_num)) centre_price.1 meets.base
      fun n hn => ⟨meets.keeps x hx n hn, g1 n hn⟩).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
        rw [add_assoc]; gcongr; exact centre_price.2)))) _)
  cases e : c y with
  | none => exact (renyi_self a1 _).trans_le (ENNReal.one_le_ofReal.2 (one_le_exp (by positivity)))
  | some c' => exact hS _ _ (g2 c' (hc y c' e))

/-! ## The printed programs -/

theorem share_ge (A : Mat) : 1 - 2 ^ (-12.4 : ℝ) ≤ (images A).share * #(images A).good := by
  have c : #(images A).good = (q - 1) ^ 1536 :=
    (card_avoid _ _ _ (mem_good A)).trans (congrArg₂ Nat.pow (by rw [Nat.card_zmod]) (by norm_num))
  have a : (1536 / 8380417 : ℝ) ≤ 2 ^ (-12.4 : ℝ) := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) (by
    rw [← rpow_natCast ((2 : ℝ) ^ (-12.4 : ℝ)), ← rpow_mul zero_le_two, show (-12.4 * (5 : ℕ) : ℝ) = -(62 : ℕ) by norm_num,
      rpow_neg zero_le_two, rpow_natCast]; norm_num)
  have b := one_add_mul_le_pow (a := -(1 / 8380417 : ℝ)) (by norm_num) 1536
  rw [c, show (images A).share = (q : ℝ)⁻¹ ^ 1536 from rfl, Nat.cast_pow, ← mul_pow,
    show (q : ℝ)⁻¹ * (q - 1 : ℕ) = 1 + -(1 / 8380417) by norm_num [q]]
  refine le_trans ?_ b
  push_cast; linarith

theorem both_le : ENNReal.ofReal (1 + 2 ^ (-86.8 : ℝ)) * .ofReal (1 + 2⁻¹ ^ 93) ≤ .ofReal (1 + 2 ^ (-86.7 : ℝ)) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : (2 : ℝ) ^ (-86.7 : ℝ) = 2 ^ (-86.8 : ℝ) * 2 ^ (0.1 : ℝ) := by rw [← rpow_add two_pos]; norm_num
  have b : (1.05 : ℝ) ≤ 2 ^ (0.1 : ℝ) := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by
    rw [← rpow_natCast ((2 : ℝ) ^ (0.1 : ℝ)), ← rpow_mul zero_le_two]; norm_num)
  have c : (2⁻¹ : ℝ) ^ 87 ≤ 2 ^ (-86.8 : ℝ) := by
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have d : (2 : ℝ) ^ (-86.8 : ℝ) ≤ 2⁻¹ ^ 86 := Glaze.Proof.two_rpow_le 86 (by norm_num)
  have e : (2⁻¹ : ℝ) ^ 93 = 2⁻¹ ^ 87 / 64 := by norm_num
  have f : (2⁻¹ : ℝ) ^ 86 ≤ 1 := by norm_num
  rw [a, e]; nlinarith [pow_pos (show (0 : ℝ) < 2⁻¹ by norm_num) 87]

theorem latent_near (hT : TurnPart) {T : Squares.Vectors} (hs : ∑ t, T.square t ≤ 2 ^ 20 * 2 ^ 56) {h : Fin 257 → ℤ} {x : ℤ}
    {a : Glaze.Vec 257} {ϱ : ℝ} (ha : ‖a‖ = 1 ∧ ‖at80 h - a‖ ≤ 2⁻¹ ^ 72) (hϱ : 0 ≤ ϱ ∧ ϱ ≤ 24.02 ∧ |(x : ℝ) / 2 ^ 112 - ϱ| ≤ 2⁻¹ ^ 111) :
    ‖at80 (fun t => x * T.turned h t / 2 ^ 112) - ϱ • T.turn a‖ ≤ 2⁻¹ ^ 63 ∧ ‖ϱ • T.turn a‖ ≤ 24.02 := by
  refine ⟨?_, by rw [norm_smul, LinearIsometryEquiv.norm_map, ha.1, mul_one, Real.norm_of_nonneg hϱ.1]; exact hϱ.2.1⟩
  have f := (Squares.floor_vec (fun t => x * T.turned h t) 112).trans Squares.root257
  have e : real (fun t => x * T.turned h t) = (x : ℝ) • real (T.turned h) := by ext t; simp [Relation.real]
  have t1 : ‖at80 (T.turned h) - T.turn a‖ ≤ 3100 * 2⁻¹ ^ 80 + 2⁻¹ ^ 72 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (T.turn (at80 h)) _).trans (add_le_add ?_ ?_)
    · rw [at80, at80, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), inv_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (hT T h hs) (by positivity)
    · rw [← map_sub, LinearIsometryEquiv.norm_map]; exact ha.2
  set ρ : ℝ := x / 2 ^ 112
  have split : at80 (fun t => x * T.turned h t / 2 ^ 112) - ϱ • T.turn a =
      (2 ^ 80 : ℝ)⁻¹ • (real (fun t => x * T.turned h t / 2 ^ 112) - (2 ^ 112 : ℝ)⁻¹ • real fun t => x * T.turned h t) +
        (ρ • (at80 (T.turned h) - T.turn a) + (ρ - ϱ) • T.turn a) := by
    rw [e, at80, at80]; simp only [ρ, div_eq_inv_mul]; module
  have r := abs_le.1 hϱ.2.2
  have r1 : |ρ| ≤ 24.03 := abs_le.2 ⟨by linarith [hϱ.1, show (2⁻¹ : ℝ) ^ 111 ≤ 1 by norm_num],
    by linarith [hϱ.2.1, show (2⁻¹ : ℝ) ^ 111 ≤ 0.01 by norm_num]⟩
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, LinearIsometryEquiv.norm_map, ha.1, mul_one, Real.norm_of_nonneg (by positivity),
    Real.norm_eq_abs, Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left f (by positivity)) (add_le_add (mul_le_mul r1 t1 (norm_nonneg _) (by norm_num))
    hϱ.2.2)).trans (by norm_num)

theorem programsMeet_of (hD : DirectionPart) (hR : RadiusPart) (hT : TurnPart) (hK : KeepPart) (hB : BasePart) (hC : CentrePart)
    (hU : UnitsPart)
    (hS : ∀ r ∈ rows, renyi 16384 (sampled r) (gaussVec (devs r)) ≤ .ofReal (exp (16383 * 2 ^ (-81.72 : ℝ)))) : ProgramsMeet := by
  intro r hr D tw vec A x w D0 turns even shape
  obtain ⟨dir, d1, d2, d3⟩ := hD
  choose rad r1 r2 r3 using hR
  obtain ⟨M, m1, m2, m3⟩ := hC r hr D x D0 shape
  obtain ⟨v1, v2⟩ := variances_ge hr
  have pass : x.Passes r := shape.2
  have z := honest_zero hr even pass
  haveI := Glaze.sphereLaw_prob (n := 257) (by norm_num)
  let l (u : ℤ) := shell (rank u (tw.shift w))
  let g (s : ℤ × (Fin 257 → ℤ) × ℤ) (t : Fin 257) : ℤ := s.2.2 * (vec w).turned s.2.1 t / 2 ^ 112
  let c (s : ℤ × (Fin 257 → ℤ) × ℤ) := centreOf r D (scaledRest D x) x.kappa (g s)
  let R : Routine (11 * 256) 256 :=
    { State := ℤ × (Fin 257 → ℤ) × ℤ
      law := do let h ← hatLaw; let u ← shift; pure (u, h, ← radiusProgram (l u))
      behind s := ((dir s.2.1).prod (rad (l s.1) (shell_lt _) s.2.2)).map (latentOf (tw.turn w))
      base := sampled r
      centre s n i := c s n i / 2 ^ 64
      keep s n i := keepOf (c s n i)
      units s v := unitsOf r x.kappa (fun k => round (v k)) (g s) }
  have ml := measurable_latentOf (tw.turn w)
  have near : ∀ s ∈ R.law.support, ∀ᵐ y ∂((dir s.2.1).prod (rad (l s.1) (shell_lt _) s.2.2)),
      ‖at80 (g s) - latentOf (tw.turn w) y‖ ≤ 2⁻¹ ^ 63 ∧ ‖latentOf (tw.turn w) y‖ ≤ 24.02 := fun s hs => by
    obtain ⟨h, hh, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
    obtain ⟨u, -, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
    obtain ⟨y, hy, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hs
    haveI := r1 (l u) (shell_lt _) y
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (d3 h hh),
      measurePreserving_snd.quasiMeasurePreserving.ae (r3 (l u) (shell_lt _) y hy)] with p p1 p2
    rw [(turns w).1]; exact latent_near hT (turns w).2.2 p1 p2
  have near' : ∀ s ∈ R.law.support, ∀ᵐ y ∂(R.behind s), ‖at80 (g s) - y‖ ≤ 2⁻¹ ^ 63 ∧ ‖y‖ ≤ 24.02 := fun s hs =>
    (ae_map_iff (p := fun y => ‖at80 (g s) - y‖ ≤ 2⁻¹ ^ 63 ∧ ‖y‖ ≤ 24.02) ml.aemeasurable
      ((measurableSet_le (measurable_const.sub measurable_id).norm measurable_const).inter
        (measurableSet_le measurable_norm measurable_const))).2 (near s hs)
  refine ⟨R, M, ⟨le_rfl, fun i => Real.le_sqrt_of_sq_le (by split_ifs <;> linarith), rfl, m1, m2, z.2.2, share_ge A⟩,
    ⟨⟨fun s => ?_, fun t ht => ?_⟩, hS r hr, fun s _ n _ i => hK _,
      fun s hs => (near' s hs).mono fun y hy n hn => m3 _ y n hy.1 hy.2 ((hB r hr).2 n hn),
      fun s hs => (near' s hs).mono fun y hy v ⟨c', fit, e⟩ => ?_⟩, fun rule => ext_mean fun φ => ?_⟩
  · haveI := r1 (l s.1) (shell_lt _) s.2.2
    exact (Measure.isProbabilityMeasure_map_iff ml.aemeasurable).2 inferInstance
  · have mi : Measurable fun y => t.indicator (1 : Glaze.Vec 257 → ℝ≥0∞) (latentOf (tw.turn w) y) :=
      (measurable_one.indicator ht).comp ml
    rw [← lintegral_indicator_one ht, lintegral_latent' _ _ (measurable_one.indicator ht), ← mean_mul]
    simp only [R, mean_bind', mean_pure']
    rw [mean_comm]
    refine mean_mono _ fun u _ => ?_
    haveI := r1 (l u) (shell_lt _)
    haveI : IsProbabilityMeasure (radiusLaw (l u)) := within'_prob _ (shell_lt _)
    refine le_trans ?_ (mul_le_mul_left both_le _)
    rw [mul_assoc, ← lintegral_const_mul _ mi.lintegral_prod_right']
    refine le_trans (mean_mono _ fun h _ => ?_) (mean_lintegral_le _ _ d2 _)
    simp only [← lintegral_indicator_one ht, lintegral_map (measurable_one.indicator ht) ml, lintegral_prod_symm _ mi.aemeasurable]
    rw [lintegral_const_mul _ mi.lintegral_prod_right', lintegral_lintegral_swap mi.aemeasurable]
    exact mean_lintegral_le _ _ (r2 (l u) (shell_lt _)) _
  · subst e
    have := hU r hr x c' (g s) y pass fit hy.1 hy.2
    simp only [R, realChallenge, round_intCast]
    exact this
  · simp only [drawnBy, programs, Routine.shows, R, mean_bind', mean_pure', mean_const]
    refine mean_congr _ fun h _ => mean_congr _ fun u _ => mean_congr _ fun y _ => mean_congr _ fun n _ => ?_
    cases rule n with
    | none => rfl
    | some c' => simp only [Option.elim, Option.map, mean_map', realChallenge, round_intCast]; rfl

theorem drawnBy_exact {r : Row} {tw : Twists} {A : Mat} {x : Part} (h : Honest (images A) (1 / 2 ^ 110) (x.party r 0)) (w : tw.W)
    (c : Nonce → Option Challenge) : drawnBy (exact r tw) A x w c =
      exactShows (images A) (x.party r 0) (latent' 257 (tw.turn w) (tw.shift w)) fun y => (c y).map realChallenge := by
  haveI := (latentFloor.2 (tw.turn w) (tw.shift w)).1
  have mn := measurable_nonceLaw h.2.1 h.2.2 (by norm_num)
  let k (y : Nonce) (g : Glaze.Vec 257) : PMF ℤ :=
    ((c y).map realChallenge).elim (pure 0) fun c => scoreLaw ((atChallenge (x.party r 0) c).padded g)
  have mk : ∀ y n, Measurable fun g => k y g n := fun y n => by
    simp only [k]
    cases c y with
    | none => exact measurable_const
    | some c' => exact (measurable_scoreLaw _).comp (measurable_padded _)
  refine ext_mean fun φ => ?_
  have mm : ∀ y, Measurable fun g => mean (k y g) fun n => φ (y, n) := fun y =>
    measurable_mean (mk y) (φ := fun _ n => φ (y, n)) fun _ => measurable_const
  have mK : ∀ z, Measurable fun g => (do let y ← nonceLaw (images A) (x.party r 0) g; pure (y, ← k y g) : PMF _) z := fun z => by
    simp only [show ∀ g, (do let y ← nonceLaw (images A) (x.party r 0) g; pure (y, ← k y g) : PMF _) z =
      nonceLaw (images A) (x.party r 0) g z.1 * k z.1 g z.2 from fun g => pair_apply _ _ _ _]
    exact (mn _).mul (mk _ _)
  refine Eq.trans ?_ (mean_mix _ mK φ).symm
  simp only [drawnBy, mean_bind', mean_pure']
  refine mean_commit r tw A x w (measurable_mean mn (φ := fun g y => mean (k y g) fun n => φ (y, n)) mm) _ fun μ _ => ?_
  have ml := measurable_latentOf (tw.turn w)
  rw [← mean_look_lintegral μ (fun y => (mn y).comp ml) (φ := fun y z => mean (k y (latentOf (tw.turn w) z)) fun n => φ (y, n))
    fun y => (mm y).comp ml]
  refine mean_congr _ fun y hy => ?_
  haveI := look_prob μ (fun y => (mn y).comp ml) y hy
  simp only [k]
  cases c y.1 with
  | none => simp only [Option.elim, Option.map, mean_pure', lintegral_const, measure_univ, mul_one]
  | some c' =>
    simp only [Option.elim, Option.map, exact, mean_map', look, mean_map]
    exact mean_mix _ (fun n => ((measurable_scoreLaw n).comp (measurable_padded (x.party r c'))).comp ml) _

theorem shows_eq (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (κ k B i w) (c : Pair → Option Chal) :
    (test Γ C h some).shows κ k B i w c =
      (drawnBy Γ.draws k.1.2 (κ.2 i B.1) w fun y => c (parts y)).map fun z => (parts z.1, z.2) := ext_mean fun φ => by
  simp only [Test.shows, drawnBy, mean_bind', mean_pure', mean_map]
  refine mean_congr _ fun f _ => mean_congr _ fun y _ => ?_
  cases c (parts y.1) with
  | none => rfl
  | some c' => simp only [Option.elim, mean_map']

theorem spoilt_le {K : Type} (deal : PMF (K × Pair)) (P : K → Prop) (h : ∀ d ∈ deal.support, P d.1) :
    spoilt deal (fun d k => P d ∧ Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 k.1.2) ≤ 1 / 2 ^ 219 := by
  have g : mean (Common.unif Mat) (fun A => ind ¬ Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A) ≤ 1 / 2 ^ 219 :=
    JointTest.Proof.goodMatrices
  unfold spoilt
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [Smoothing.ofReal_half_pow, mean_unif_prod]
  exact mean_le _ fun ρ _ => le_trans (mean_mono _ fun A _ => mean_le _ fun d hd => ind_mono fun n e => n ⟨h d hd, e⟩) g

theorem fixedDraws_of (hH : Redraws) (hP : Priced) (hM : ProgramsMeet) : FixedDraws := by
  intro Γ C h some D vec N deal A hr D0 turns draws scale
  refine (hH (test Γ C h some) _ _ _ (fun d k => (∀ B : Team Γ, ∀ i ∈ B.1, OnScale Γ.row D (d.2 i B.1)) ∧
      Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 k.1.2) Γ.row.active 16384 (2 ^ (-81.6 : ℝ)) N deal A (by norm_num) (by positivity)
    (fun B => (card_le_card sdiff_subset).trans_eq B.2) fun κ k good B i hi w c hc => ?_).trans
      (add_le_add_left (spoilt_le deal _ scale) _)
  have shape := good.1 B i (mem_sdiff.1 hi).1
  obtain ⟨R, M, sh, meets, e⟩ := hM _ hr D _ vec k.1.2 _ w D0 turns good.2 shape
  have pass : (κ.2 i B.1).Passes Γ.row := shape.2
  have z := honest_zero hr good.2 pass
  haveI := (latentFloor.2 (Γ.tw.turn w) (Γ.tw.shift w)).1
  refine (congrArg₂ (renyi 16384) (shows_eq Γ C h some κ k B i w c) (shows_eq Γ.exactly C h.exactly some κ k B i w c)).trans_le
    ((renyi_map (by norm_num) _ _ _).trans ?_)
  rw [draws, e, drawnBy_exact z, show (16384 - 1 : ℝ) = 16383 by norm_num]
  refine hP _ _ _ _ _ _ _ _ _ _ _ sh z.2.1 meets fun y c' e' => ?_
  obtain ⟨c'', e1, rfl⟩ := Option.map_eq_some_iff.1 e'
  exact ⟨c'', hc _ _ e1, rfl⟩

end Pingo.Scores.Fixed
