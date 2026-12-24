import Ml87.Glaze.Groups.Proof.Figures.FailsGap
-- A copy of `Ml87.Glaze.Joined.Proof.Figures.Fails` for keys on small groups.
/-! # Honest failure: Chernoff's bound on the gap, with one exponent for all radii -/
noncomputable section
namespace Glaze.Game.Joined.Qty.Gap
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest JointTest.Proof Glaze.Game.Qty Glaze.Game.Qty.Gap
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
variable {R : Rotation} {L : Line} {κ : Fin 128 → ℤ} {c : Chal}

/-! ## The draws as integrals -/
/-- The chance of a failed proof, given the twist. -/
def failGiven (L : Line) (κ : Fin 128 → ℤ) (w : Twist R) (c : Chal) : ℝ≥0∞ := mean (Common.unif (ZMod 32 × ZMod 32)) fun j => ∫⁻ z : Vec 257 × ℝ,
  mean (dithered (L.widened 0 κ c (z.2 • R.exact w.1.word z.1))) (fun n => ind ¬ (⟨κ, fun t => round (2 ^ 12 * z.1 t), 1, j.1, j.2⟩ : Entry).Proves L w c (round (2 ^ 10 * z.2)) n)
    ∂(sphereLaw 257).prod (within (shell (j.1 + w.2.1) (j.2 + w.2.2)))
theorem failure_eq (L : Line) (R : Rotation) (κ : Fin 128 → ℤ) (c : Chal) : failure L R κ c True = mean (twisting R) fun w => failGiven L κ w c := by
  haveI : IsProbabilityMeasure (sphereLaw 257) := sphereLaw_prob (by norm_num)
  have md (n : ℤ) : Measurable fun g => dithered (L.widened 0 κ c g) n := (Prem.measurable_dithered n).comp (by unfold Line.widened Party.padded; fun_prop)
  rw [← mean_ind_true, failure, mean_bind']
  refine congrArg _ (funext fun w => ?_)
  let w' : Game.Twist R := ⟨w.1.word, 0, w.2.1, w.2.2⟩
  let E (e : Game.Entry) : Entry := ⟨e.κ, e.a, 1, e.j, e.j'⟩
  have := Prem.mean_front (κ := κ) w' (K := fun e r ν => mean (scored L 0 κ ν c) fun n => ind ¬ (E e).Proves L w c r n)
    (G := fun e r g => mean (dithered (L.widened 0 κ c g)) fun n => ind ¬ (E e).Proves L w c r n)
    (fun e r => measurable_mean md fun _ => measurable_const) fun e r ν _ => mean_mix ν md _
  refine Eq.trans ?_ this
  simp only [listed, Game.listed, radius, mean_bind', mean_pure', mean_map]
  rfl

/-! ## The numbers of the rows -/
/-- The exponent at the radius `r`. -/
def expo (B s t g l r : ℝ) : ℝ := -(l * g) + l * t * (r + 2⁻¹ ^ 11) * 2⁻¹ ^ 11 + (l * (r + 2⁻¹ ^ 11) * (B * 4101 / 2 ^ 25)) ^ 2 / 8 + (0.003 + l ^ 2 * (3.7253 / 10 ^ 9) / 2) +
  (20 * l * (2⁻¹ ^ 11 * B + r * s + (r + 2⁻¹ ^ 11) * (1.33 / 10 ^ 5 * B))) ^ 2 / 514 / 20 +
  19 / 20 * (0.049 + 257 * 0.01762 + 0.037 * (20 / 19 * l * (r + 2⁻¹ ^ 11) / 2 ^ 12 * (1.0000133 * B)) ^ 2)
set_option maxHeartbeats 800000 in
set_option exponentiation.threshold 300 in
theorem numbers (h : L ∈ lines) : ∃ (B s t g l a : ℝ) (K : ℕ), L.B ≤ B ∧ 1 / L.scale ≤ s ∧ L.t ≤ t ∧ g ≤ room L ∧ 0 < l ∧ l * B ≤ 7000 ∧ (0 < a ∧ a ≤ 1) ∧
    2 * 2.7182818283⁻¹ ^ K * (1.001 * a⁻¹ ^ (256 + 1)) ≤ 0.9 * 2⁻¹ ^ 161 ∧ ∀ r, expo B s t g l r ≤ -K + (1 - a ^ 2) * r ^ 2 / 2 := by
  obtain ⟨⟨B, s, t, g, l, a, K⟩, hx, h1, h2, h3, h4, h5⟩ := (by decide +kernel : ∀ L ∈ lines, ∃ x ∈ ([
      (0.03603, 8263 / 10 ^ 10, 0.000434, 0.00131263, 166500, 0.831, 160), (0.06411, 14323 / 10 ^ 10, 0.000483, 0.00193946, 103250, 0.790, 173),
      (0.05981, 13772 / 10 ^ 10, 0.000441, 0.00183693, 110750, 0.790, 173), (0.05718, 12670 / 10 ^ 10, 0.000427, 0.00177309, 115750, 0.790, 173),
      (0.02856, 6611 / 10 ^ 10, 0.000173, 0.00117484, 190250, 0.864, 150), (0.02737, 6060 / 10 ^ 10, 0.000156, 0.00115469, 198500, 0.864, 150),
      (0.05858, 13221 / 10 ^ 10, 0.000515, 0.00180837, 113000, 0.790, 173), (0.05343, 12120 / 10 ^ 10, 0.000466, 0.00168737, 124000, 0.790, 173),
      (0.03510, 8263 / 10 ^ 10, 0.000424, 0.00129414, 170750, 0.831, 160), (0.08191, 18179 / 10 ^ 10, 0.000610, 0.00238145, 83250, 0.775, 178),
      (0.03444, 7713 / 10 ^ 10, 0.000247, 0.00128071, 168250, 0.844, 156), (0.03173, 7162 / 10 ^ 10, 0.000283, 0.00123030, 182250, 0.844, 156),
      (0.07356, 24239 / 10 ^ 10, 0.000554, 0.00218285, 91250, 0.781, 176), (0.06871, 22586 / 10 ^ 10, 0.000508, 0.00206187, 96500, 0.787, 174),
      (0.06524, 21484 / 10 ^ 10, 0.000487, 0.00197618, 101000, 0.790, 173), (0.06010, 20382 / 10 ^ 10, 0.000522, 0.00185182, 109500, 0.790, 173),
      (0.07042, 24789 / 10 ^ 10, 0.000529, 0.00210550, 94000, 0.787, 174), (0.06471, 22586 / 10 ^ 10, 0.000476, 0.00196437, 101750, 0.790, 173),
      (0.06139, 21484 / 10 ^ 10, 0.000459, 0.00188372, 107250, 0.790, 173)] : List (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℕ)),
      Check.lenOf L lnHi ≤ x.1 ∧ L.m₀ * lnHi / (6 * 2 ^ 21) ≤ x.2.1 ∧ Check.tOf L lnHi ≤ x.2.2.1 ∧
      x.2.2.2.1 ≤ (L.slack - 12082 * L.m₀ - 1) * (1.6811031 / 10 ^ 12) - 2⁻¹ ^ 29 ∧ 0 ≤ L.slack - 12082 * L.m₀ - 1) L h
  have up {p q : ℚ} (h : p ≤ q) : (p : ℝ) ≤ q := Rat.cast_le.2 h
  have h2 := up h2; have h4 := up h4
  have h5 : (0 : ℝ) ≤ L.slack - 12082 * L.m₀ - 1 := by exact_mod_cast h5
  push_cast at h2 h4
  refine ⟨B, s, t, g, l, a, K, (Check.B_mem h).2.trans (up h1), le_trans ?_ h2, (Check.t_mem L).2.trans (up h3),
    h4.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left Game.Qty.unit_mem.1 h5) _), ?_⟩
  · rw [Line.scale, one_div_div]; gcongr; exact log_two_mem.2
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
      refine ⟨by norm_num, by norm_num, by norm_num, by push_cast; norm_num, fun r => ?_⟩ <;> rw [expo] <;> push_cast
    · nlinarith [sq_nonneg (r - 19.8), sq_nonneg (r - 20.0)]
    · nlinarith [sq_nonneg (r - 18.5), sq_nonneg (r - 18.7)]
    · nlinarith [sq_nonneg (r - 22.0), sq_nonneg (r - 22.2)]
    · nlinarith [sq_nonneg (r - 17.9), sq_nonneg (r - 18.1)]
    · nlinarith [sq_nonneg (r - 18.2), sq_nonneg (r - 18.4)]
    · nlinarith [sq_nonneg (r - 16.3), sq_nonneg (r - 16.5)]
    · nlinarith [sq_nonneg (r - 19.8), sq_nonneg (r - 20.0)]
    · nlinarith [sq_nonneg (r - 23.5), sq_nonneg (r - 23.7)]
    · nlinarith [sq_nonneg (r - 18.0), sq_nonneg (r - 18.2)]
    · nlinarith [sq_nonneg (r - 16.5), sq_nonneg (r - 16.7)]
    · nlinarith [sq_nonneg (r - 21.5), sq_nonneg (r - 21.7)]
    · nlinarith [sq_nonneg (r - 16.9), sq_nonneg (r - 17.1)]
    · nlinarith [sq_nonneg (r - 20.3), sq_nonneg (r - 20.5)]
    · nlinarith [sq_nonneg (r - 20.0), sq_nonneg (r - 20.2)]
    · nlinarith [sq_nonneg (r - 20.2), sq_nonneg (r - 20.4)]
    · nlinarith [sq_nonneg (r - 18.9), sq_nonneg (r - 19.1)]
    · nlinarith [sq_nonneg (r - 18.9), sq_nonneg (r - 19.1)]
    · nlinarith [sq_nonneg (r - 21.0), sq_nonneg (r - 21.2)]
    · nlinarith [sq_nonneg (r - 21.2), sq_nonneg (r - 21.4)]

/-! ## The parts of the gap -/
theorem norm_linear {ω : R.Word} (h : Near R ω) {k k' : Vec 257} {B s : ℝ} (h1 : ‖k'‖ ≤ B) (h2 : ‖k' - k‖ ≤ s) {r p : ℝ}
    (r0 : 8 ≤ r) (hp : |r - p| ≤ 2⁻¹ ^ 11) : ‖linear R ω k k' r p‖ ≤ 2⁻¹ ^ 11 * B + r * s + (r + 2⁻¹ ^ 11) * (1.33 / 10 ^ 5 * B) := by
  have e : linear R ω k k' r p = p • (back R ω k' - (R.exact ω).symm k') + (R.exact ω).symm (r • (k' - k) - (r - p) • k') := by
    simp only [linear, map_sub, map_smul]; module
  have q := abs_le.1 hp
  have a : ‖p • (back R ω k' - (R.exact ω).symm k')‖ ≤ (r + 2⁻¹ ^ 11) * (1.33 / 10 ^ 5 * B) := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [q.2])]
    exact mul_le_mul (by linarith [q.1]) ((back_near h k').trans (by linarith)) (norm_nonneg _) (by positivity)
  have b : ‖r • (k' - k)‖ ≤ r * s := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]; gcongr
  have d : ‖(r - p) • k'‖ ≤ 2⁻¹ ^ 11 * B := by rw [norm_smul]; exact mul_le_mul hp h1 (norm_nonneg _) (by positivity)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  linarith [norm_sub_le (r • (k' - k)) ((r - p) • k')]
theorem gap_eq (w : Turn R) (k k' u : Vec 257) (r p C t x : ℝ) :
    x - C + 2⁻¹ ^ 29 + p * proved w k' (fun t => round (2 ^ 12 * u t)) + t * p ^ 2 / 2 =
      ⟪linear R w.word k k' r p, u⟫ - ∑ t, p / 2 ^ 12 * back R w.word k' t * lost u t + t * (p ^ 2 - r ^ 2) / 2 +
        p / 2 ^ 25 * spill w k' (fun t => round (2 ^ 12 * u t)) + (x - (C - ⟪k, r • R.exact w.word u⟫ - t * r ^ 2 / 2 - 2⁻¹ ^ 29)) := by
  simp only [proved, back_round, linear, inner_sub_left, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm, mul_assoc, ← mul_sum]
  ring
/-- Hoeffding's lemma for the coins. -/
theorem coins_point (ω : R.Word) {k : Vec 257} {B : ℝ} (h1 : ‖k‖ ≤ B) {a : Fin 257 → ℤ} (ha : ∑ t, a t ^ 2 ≤ 4101 ^ 2) (l : ℝ) :
    mean (Common.unif _) (fun z => .ofReal (exp (l * spill (R := R) ⟨ω, z⟩ k a))) ≤ .ofReal (exp ((l * (B * 4101)) ^ 2 / 8)) := by
  have e (z) : l * spill (R := R) ⟨ω, z⟩ k a = ∑ i, ∑ t, l * (k i * a t) * Pingo.Squares.err (2 ^ 27) (R.computed ω i t) (z i t) := by
    simp only [spill, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring
  simp only [e]
  refine (mean_coins _ _).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by norm_num))))
  have a2 : ∑ t, (a t : ℝ) ^ 2 ≤ 4101 ^ 2 := by exact_mod_cast ha
  have k2 : ∑ i, k i ^ 2 ≤ B ^ 2 := (EuclideanSpace.real_norm_sq_eq k).ge.trans (pow_le_pow_left₀ (norm_nonneg k) h1 2)
  simp only [mul_pow _ (k _ * _), mul_pow (k _), ← mul_sum, ← sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul k2 a2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  ring
/-- One side of the gap, given direction and radius. -/
theorem side_point (ω : R.Word) {k : Vec 257} {B : ℝ} (h1 : ‖k‖ ≤ B) {a : Fin 257 → ℤ} (ha : ∑ t, a t ^ 2 ≤ 4101 ^ 2) (θ y p l : ℝ) :
    mean (Common.unif _) (fun z => mean (dithered θ) fun n =>
      .ofReal (exp (y + l * (p / 2 ^ 25 * spill (R := R) ⟨ω, z⟩ k a) + l * (n * unit - (θ - 2⁻¹ ^ 29))))) ≤
    .ofReal (exp (y + (l * p * (B * 4101 / 2 ^ 25)) ^ 2 / 8 + (0.003 + l ^ 2 * (3.7253 / 10 ^ 9) / 2))) := by
  simp only [exp_add _ (l * _), ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_mul (mul_pos (exp_pos _) (exp_pos _)).le, mean_mul, mean_mul_const]
  rw [exp_add (y + _), exp_add y, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (mul_le_mul_right ?_ _) (mean_dithered θ l)
  simp only [← mul_assoc l]
  exact (coins_point ω h1 ha (l * (p / 2 ^ 25))).trans_eq (congrArg _ (congrArg _ (by ring)))
/-- One side of the gap, given the radius. -/
theorem side_radius {ω : R.Word} (h : Near R ω) {k k' : Vec 257} {B s t g l l' r p : ℝ} (h1 : ‖k'‖ ≤ B) (h2 : ‖k' - k‖ ≤ s) (r0 : 8 ≤ r) (r1 : r ≤ 25)
    (hp : |r - p| ≤ 2⁻¹ ^ 11) (hl : |l'| = l) (lB : l * B ≤ 7000) {τ : ℝ} (τ0 : 0 ≤ τ) (τ1 : τ ≤ t) :
    ∫⁻ u, .ofReal (exp (l' * (⟪linear R ω k k' r p, u⟫ - ∑ t, p / 2 ^ 12 * back R ω k' t * lost u t + τ * (p ^ 2 - r ^ 2) / 2) - l * g +
      (l' * p * (B * 4101 / 2 ^ 25)) ^ 2 / 8 + (0.003 + l' ^ 2 * (3.7253 / 10 ^ 9) / 2))) ∂sphereLaw 257 ≤ .ofReal (exp (expo B s t g l r)) := by
  have q := abs_le.1 hp
  have l0 : 0 ≤ l := hl ▸ abs_nonneg _
  have B0 := (norm_nonneg _).trans h1
  have l2 : l' ^ 2 = l ^ 2 := by rw [← sq_abs, hl]
  have p0 : 0 ≤ p := by linarith [q.2]
  have p1 : p ≤ r + 2⁻¹ ^ 11 := by linarith [q.1]
  let y : Vec 257 := (-(20 / 19 * l' * p / 2 ^ 12)) • back R ω k'
  have y1 : ‖y‖ ≤ 20 / 19 * l * (r + 2⁻¹ ^ 11) / 2 ^ 12 * (1.0000133 * B) := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, hl, abs_of_nonneg p0, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
    exact mul_le_mul (by gcongr) ((norm_back h k').trans (by gcongr)) (norm_nonneg _) (by positivity)
  have v1 : ‖(20 * l') • linear R ω k k' r p‖ ≤ 20 * l * (2⁻¹ ^ 11 * B + r * s + (r + 2⁻¹ ^ 11) * (1.33 / 10 ^ 5 * B)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hl, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_linear h h1 h2 r0 hp) (by positivity)
  have key := lintegral_exp_add (sphereLaw 257) (f := fun u => l' * ⟪linear R ω k k' r p, u⟫)
    (g := fun u => -(l' * ∑ t, p / 2 ^ 12 * back R ω k' t * lost u t)) (by fun_prop)
    (l' * (τ * (p ^ 2 - r ^ 2) / 2) - l * g + (l' * p * (B * 4101 / 2 ^ 25)) ^ 2 / 8 + (0.003 + l' ^ 2 * (3.7253 / 10 ^ 9) / 2))
    (le_of_eq_of_le (lintegral_congr fun u => by rw [real_inner_smul_left, mul_assoc]) (lintegral_sphere sphereMgf ((20 * l') • linear R ω k k' r p)))
    (le_of_eq_of_le (lintegral_congr fun u => by
      congr 2
      simp only [y, PiLp.smul_apply, smul_eq_mul, mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun t _ => by ring) (lintegral_lost roundingMgf y (y1.trans (by nlinarith))))
  refine (le_of_eq_of_le (lintegral_congr fun u => by congr 2; ring) key).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  have y2 := pow_le_pow_left₀ (norm_nonneg _) y1 2
  have v2 := pow_le_pow_left₀ (norm_nonneg _) v1 2
  have c2 : (l' * p * (B * 4101 / 2 ^ 25)) ^ 2 ≤ (l * (r + 2⁻¹ ^ 11) * (B * 4101 / 2 ^ 25)) ^ 2 := by
    rw [mul_pow, mul_pow, l2, mul_pow, mul_pow]; gcongr
  have sq : l' * (τ * (p ^ 2 - r ^ 2) / 2) ≤ l * t * (r + 2⁻¹ ^ 11) * 2⁻¹ ^ 11 := by
    have : |τ * (p ^ 2 - r ^ 2) / 2| ≤ t * (r + 2⁻¹ ^ 11) * 2⁻¹ ^ 11 := by
      rw [show τ * (p ^ 2 - r ^ 2) / 2 = τ * ((p + r) / 2) * -(r - p) by ring, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have := τ0.trans τ1
      gcongr; linarith
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hl, mul_assoc, mul_assoc, ← mul_assoc t]; gcongr
  rw [expo, l2]
  linarith
theorem ind_sides {x g l : ℝ} (l0 : 0 ≤ l) : ind (¬ |x| ≤ g) ≤ .ofReal (exp (l * x - l * g)) + .ofReal (exp (-l * x - l * g)) := Honest.ind_le fun a => by
  rcases lt_abs.1 (not_le.1 a) with a | a
  · exact le_add_right (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
  · exact le_add_left (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
set_option exponentiation.threshold 1000 in
/-- The two caps around a vector. -/
theorem cap_le (v : Vec 257) : sphereLaw 257 {u | ¬ |⟪v, u⟫| ≤ 0.7718 * ‖v‖} ≤ .ofReal (2⁻¹ ^ 171) := by
  rcases eq_or_ne v 0 with rfl | v0
  · simp
  have n := norm_pos_iff.2 v0
  have one (v : Vec 257) (n : 0 < ‖v‖) : sphereLaw 257 {u | 0.7718 * ‖v‖ ≤ ⟪v, u⟫} ≤ .ofReal (2⁻¹ ^ 172) := by
    refine le_trans (le_of_eq ?_) ((projLaw_Ici_le (a := 0.7718) (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_))
    · have := congrArg (· (Set.Ici (0.7718 * ‖v‖))) (map_inner v)
      simp only [Measure.map_apply (by fun_prop : Measurable fun u : Vec 257 => ⟪v, u⟫) measurableSet_Ici,
        Measure.map_apply (by fun_prop : Measurable (‖v‖ * ·)) measurableSet_Ici] at this
      refine this.trans (congrArg _ (Set.ext fun x => ?_))
      simp only [Set.mem_preimage, Set.mem_Ici, mul_comm _ ‖v‖, mul_le_mul_iff_right₀ n]
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right dens_le (by positivity)) (by positivity)).trans (by norm_num)
  refine (measure_mono (t := {u | 0.7718 * ‖v‖ ≤ ⟪v, u⟫} ∪ {u | 0.7718 * ‖-v‖ ≤ ⟪-v, u⟫}) fun u hu => ?_).trans ((measure_union_le ..).trans
    ((add_le_add (one v n) (one (-v) (by rwa [norm_neg]))).trans_eq ?_))
  · simp only [Set.mem_union, Set.mem_ofPred_eq, norm_neg, inner_neg_left]
    exact (lt_abs.1 (not_le.1 hu)).imp le_of_lt le_of_lt
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num

/-- The coins rarely add much. -/
theorem coins_tail (ω : R.Word) {k : Vec 257} {B : ℝ} (B0 : 0 < B) (h1 : ‖k‖ ≤ B) {a : Fin 257 → ℤ} (ha : ∑ t, a t ^ 2 ≤ 4101 ^ 2) :
    mean (Common.unif _) (fun z => ind (¬ |spill (R := R) ⟨ω, z⟩ k a / 2 ^ 25| ≤ 0.00095 * B)) ≤ 2 * .ofReal (exp (-120)) := by
  have one (m : ℝ) (hm : m ^ 2 = (254000 / B) ^ 2) : mean (Common.unif _) (fun z => .ofReal (exp (m * (spill (R := R) ⟨ω, z⟩ k a / 2 ^ 25) - 254000 / B * (0.00095 * B)))) ≤
      .ofReal (exp (-120)) := by
    simp only [sub_eq_add_neg, exp_add, ENNReal.ofReal_mul (exp_pos _).le, mean_mul_const, ← mul_div_assoc, mul_div_right_comm m]
    refine (mul_le_mul_left (coins_point ω h1 ha _) _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, mul_pow, div_pow m, hm]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by field_simp; norm_num))
  refine (mean_mono _ fun z _ => ind_sides (l := 254000 / B) (by positivity)).trans ?_
  rw [mean_add, two_mul]
  exact add_le_add (one _ rfl) (one _ (neg_sq _))
/-- The exponent of one side, given direction and radius. -/
def sideAt (R : Rotation) (ω : R.Word) (k k' : Vec 257) (τ B g l r p l' : ℝ) (u : Vec 257) : ℝ≥0∞ :=
  .ofReal (exp (l' * (⟪linear R ω k k' r p, u⟫ - ∑ t, p / 2 ^ 12 * back R ω k' t * lost u t + τ * (p ^ 2 - r ^ 2) / 2) - l * g +
    (l' * p * (B * 4101 / 2 ^ 25)) ^ 2 / 8 + (0.003 + l' ^ 2 * (3.7253 / 10 ^ 9) / 2)))
theorem gap_tail (ω : R.Word) (k : Vec 257) {k' u : Vec 257} {B l : ℝ} (l0 : 0 ≤ l) (h1 : ‖k'‖ ≤ B) (ha : ∑ t, round (2 ^ 12 * u t) ^ 2 ≤ 4101 ^ 2) (C τ g r p : ℝ) :
    mean (Common.unif _) (fun z => mean (dithered (C - ⟪k, r • R.exact ω u⟫ - τ * r ^ 2 / 2)) fun n =>
      ind (¬ |n * unit - C + 2⁻¹ ^ 29 + p * proved (R := R) ⟨ω, z⟩ k' (fun t => round (2 ^ 12 * u t)) + τ * p ^ 2 / 2| ≤ g)) ≤
    sideAt R ω k k' τ B g l r p l u + sideAt R ω k k' τ B g l r p (-l) u := by
  refine (mean_mono _ fun z _ => mean_mono _ fun n _ => ind_sides l0).trans ?_
  simp only [mean_add]
  refine add_le_add (le_of_eq_of_le ?_ (side_point ω h1 ha (C - ⟪k, r • R.exact ω u⟫ - τ * r ^ 2 / 2) _ p _))
    (le_of_eq_of_le ?_ (side_point ω h1 ha (C - ⟪k, r • R.exact ω u⟫ - τ * r ^ 2 / 2) _ p _)) <;>
  · refine congrArg _ (funext fun z => congrArg (mean (dithered _)) (funext fun n => congrArg _ (congrArg _ ?_)))
    rw [gap_eq _ k _ u r]
    ring
theorem point (h : L ∈ lines) (short : Short κ) (hb : ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ L.b ^ 2) {w : Twist R} (near : Near R w.1.word) (j : ZMod 32 × ZMod 32)
    {r : ℝ} (hr : r ∈ Set.Ico (endAt (shell (j.1 + w.2.1) (j.2 + w.2.2))) (endAt (shell (j.1 + w.2.1) (j.2 + w.2.2) + 1))) {u : Vec 257} (hu : ‖u‖ = 1) {g : ℝ}
    (g1 : g ≤ room L) (b : ∑ t, round (2 ^ 12 * u t) ^ 2 ≤ 4101 ^ 2) (a : |⟪back R w.1.word (cutKey L κ c), u⟫| ≤ 0.7718 * ‖back R w.1.word (cutKey L κ c)‖) (n : ℤ) :
    ind (¬ (⟨κ, fun t => round (2 ^ 12 * u t), 1, j.1, j.2⟩ : Entry).Proves L w c (round (2 ^ 10 * r)) n) ≤
      ind (¬ |spill w.1 (cutKey L κ c) (fun t => round (2 ^ 12 * u t)) / 2 ^ 25| ≤ 0.00095 * L.B) +
      ind (¬ |n * unit - L.Ct + 2⁻¹ ^ 29 + round (2 ^ 10 * r) / 2 ^ 10 * proved w.1 (cutKey L κ c) (fun t => round (2 ^ 12 * u t)) +
        L.t * (round (2 ^ 10 * r) / 2 ^ 10) ^ 2 / 2| ≤ g) := Honest.ind_le fun x => by
  by_cases y : |spill w.1 (cutKey L κ c) (fun t => round (2 ^ 12 * u t)) / 2 ^ 25| ≤ 0.00095 * L.B
  · exact le_add_left (ind_pos fun y' => x (proves_of_gap h short hb w _ _ _ ⟨round_long hu, b⟩ (abs_proved near (cutKey_norm h hb).1 a y) hr n (y'.trans g1))).ge
  · exact le_add_right (ind_pos y).ge
theorem mean_split {α β : Type} (p : PMF α) (q : PMF β) {f k : α → β → ℝ≥0∞} {g : α → ℝ≥0∞} (h : ∀ a b, f a b ≤ g a + k a b) :
    mean p (fun a => mean q (f a)) ≤ mean p g + mean p fun a => mean q (k a) := by
  rw [← mean_add]
  exact mean_mono _ fun a _ => (mean_mono _ fun b _ => h a b).trans_eq (by rw [mean_add, mean_const])
theorem given_point (h : L ∈ lines) (short : Short κ) (hb : ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ L.b ^ 2) {ω : R.Word} (near : Near R ω) (s j : ZMod 32 × ZMod 32)
    {r : ℝ} (hr : r ∈ Set.Ico (endAt (shell (j.1 + s.1) (j.2 + s.2))) (endAt (shell (j.1 + s.1) (j.2 + s.2) + 1))) {u : Vec 257} (hu : ‖u‖ = 1) {B g l : ℝ} (b1 : L.B ≤ B)
    (g1 : g ≤ room L) (l0 : 0 ≤ l) : mean (Common.unif _) (fun z => mean (dithered (L.widened 0 κ c (r • R.exact ω u))) fun n =>
      ind ¬ (⟨κ, fun t => round (2 ^ 12 * u t), 1, j.1, j.2⟩ : Entry).Proves L (R := R) (⟨ω, z⟩, s) c (round (2 ^ 10 * r)) n) ≤
    ind (4101 ^ 2 < ∑ t, round (2 ^ 12 * u t) ^ 2) + (ind (¬ |⟪back R ω (cutKey L κ c), u⟫| ≤ 0.7718 * ‖back R ω (cutKey L κ c)‖) +
      (2 * .ofReal (exp (-120)) + (sideAt R ω (trueKey L κ c) (cutKey L κ c) L.t B g l r (round (2 ^ 10 * r) / 2 ^ 10) l u +
        sideAt R ω (trueKey L κ c) (cutKey L κ c) L.t B g l r (round (2 ^ 10 * r) / 2 ^ 10) (-l) u))) := by
  have k1 := (cutKey_norm h hb).1
  by_cases b : 4101 ^ 2 < ∑ t, round (2 ^ 12 * u t) ^ 2
  · exact le_add_right ((mean_le_one _ fun _ => mean_ind_le_one ..).trans (ind_pos b).ge)
  by_cases a : |⟪back R ω (cutKey L κ c), u⟫| ≤ 0.7718 * ‖back R ω (cutKey L κ c)‖
  swap
  · exact le_add_left (le_add_right ((mean_le_one _ fun _ => mean_ind_le_one ..).trans (ind_pos a).ge))
  rw [widened_eq h, norm_smul, LinearIsometryEquiv.norm_map, hu, mul_one, Real.norm_eq_abs, sq_abs]
  exact le_add_left (le_add_left ((mean_split _ _ fun z n => point (w := (⟨ω, z⟩, s)) h short hb near j hr hu g1 (not_lt.1 b) a n).trans
    (add_le_add (coins_tail ω (by linarith [(facts h).B.1]) k1 (not_lt.1 b)) (gap_tail ω _ l0 (k1.trans b1) (not_lt.1 b) ..))))

/-- The chance of failure, given word, shell and radius. -/
theorem given_radius (h : L ∈ lines) (short : Short κ) (hb : ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ L.b ^ 2) {ω : R.Word} (near : Near R ω) (s j : ZMod 32 × ZMod 32)
    {r : ℝ} (hr : r ∈ Set.Ico (endAt (shell (j.1 + s.1) (j.2 + s.2))) (endAt (shell (j.1 + s.1) (j.2 + s.2) + 1))) {B σ t g l a : ℝ} {K : ℕ} (b1 : L.B ≤ B) (s1 : 1 / L.scale ≤ σ)
    (t1 : L.t ≤ t) (g1 : g ≤ room L) (l0 : 0 < l) (lB : l * B ≤ 7000) (he : ∀ r, expo B σ t g l r ≤ -K + (1 - a ^ 2) * r ^ 2 / 2) :
    ∫⁻ u, mean (Common.unif _) (fun z => mean (dithered (L.widened 0 κ c (r • R.exact ω u))) fun n =>
      ind ¬ (⟨κ, fun t => round (2 ^ 12 * u t), 1, j.1, j.2⟩ : Entry).Proves L (R := R) (⟨ω, z⟩, s) c (round (2 ^ 10 * r)) n) ∂sphereLaw 257 ≤
    2⁻¹ ^ 180 + .ofReal (2⁻¹ ^ 171) + 2 * .ofReal (exp (-120)) + 2 * .ofReal (exp (-K)) * .ofReal (exp ((1 - a ^ 2) * r ^ 2 / 2)) := by
  haveI : IsProbabilityMeasure (sphereLaw 257) := sphereLaw_prob (by norm_num)
  obtain ⟨k1, k2⟩ := cutKey_norm h hb
  have B0 : 0 < L.B := by linarith [(facts h).B.1]
  have t0 := Check.t_nonneg L
  obtain ⟨r0, r1⟩ := Game.Qty.Gap.ends_le (Prem.shell_lt (j.1 + s.1) (j.2 + s.2))
  set p : ℝ := round (2 ^ 10 * r) / 2 ^ 10 with hp
  have q : |r - p| ≤ 2⁻¹ ^ 11 := by
    have := abs_le.1 (show |2 ^ 10 * r - round (2 ^ 10 * r)| ≤ 1 / 2 from abs_sub_round _)
    rw [hp]
    generalize round (2 ^ 10 * r) = x at this ⊢
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  let F := sideAt R ω (trueKey L κ c) (cutKey L κ c) L.t B g l r p
  have mF (l : ℝ) : Measurable (F l) := by
    have := measurable_lost ((p / 2 ^ 12) • back R ω (cutKey L κ c))
    exact (((((Measurable.sub (by fun_prop) this).add_const _).const_mul l).sub_const _).add_const _ |>.add_const _).exp.ennreal_ofReal
  have side (l' : ℝ) (hl : |l'| = l) : ∫⁻ u, F l' u ∂sphereLaw 257 ≤ .ofReal (exp (-K)) * .ofReal (exp ((1 - a ^ 2) * r ^ 2 / 2)) :=
    (side_radius near (k1.trans b1) (k2.trans s1) (r0.trans hr.1) (hr.2.le.trans r1) q hl lB t0 t1).trans (by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (he r)))
  calc _ ≤ ∫⁻ u, ind (4101 ^ 2 < ∑ t, round (2 ^ 12 * u t) ^ 2) + (ind (¬ |⟪back R ω (cutKey L κ c), u⟫| ≤ 0.7718 * ‖back R ω (cutKey L κ c)‖) +
          (2 * .ofReal (exp (-120)) + (F l u + F (-l) u))) ∂sphereLaw 257 :=
        lintegral_mono_ae ((sphereLaw_ae_norm 257).mono fun u hu => given_point h short hb near s j hr hu b1 g1 l0.le)
    _ ≤ _ := by
        have m1 : Measurable fun u : Vec 257 => ind (4101 ^ 2 < ∑ t, round (2 ^ 12 * u t) ^ 2) :=
          (measurable_of_countable fun a : Fin 257 → ℤ => ind (4101 ^ 2 < ∑ t, a t ^ 2)).comp Prem.measurable_direction
        rw [lintegral_add_left m1, lintegral_add_right _ (measurable_const.fun_add ((mF _).fun_add (mF _))), lintegral_add_left measurable_const,
          lintegral_add_left (mF _), lintegral_const, measure_univ, mul_one, add_assoc, add_assoc, mul_assoc, two_mul (_ * _)]
        exact add_le_add ((lintegral_ind_le _ _).trans normRare) (add_le_add ((lintegral_ind_le _ _).trans (cap_le _))
          (add_le_add le_rfl (add_le_add (side _ (abs_of_pos l0)) (side _ (by rw [abs_neg, abs_of_pos l0])))))

theorem exp_neg_le (k : ℕ) : exp (-k) ≤ 2.7182818283⁻¹ ^ k := by
  rw [exp_neg, inv_pow, ← exp_one_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
theorem figure : 2 * exp (-120) ≤ 2⁻¹ ^ 172 := by
  have b := exp_neg_le 120
  push_cast at b
  exact (mul_le_mul_of_nonneg_left b zero_le_two).trans (by norm_num)

/-- **An honest proof rarely fails.** -/
theorem fails : Fails := by
  intro R hH L h κ c short _ hb
  haveI : IsProbabilityMeasure (sphereLaw 257) := sphereLaw_prob (by norm_num)
  have b : (2 : ℝ) ^ (-16.2 : ℝ) ≤ 1.33 / 10 ^ 5 := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) (by
    rw [← rpow_natCast, ← rpow_mul zero_le_two, show (-16.2 * (5 : ℕ) : ℝ) = -(81 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
    norm_num)
  have one (w : Twist R) : failGiven L κ w c ≤ 1 := mean_le_one _ fun j => by
    have := Prem.within_prob (Prem.shell_lt (j.1 + w.2.1) (j.2 + w.2.2))
    exact (lintegral_mono fun z => mean_ind_le_one ..).trans_eq (by rw [lintegral_one, measure_univ])
  obtain ⟨B, σ, t, g, l, a, K, b1, s1, t1, g1, l0, lB, ⟨a0, a1⟩, fig, he⟩ := numbers h
  rw [failure_eq, twisting, turning]
  simp only [mean_bind', mean_pure']
  refine (mean_le_add_bad _ (g' := fun _ => 2⁻¹ ^ 180 + .ofReal (2⁻¹ ^ 171) + 2 * .ofReal (exp (-120)) + .ofReal (0.9 * 2⁻¹ ^ 161))
    (B := fun ω => ∃ y, 2 ^ (-16.2 : ℝ) * ‖y‖ < ‖R.mean ω y - R.exact ω y‖)
    (fun ω => mean_le_one _ fun _ => mean_le_one _ fun _ => one _) fun ω _ good => ?_).trans ?_
  · have near : Near R ω := fun y => (not_lt.1 fun x => good ⟨y, x⟩).trans (mul_le_mul_of_nonneg_right b (norm_nonneg y))
    rw [mean_comm]
    refine mean_le _ fun s _ => ?_
    simp only [failGiven]
    rw [mean_comm]
    let H (r : ℝ) : ℝ≥0∞ := .ofReal (exp ((1 - a ^ 2) * r ^ 2 / 2))
    refine (mean_mono _ (g' := fun j => 2⁻¹ ^ 180 + .ofReal (2⁻¹ ^ 171) + 2 * .ofReal (exp (-120)) +
      2 * .ofReal (exp (-K)) * ∫⁻ r, H r ∂within (shell (j.1 + s.1) (j.2 + s.2))) fun j _ => ?_).trans ?_
    · have := Prem.within_prob (Prem.shell_lt (j.1 + s.1) (j.2 + s.2))
      refine (mean_lintegral_le _ ((sphereLaw 257).prod (within (shell (j.1 + s.1) (j.2 + s.2)))) _).trans ?_
      rw [← lintegral_prod_swap]
      refine (lintegral_prod_le _).trans ((lintegral_mono_ae (μ := within _) ((ae_cond_mem measurableSet_Ico).mono fun r hr =>
        given_radius h short hb near s j hr b1 s1 t1 g1 l0 lB he)).trans_eq ?_)
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul' _ _ (by finiteness), measure_univ, mul_one]
    · rw [mean_add, mean_const, mean_mul, mean_within]
      refine add_le_add_right ((mul_le_mul_right (lintegral_shells H) _).trans ?_) _
      rw [Prem.chi_moment 256 a0, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_neg_le K) zero_le_two) (by positivity)) fig)
  · rw [mean_const, mean_ind]
    have e : (2⁻¹ : ℝ≥0∞) ^ 180 = .ofReal (2⁻¹ ^ 180) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    refine (add_le_add le_rfl (hH.near.trans (two_rpow_le 169 (by norm_num)))).trans ?_
    rw [e, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((add_le_add_left (add_le_add_left (add_le_add_right figure _) _) _).trans (by norm_num))

end Glaze.Game.Joined.Qty.Gap
