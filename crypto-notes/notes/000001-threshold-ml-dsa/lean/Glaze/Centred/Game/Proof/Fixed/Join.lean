import Glaze.Centred.Game.Proof.Fixed.Step
import Glaze.Centred.Game.Proof.Fixed.Top
-- A copy of `Glaze.Game.Proof.Fixed.Join` for lists of rows, files and three widths.
/-! # Samplers in fixed point: the price of one attempt from its parts -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open MeasureTheory Classical JointTest JointTest.Proof Prem Real Finset
open scoped ENNReal Matrix RealInnerProductSpace
variable {ρ : Row} {R : Rotation} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} {e : ℝ}

/-! ## The move of the latent -/
theorem move_sq {u d : Vec 257} (hu : ‖u‖ = 1) (hd : ‖d‖ = 1) (near : ‖u - d‖ ≤ 2 ^ (-67.5 : ℝ)) {r r' δ B : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ B)
    (h : |r - r'| ≤ δ) : ‖r' • d - r • u‖ ^ 2 ≤ δ ^ 2 + (B + δ) * B * 2⁻¹ ^ 135 := by
  have e : ‖r' • d - r • u‖ ^ 2 = (r - r') ^ 2 + r' * r * ‖u - d‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hu, hd, real_inner_comm]
    simp only [mul_one, Real.norm_eq_abs, sq_abs]; ring
  have n : ‖u - d‖ ^ 2 ≤ 2⁻¹ ^ 135 := (pow_le_pow_left₀ (norm_nonneg _) near 2).trans (by
    rw [← rpow_natCast ((2 : ℝ) ^ (-67.5 : ℝ)), ← rpow_mul zero_le_two, show (-67.5 * (2 : ℕ) : ℝ) = -135 by norm_num]
    exact Glaze.Proof.two_rpow_le 135 (by norm_num))
  have δ0 := (abs_nonneg _).trans h
  have B0 := r0.trans r1
  rw [e]
  exact add_le_add (sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2) (mul_le_mul (mul_le_mul (by linarith [(abs_le.1 h).1]) r1 r0 (by positivity))
    n (sq_nonneg _) (by positivity))

theorem move_le (O : Vec 257 ≃ₗᵢ[ℝ] Vec 257) {u d : Vec 257} (hu : ‖u‖ = 1) (hd : ‖d‖ = 1) (near : ‖u - d‖ ≤ 2 ^ (-67.5 : ℝ)) {r r' : ℝ}
    (r0 : 0 ≤ r) (r1 : r ≤ 23.6) (h : |r - r'| ≤ if r ∈ Set.Icc 12 21 then 1.01 * 2⁻¹ ^ 64 else 2⁻¹ ^ 57) :
    ‖r' • O d - r • O u‖ ≤ if r ∈ Set.Icc 12 21 then 2.12 * 2⁻¹ ^ 64 else 1.001 * 2⁻¹ ^ 57 := by
  rw [← map_smul, ← map_smul, ← map_sub, O.norm_map]
  split_ifs at h ⊢ with c
  · exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((move_sq hu hd near r0 c.2 h).trans (by norm_num))
  · exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((move_sq hu hd near r0 r1 h).trans (by norm_num))

theorem norm_directionAt {z : Fin 257 → Word 192} (l : Long z) : ‖directionAt z‖ = 1 := by
  rw [directionAt, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith [l.2])]

/-! ## The prices -/
theorem cost_nonneg (e μ : ℝ) : 0 ≤ cost e μ := add_nonneg (div_nonneg (by positivity) (by norm_num)) (by positivity)

theorem cost_far (e0 : 0 ≤ e) (e1 : e ≤ 2⁻¹ ^ 42) : exp (16383 * cost e (1.001 * 2⁻¹ ^ 57)) ≤ 1 + 16383 * 2⁻¹ ^ 73 := by
  have a : (2 : ℝ) ^ (-81.4 : ℝ) ≤ 2⁻¹ ^ 81 := Glaze.Proof.two_rpow_le 81 (by norm_num)
  have b : (2 : ℝ) ^ (-88.5 : ℝ) ≤ 2⁻¹ ^ 88 := Glaze.Proof.two_rpow_le 88 (by norm_num)
  have c : cost e (1.001 * 2⁻¹ ^ 57) ≤ 2⁻¹ ^ 74 := by
    unfold cost
    refine le_trans (b := (2⁻¹ ^ 81 + 2⁻¹ ^ 200 + 64 * (2⁻¹ ^ 42 + 53666 * (1.001 * 2⁻¹ ^ 57)) ^ 2 + 2⁻¹ ^ 92) / (1 - 2⁻¹ ^ 9) +
      (1.01 * 2 ^ 42 * (2⁻¹ ^ 65 + 0.158 * (1.001 * 2⁻¹ ^ 57)) ^ 2 + 2⁻¹ ^ 88)) ?_ (by norm_num)
    gcongr
  refine (exp_le_exp.2 (mul_le_mul_of_nonneg_left c (by norm_num))).trans ?_
  have := (abs_le.1 (abs_exp_sub_one_le (x := 16383 * 2⁻¹ ^ 74) (by norm_num [abs_of_pos]))).2
  rw [abs_of_pos (by positivity)] at this
  linarith [show (2⁻¹ : ℝ) ^ 73 = 2 * 2⁻¹ ^ 74 by norm_num]

theorem cost_near (e0 : 0 ≤ e) : 2 ^ (-86.7 : ℝ) + (cost e (2.12 * 2⁻¹ ^ 64) + 2 ^ (-86.5 : ℝ) + 2⁻¹ ^ 92) ≤ price e := by
  have a := rpow_le_of (x := -0.7) (y := 0.6156) 10 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := rpow_le_of (x := -0.5) (y := 0.7072) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := le_rpow_of (x := -0.26) (y := 0.835) 50 13 (by norm_num) (by norm_num) (by norm_num)
  have f := rpow_le_of (x := -0.4) (y := 0.7579) 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := le_rpow_of (x := -0.2) (y := 0.87) 5 1 (by norm_num) (by norm_num) (by norm_num)
  unfold cost price
  rw [show (-47.2 : ℝ) = -0.2 - (47 : ℕ) by norm_num, show (-81.26 : ℝ) = -0.26 - (81 : ℕ) by norm_num,
    show (-86.7 : ℝ) = -0.7 - (86 : ℕ) by norm_num, show (-81.4 : ℝ) = -0.4 - (81 : ℕ) by norm_num,
    show (-86.5 : ℝ) = -0.5 - (86 : ℕ) by norm_num, show (-88.5 : ℝ) = -0.5 - (88 : ℕ) by norm_num]
  simp only [split_rpow]
  have s : (e + 53666 * (2.12 * 2⁻¹ ^ 64)) ^ 2 ≤ (e + 2 ^ (-0.2 : ℝ) * 2⁻¹ ^ 47) ^ 2 := pow_le_pow_left₀ (by positivity)
    (add_le_add_right (le_trans (by norm_num) (mul_le_mul_of_nonneg_right d (by positivity))) _) 2
  have s0 := sq_nonneg (e + 53666 * (2.12 * 2⁻¹ ^ 64))
  generalize (e + 53666 * (2.12 * 2⁻¹ ^ 64)) ^ 2 = y at *
  generalize (e + 2 ^ (-0.2 : ℝ) * 2⁻¹ ^ 47) ^ 2 = y' at *
  generalize (2 : ℝ) ^ (-0.7 : ℝ) = p at *
  generalize (2 : ℝ) ^ (-0.5 : ℝ) = p' at *
  generalize (2 : ℝ) ^ (-0.26 : ℝ) = p'' at *
  generalize (2 : ℝ) ^ (-0.4 : ℝ) = q at *
  norm_num at *
  linarith

theorem lintegral_price {μ : Measure ℝ} {f : ℝ → ℝ≥0∞} (mf : Measurable f) {S : Set ℝ} (hS : MeasurableSet S) (out : μ S ≤ 2⁻¹ ^ 20)
    (f2 : ∀ r, f r ^ (16384 : ℝ) ≤ 2) {D c : ℝ} (D0 : 0 ≤ D) (c0 : 0 ≤ c)
    (hf : ∫⁻ r, f r ^ (16384 : ℝ) ∂μ ≤ .ofReal (exp (16383 * D))) :
    ∫⁻ r, f r ^ (16384 : ℝ) * (.ofReal (exp (16383 * c)) + S.indicator (fun _ => .ofReal (16383 * 2⁻¹ ^ 73)) r) ∂μ ≤
      .ofReal (exp (16383 * (c + D + 2⁻¹ ^ 92))) := by
  simp only [mul_add]
  rw [lintegral_add_left ((mf.pow_const _).mul_const _), lintegral_mul_const _ (mf.pow_const _)]
  have far : ∫⁻ r, f r ^ (16384 : ℝ) * S.indicator (fun _ => .ofReal (16383 * 2⁻¹ ^ 73)) r ∂μ ≤ .ofReal (16383 * 2⁻¹ ^ 92) := by
    refine (lintegral_mono fun r => mul_le_mul_left (f2 r) _).trans ?_
    rw [lintegral_const_mul _ (measurable_const.indicator hS), lintegral_indicator_const hS]
    refine (mul_le_mul_right (mul_le_mul_right out _) _).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_two]
    norm_num
  refine (add_le_add (mul_le_mul_left hf _) far).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by positivity), ← exp_add, add_comm (16383 * D),
    exp_add _ (16383 * 2⁻¹ ^ 92)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a := one_le_exp (show 0 ≤ 16383 * c + 16383 * D by positivity)
  have b := add_one_le_exp (16383 * 2⁻¹ ^ 92)
  have p : (0 : ℝ) ≤ 16383 * 2⁻¹ ^ 92 := by positivity
  generalize (16383 * 2⁻¹ ^ 92 : ℝ) = y at *
  nlinarith

/-! ## The cleaned draws -/
/-- The first draw, with the words from `law`. -/
def listWith (P : RowRoutine ρ R) (law : PMF (Fin 257 → Word 192)) (κ : Fin 128 → ℤ) : PMF (Entry × P.Fixed) := do
  let f := P.fix (← law)
  pure (⟨κ, fun t => round (2 ^ 12 * P.direction f t), ← Common.unif _, ← Common.unif _⟩, f)
/-- The second draw, with `n₀` from `base`. -/
def commitWith (P : RowRoutine ρ R) (base : PMF Nonce) (A : Mat) (x : Pair) (p : Entry × P.Fixed) (w : Twist R) :
    PMF ((ℤ × P.Latent) × Pair) := do
  let g := P.draw p.2 w.word (p.1.shell w) (← Common.unif _)
  let y ← programNonce (images A) base (P.centre x p.1.κ g) (P.keep x p.1.κ g)
  pure ((round (2 ^ 10 * P.radius g), g), parts y)
/-- The values of an attempt of the programs, for the entry `e`, the kept direction `f` and the word `v` of the radius. -/
def programShown (P : RowRoutine ρ R) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (base : PMF Nonce) (w : Entry → Twist R)
    (c : Entry → ℤ × Pair → Option Chal) (e : Entry) (f : P.Fixed) (v : Word 128) : PMF (Entry × (ℤ × Pair) × ℤ) :=
  let g := P.draw f (w e).word (e.shell (w e)) v; let r := round (2 ^ 10 * P.radius g)
  (programAt P A x κ base (fun y => c e (r, y)) g).map fun y => (e, (r, y.1), y.2)

theorem mem_listWith {P : RowRoutine ρ R} {law} {p} (h : p ∈ (listWith P law κ).support) : p.1.κ = κ ∧ ∃ z ∈ law.support, p.2 = P.fix z := by
  obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨j, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨j', -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  exact ⟨rfl, z, hz, rfl⟩

theorem shows_clean (P : RowRoutine ρ R) (law base) (committed : Mat → Pair → Entry × P.Fixed → Twist R → PMF ((ℤ × P.Latent) × Pair))
    (w : Entry → Twist R) (c)
    (h : ∀ p ∈ (listWith P law κ).support, ∀ w, committed A x p w = commitWith P base A x p w) :
    RowDraws.shows (ρ := ρ) { P.draws with listed := listWith P law, committed } A x κ w c =
      (Common.unif (ZMod 32 × ZMod 32)).bind fun j => law.bind fun z => (Common.unif (Word 128)).bind
        (programShown P A x κ base w c ⟨κ, fun t => round (2 ^ 12 * P.direction (P.fix z) t), j.1, j.2⟩ (P.fix z)) := by
  show ((listWith P law κ).bind fun p => (committed A x p (w p.1)).bind fun d =>
    ((c p.1 (d.1.1, d.2)).elim (pure 0) (P.draws.scored x p.1.κ d.1.2)).bind fun n => pure (p.1, (d.1.1, d.2), n)) = _
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean_bind, mean_unif_prod]
  refine (mean_congr _ fun p hp => by rw [h p hp]).trans ?_
  simp only [listWith, commitWith, programShown, programAt, mean_bind, mean_bind', mean_pure', mean_map]
  rw [mean_comm]
  refine congrArg _ (funext fun j => ?_)
  rw [mean_comm]

theorem priced_of (hC : Chains) (hD : DirectionPart) (hR : RadiusPart) (hS : ScorePart) (hK : KeyPart) (hG : RegularRare) : Priced := by
  intro ρ row R P e e0 e1 meets A x κ even pass
  have a1 : (1 : ℝ) < 16384 := by norm_num
  obtain ⟨good, behind, f, rare, hb, hf, near⟩ := hD (fun z => P.direction (P.fix z)) meets.direction
  obtain ⟨M, fills, keyed⟩ := meets.keyed x κ pass
  obtain ⟨lift, key, shapes⟩ := hK ρ row x κ pass
  obtain ⟨sh, pos⟩ := shapes A M even fills
  have hN := reads_nonce row even pass
  have cut : P.base.toOuterMeasure {n | ¬ ρ.Regular x n} ≤ .ofReal (2 * 2⁻¹ ^ 229) :=
    event_le_of_renyi meets.base ((mul_le_mul_of_nonneg_left (Glaze.Proof.two_rpow_le 81 (by norm_num)) (by norm_num)).trans
      (by norm_num)) 229 (by norm_num) ((hG ρ row x).trans_eq (by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]))
  have base := renyi_given_rare meets.base cut
  have reg {n} (h : n ∈ (given P.base (ρ.Regular x)).support) := mem_given (by positivity) (by norm_num) cut h
  have r1 : (2 : ℝ) ^ (-209.2 : ℝ) ≤ 0.8706 * 2⁻¹ ^ 209 := by
    rw [show (-209.2 : ℝ) = -0.2 - (209 : ℕ) by norm_num, split_rpow]
    exact mul_le_mul_of_nonneg_right (rpow_le_of 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by positivity)
  have long {z} (h : z ∈ (given words good).support) :=
    let m := mem_given (by positivity) (r1.trans_lt (by norm_num)) rare h; near z m.1 m.2
  refine ⟨listWith P (given words good), fun A x' p w => if p ∈ (listWith P (given words good) κ).support then
    commitWith P (given P.base (ρ.Regular x)) A x' p w else P.draws.committed A x' p w, 2 ^ (-209.2 : ℝ), 2⁻¹ ^ 227,
    (add_le_add_left r1 _).trans (by norm_num), ?_, fun p w => ?_, fun w c fit => ?_⟩
  · refine (statDist_bind_left words _ _).trans ((statDist_comm ..).trans_le ((statDist_given ..).trans ?_))
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) rare
  · by_cases hp : p ∈ (listWith P (given words good) κ).support
    swap; · exact (congrArg _ (if_neg hp)).trans_le ((statDist_self _).trans_le (by positivity))
    refine (congrArg _ (if_pos hp)).trans_le ?_
    obtain ⟨⟨_, a, j, j'⟩, f⟩ := p
    obtain ⟨rfl, z, hz, rfl⟩ := mem_listWith hp
    refine statDist_bind_right _ fun v _ => (statDist_bind_left ..).trans (statDist_cut cut ?_)
    exact kept_often sh pos _ (by positivity) base_le ((pow_le_pow_left₀ e0 e1 2).trans (by norm_num)) base
      fun n hn => (keyed z w.word _ (shell_lt ..) v (long hz).1).1 n (reg hn).1 (reg hn).2
  refine (congrArg₂ _ (shows_clean P _ _ _ w c fun p hp w => if_pos hp) (exactForm ρ row R A x κ w c even pass)).trans_le ?_
  refine renyi_bind_right a1 _ fun j _ => (hC _ _ _ _ _ _ _ _ _ _
    (fun _ => .ofReal (exp (16383 * (cost e (2.12 * 2⁻¹ ^ 64) + 2 ^ (-86.5 : ℝ) + 2⁻¹ ^ 92)))) a1 hb (reads_direction hN w c j)
    measurable_const fun z hz => (long hz).2.mono fun u ⟨u1, u2, u3⟩ => ?_).trans ?_
  swap
  · rw [lintegral_mul_const _ (hb.2.1.pow_const _)]
    refine (mul_le_mul_left hf _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← mul_add, show (16384 - 1 : ℝ) = 16383 by norm_num]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (cost_near e0) (by norm_num)))
  simp only [funext u2]
  generalize (⟨κ, fun t => round (2 ^ 12 * P.direction (P.fix z) t), j.1, j.2⟩ : Entry) = E
  have hs : E.shell (w E) < 63 := shell_lt ..
  have := within_prob hs
  obtain ⟨out, rad⟩ := hR _ hs
  obtain ⟨behind', f', hb', f2, hf', near'⟩ := rad _ (meets.radius (P.fix z) (w E).word _ hs)
  refine (hC _ _ _ _ _ _ _ _ _ _ _ a1 hb' (reads_radius hN w c E u)
    (measurable_const.add (measurable_const.indicator measurableSet_Icc.compl)) fun v _ => (near' v).mono fun r ⟨r0, r1, r2, r3⟩ => ?_).trans
    (lintegral_price hb'.2.1 measurableSet_Icc.compl out f2 (by positivity) (cost_nonneg ..) hf')
  obtain ⟨centre, score⟩ := keyed z (w E).word _ hs v (long hz).1
  have move := move_le (R.exact (w E).word) u1 (norm_directionAt (long hz).1) u3 r0 r1 r3
  have step {μ} μ1 move := renyi_programAt (μ := μ) (g₀ := r • R.exact (w E).word u) hS sh lift key base e0 e1 μ1 move
    (fun n hn => centre n (reg hn).1 (reg hn).2) score (c := fun y => c E (round (2 ^ 10 * r), y)) fun y => fit _ _
  rw [programShown, shownAt, ← r2]
  refine (renyi_map a1 ..).trans ?_
  split_ifs at move with m
  · exact le_add_right (step (by norm_num) move)
  · refine (step le_rfl move).trans ((ENNReal.ofReal_le_ofReal (cost_far e0 e1)).trans ?_)
    rw [Pi.add_apply, Set.indicator_of_mem (Set.mem_compl m), ENNReal.ofReal_add zero_le_one (by positivity)]
    exact add_le_add_left (ENNReal.ofReal_le_ofReal (one_le_exp (mul_nonneg (by norm_num) (cost_nonneg ..)))) _

end Glaze.Game.Fixed
