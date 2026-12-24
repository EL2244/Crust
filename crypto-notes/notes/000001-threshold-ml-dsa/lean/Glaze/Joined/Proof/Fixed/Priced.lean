import Glaze.Centred.Game.Proof.Fixed.Tools
import Glaze.Centred.Game.Proof.Fixed.DirectionPart
import Glaze.Centred.Game.Proof.Fixed.Radius
import Glaze.Centred.Game.Proof.Fixed.ShortRare
import Glaze.Centred.Game.Proof.Fixed.DeepRare
import Glaze.Joined.Proof.Fixed.Step
/-! # The price of one attempt from its parts -/
noncomputable section
namespace Glaze.Game.Joined.Fix
open Common hiding Vec
open MeasureTheory Classical JointTest JointTest.Proof Real Finset
open Fixed (words move_le norm_directionAt lintegral_price rpow_le_of le_rpow_of event_le_of_renyi renyi_given_rare mem_given statDist_cut kept_often base_le)
open Fixed.Latent (radiusAt_mem)
open Prem (within_prob shell_lt)
open scoped ENNReal Matrix RealInnerProductSpace
variable {L : Line} {R : Rotation} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} {e : ℝ}

theorem cost_nonneg (e μ : ℝ) : 0 ≤ cost e μ := add_nonneg (div_nonneg (by positivity) (by norm_num)) (by positivity)

theorem cost_far (e0 : 0 ≤ e) (e1 : e ≤ 2⁻¹ ^ 42) : exp (16383 * cost e (1.001 * 2⁻¹ ^ 57)) ≤ 1 + 16383 * 2⁻¹ ^ 73 := by
  have a : (2 : ℝ) ^ (-81.4 : ℝ) ≤ 2⁻¹ ^ 81 := Glaze.Proof.two_rpow_le 81 (by norm_num)
  have b : (2 : ℝ) ^ (-88.5 : ℝ) ≤ 2⁻¹ ^ 88 := Glaze.Proof.two_rpow_le 88 (by norm_num)
  have c : cost e (1.001 * 2⁻¹ ^ 57) ≤ 2⁻¹ ^ 74 := by
    unfold cost
    refine le_trans (b := (2⁻¹ ^ 81 + 2⁻¹ ^ 200 + 64 * (2⁻¹ ^ 42 + 53666 * (1.001 * 2⁻¹ ^ 57)) ^ 2 + 2⁻¹ ^ 92) / (1 - 2⁻¹ ^ 9) +
      (1.01 * 2 ^ 42 * (2⁻¹ ^ 65 + 0.18 * (1.001 * 2⁻¹ ^ 57)) ^ 2 + 2⁻¹ ^ 88)) ?_ (by norm_num)
    gcongr
  refine (exp_le_exp.2 (mul_le_mul_of_nonneg_left c (by norm_num))).trans ?_
  have := (abs_le.1 (abs_exp_sub_one_le (x := 16383 * 2⁻¹ ^ 74) (by norm_num [abs_of_pos]))).2
  rw [abs_of_pos (by positivity)] at this
  linarith [show (2⁻¹ : ℝ) ^ 73 = 2 * 2⁻¹ ^ 74 by norm_num]

theorem cost_near (e0 : 0 ≤ e) : 2 ^ (-86.7 : ℝ) + (cost e (2.12 * 2⁻¹ ^ 64) + 2 ^ (-86.5 : ℝ) + 2⁻¹ ^ 92) ≤ Game.price e := by
  have a := rpow_le_of (x := -0.7) (y := 0.6156) 10 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := rpow_le_of (x := -0.5) (y := 0.7072) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := le_rpow_of (x := -0.26) (y := 0.835) 50 13 (by norm_num) (by norm_num) (by norm_num)
  have f := rpow_le_of (x := -0.4) (y := 0.7579) 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := le_rpow_of (x := -0.2) (y := 0.87) 5 1 (by norm_num) (by norm_num) (by norm_num)
  unfold cost Game.price
  rw [show (-47.2 : ℝ) = -0.2 - (47 : ℕ) by norm_num, show (-81.26 : ℝ) = -0.26 - (81 : ℕ) by norm_num,
    show (-86.7 : ℝ) = -0.7 - (86 : ℕ) by norm_num, show (-81.4 : ℝ) = -0.4 - (81 : ℕ) by norm_num,
    show (-86.5 : ℝ) = -0.5 - (86 : ℕ) by norm_num, show (-88.5 : ℝ) = -0.5 - (88 : ℕ) by norm_num]
  simp only [Fixed.split_rpow]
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

/-! ## The cleaned draws -/
/-- The first draw, with the words from `law`. -/
def listWith (P : RowRoutine L.toRow R) (law : PMF (Fin 257 → Word 192)) (κ : Fin 128 → ℤ) : PMF (Entry × P.Fixed) := do
  let f := P.fix (← law)
  pure (⟨κ, fun t => round (2 ^ 12 * P.direction f t), 1, ← Common.unif _, ← Common.unif _⟩, f)
/-- The second draw, with `n₀` from `base`. -/
def commitWith (P : RowRoutine L.toRow R) (base : PMF Nonce) (A : Mat) (x : Pair) (p : Entry × P.Fixed) (w : Twist R) :
    PMF ((ℤ × P.Latent) × Pair) := do
  let g := P.draw p.2 w.1.word (p.1.shell w) (← Common.unif _)
  let y ← programNonce (images A) base (P.centre x p.1.κ g) (P.keep x p.1.κ g)
  pure ((round (2 ^ 10 * P.radius g), g), parts y)
/-- The values of an attempt of the programs, for the entry `e`, the kept direction `f` and the word `v` of the radius. -/
def programShown (P : RowRoutine L.toRow R) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (base : PMF Nonce) (w : Entry → Twist R)
    (c : Entry → ℤ × Pair → Option Chal) (e : Entry) (f : P.Fixed) (v : Word 128) : PMF (Entry × (ℤ × Pair) × ℤ) :=
  let g := P.draw f (w e).1.word (e.shell (w e)) v; let r := round (2 ^ 10 * P.radius g)
  (programAt P A x κ base (fun y => c e (r, y)) g).map fun y => (e, (r, y.1), y.2)

theorem mem_listWith {P : RowRoutine L.toRow R} {law} {p} (h : p ∈ (listWith P law κ).support) : p.1.κ = κ ∧ ∃ z ∈ law.support, p.2 = P.fix z := by
  obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨j, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨j', -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  exact ⟨rfl, z, hz, rfl⟩

theorem shows_clean (P : RowRoutine L.toRow R) (law base) (committed : Mat → Pair → Entry × P.Fixed → Twist R → PMF ((ℤ × P.Latent) × Pair))
    (w : Entry → Twist R) (c)
    (h : ∀ p ∈ (listWith P law κ).support, ∀ w, committed A x p w = commitWith P base A x p w) :
    LineDraws.shows { signing P with listed := listWith P law, committed } A x κ w c =
      (Common.unif (ZMod 32 × ZMod 32)).bind fun j => law.bind fun z => (Common.unif (Word 128)).bind
        (programShown P A x κ base w c ⟨κ, fun t => round (2 ^ 12 * P.direction (P.fix z) t), 1, j.1, j.2⟩ (P.fix z)) := by
  show ((listWith P law κ).bind fun p => (committed A x p (w p.1)).bind fun d =>
    ((c p.1 (d.1.1, d.2)).elim (pure 0) ((signing P).scored x p.1.κ d.1.2)).bind fun n => pure (p.1, (d.1.1, d.2), n)) = _
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean_bind, mean_unif_prod]
  refine (mean_congr _ fun p hp => by rw [h p hp]).trans ?_
  simp only [listWith, commitWith, programShown, programAt, mean_bind, mean_bind', mean_pure', mean_map]
  rw [mean_comm]
  refine congrArg _ (funext fun j => ?_)
  rw [mean_comm]

theorem priced : Priced := by
  have hC := Fixed.chains
  have hD := Fixed.directionPart_of Fixed.normalCells Fixed.shortRare Fixed.deepRare Fixed.swaps Fixed.second
  have hR := Fixed.radiusPart_of Fixed.second
  intro L row R P e e0 e1 meets A x κ even pass
  have a1 : (1 : ℝ) < 16384 := by norm_num
  obtain ⟨good, behind, f, rare, hb, hf, near⟩ := hD (fun z => P.direction (P.fix z)) meets.direction
  obtain ⟨M, fills, keyed⟩ := meets.keyed x κ pass
  obtain ⟨sh, pos⟩ := shapes row pass even fills
  have hN := reads_nonce row even pass
  have cut : P.base.toOuterMeasure {n | ¬ L.Regular x n} ≤ .ofReal (2 * 2⁻¹ ^ 229) :=
    event_le_of_renyi meets.base ((mul_le_mul_of_nonneg_left (Glaze.Proof.two_rpow_le 81 (by norm_num)) (by norm_num)).trans
      (by norm_num)) 229 (by norm_num) ((regularRare row x).trans_eq (by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]))
  have base := renyi_given_rare meets.base cut
  have reg {n} (h : n ∈ (given P.base (L.Regular x)).support) := mem_given (by positivity) (by norm_num) cut h
  have r1 : (2 : ℝ) ^ (-209.2 : ℝ) ≤ 0.8706 * 2⁻¹ ^ 209 := by
    rw [show (-209.2 : ℝ) = -0.2 - (209 : ℕ) by norm_num, Fixed.split_rpow]
    exact mul_le_mul_of_nonneg_right (rpow_le_of 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by positivity)
  have long {z} (h : z ∈ (given words good).support) :=
    let m := mem_given (by positivity) (r1.trans_lt (by norm_num)) rare h; near z m.1 m.2
  refine ⟨listWith P (given words good), fun A x' p w => if p ∈ (listWith P (given words good) κ).support then
    commitWith P (given P.base (L.Regular x)) A x' p w else (signing P).committed A x' p w, 2 ^ (-209.2 : ℝ), 2⁻¹ ^ 227,
    (add_le_add_left r1 _).trans (by norm_num), ?_, fun p w => ?_, fun w c fit => ?_⟩
  · refine (statDist_bind_left words _ _).trans ((statDist_comm ..).trans_le ((statDist_given ..).trans ?_))
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) rare
  · by_cases hp : p ∈ (listWith P (given words good) κ).support
    swap; · exact (congrArg _ (if_neg hp)).trans_le ((statDist_self _).trans_le (by positivity))
    refine (congrArg _ (if_pos hp)).trans_le ?_
    obtain ⟨⟨_, a, d, j, j'⟩, f⟩ := p
    obtain ⟨rfl, z, hz, rfl⟩ := mem_listWith hp
    refine statDist_bind_right _ fun v _ => (statDist_bind_left ..).trans (statDist_cut cut ?_)
    exact kept_often sh pos _ (by positivity) base_le ((pow_le_pow_left₀ e0 e1 2).trans (by norm_num)) base
      fun n hn => (keyed z w.1.word _ (shell_lt ..) v (long hz).1).1 n (reg hn).1 (reg hn).2
  refine (congrArg₂ _ (shows_clean P _ _ _ w c fun p hp w => if_pos hp) (exactForm w c row even pass)).trans_le ?_
  refine renyi_bind_right a1 _ fun j _ => (hC _ _ _ _ _ _ _ _ _ _
    (fun _ => .ofReal (exp (16383 * (cost e (2.12 * 2⁻¹ ^ 64) + 2 ^ (-86.5 : ℝ) + 2⁻¹ ^ 92)))) a1 hb (reads_direction hN w c j)
    measurable_const fun z hz => (long hz).2.mono fun u ⟨u1, u2, u3⟩ => ?_).trans ?_
  swap
  · rw [lintegral_mul_const _ (hb.2.1.pow_const _)]
    refine (mul_le_mul_left hf _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← mul_add, show (16384 - 1 : ℝ) = 16383 by norm_num]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (cost_near e0) (by norm_num)))
  simp only [funext u2]
  generalize (⟨κ, fun t => round (2 ^ 12 * P.direction (P.fix z) t), 1, j.1, j.2⟩ : Entry) = E
  have hs : E.shell (w E) < 63 := shell_lt ..
  have := within_prob hs
  obtain ⟨out, rad⟩ := hR _ hs
  obtain ⟨behind', f', hb', f2, hf', near'⟩ := rad _ (meets.radius (P.fix z) (w E).1.word _ hs)
  refine (hC _ _ _ _ _ _ _ _ _ _ _ a1 hb' (reads_radius hN w c E u)
    (measurable_const.add (measurable_const.indicator measurableSet_Icc.compl)) fun v _ => (near' v).mono fun r ⟨r0, r1, r2, r3⟩ => ?_).trans
    (lintegral_price hb'.2.1 measurableSet_Icc.compl out f2 (by positivity) (cost_nonneg ..) hf')
  obtain ⟨centre, score⟩ := keyed z (w E).1.word _ hs v (long hz).1
  have move := move_le (R.exact (w E).1.word) u1 (norm_directionAt (long hz).1) u3 r0 r1 r3
  have step {μ} μ1 move := renyi_programAt (μ := μ) (g₀ := r • R.exact (w E).1.word u) row pass sh (lift_le row pass) base e0 e1 μ1 move
    (by rw [norm_smul, LinearIsometryEquiv.norm_map, norm_directionAt (long hz).1, mul_one, Real.norm_of_nonneg (radiusAt_mem hs v).1]; linarith [(radiusAt_mem hs v).2])
    (by rw [norm_smul, LinearIsometryEquiv.norm_map, u1, mul_one, Real.norm_of_nonneg r0]; linarith)
    (fun n hn => centre n (reg hn).1 (reg hn).2) score (c := fun y => c E (round (2 ^ 10 * r), y)) fun y => fit _ _
  rw [programShown, shownAt, ← r2]
  refine (renyi_map a1 ..).trans ?_
  split_ifs at move with m
  · exact le_add_right (step (by norm_num) move)
  · refine (step le_rfl move).trans ((ENNReal.ofReal_le_ofReal (cost_far e0 e1)).trans ?_)
    rw [Pi.add_apply, Set.indicator_of_mem (Set.mem_compl m), ENNReal.ofReal_add zero_le_one (by positivity)]
    exact add_le_add_left (ENNReal.ofReal_le_ofReal (one_le_exp (mul_nonneg (by norm_num) (cost_nonneg ..)))) _

end Glaze.Game.Joined.Fix
