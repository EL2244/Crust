import Pingo.Robust.Statement.Design
import Pingo.Robust.Proof.Attempts.Turns
import Pingo.Scores.Proof.Cheaters
import Pingo.Bound.Proof.Size.Cells
import JointTest.Witness.Toy
import Common.Tools.RingRot
/-! # Two rules of the game on attempts are needed

Exponents are fixed before the toss, and a signer is audited or scores, never both. -/
noncomputable section
namespace Pingo.Robust.Witness.Design
open Common Common.KeyOnly Classical Real MeasureTheory JointTest Pingo.Relation
open Finset hiding image
open Glaze (projLaw)
open scoped ENNReal RealInnerProductSpace

/-! ## The exponent of a cheater -/
/-- A constant `κ` and a direction along the first axis. -/
def plain (κ : ℤ) : Early := ⟨fun t => if t = 0 then κ else 0, fun | .dir t => if t = 0 then 2 ^ 13 else 0 | .u => 0⟩
theorem spin_plain (c : Chal) (κ : ℤ) (k : Fin 256) : spin c (Relation.whole (plain κ).kappa) k = c k * κ := by
  rw [spin, sum_eq_single 0 (fun e _ he => ?_) (by simp)]
  · simp [Relation.whole, plain]
  · have : e.val ≠ 0 := fun z => he (Fin.ext z)
    have := e.2
    simp only [Relation.whole, plain, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> omega
theorem spin_sq {c : Chal} (h : Fit c) (κ : ℤ) : ∑ k, spin c (Relation.whole (plain κ).kappa) k ^ 2 = 49 * κ ^ 2 := by
  simp only [spin_plain, mul_pow, ← sum_mul, h.1]
theorem back_half (c : Chal) : back 256 c = -c := by
  have : ∀ k : Fin (1 * 256), Negacyclic.flip (-256) 1 k = true ∧ Negacyclic.shiftE (-256) 1 k = k := by decide +kernel
  exact funext fun k => by rw [back, Negacyclic.rot_apply, (this k).1, (this k).2]; rfl
theorem norm_key (r : Coin.Row) {c : Chal} (h : Fit c) (κ : ℤ) :
    ‖Relation.real (keyOf r c (plain κ).kappa)‖ ^ 2 = (49 * κ ^ 2 + Int.sqrt (r.Bt ^ 2 - 49 * κ ^ 2) ^ 2 : ℤ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, ← spin_sq h]
  simp only [Relation.real, keyOf, padOf, Fin.snoc_castSucc, Fin.snoc_last]; push_cast; rfl
theorem pads : ∀ r ∈ rows, let κ : ℤ := r.Bt / 7; let p := Int.sqrt (r.Bt ^ 2 - 49 * κ ^ 2)
    49 * κ ^ 2 ≤ r.Bt ^ 2 ∧ 10 ^ 4 * p ^ 2 ≤ 49 * κ ^ 2 ∧ 0 < κ ∧ 9801 * r.Bt ^ 2 ≤ 10 ^ 4 * (49 * κ ^ 2) := by decide +kernel
theorem proj_pos {u : ℝ} (h : u < 1) : 0 < projLaw 256 1 (Set.Ioi u) := by
  rw [Bound.Size.proj_apply measurableSet_Ioi]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (inv_pos.2 (Bound.Size.wallis_pos _))).ne' (ne_of_gt ?_)
  rw [setLIntegral_pos_iff (by fun_prop)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioo (max u (-1)) 1) fun x hx => ?_)
  · simpa using h
  · obtain ⟨a, b⟩ := max_lt_iff.1 hx.1
    exact ⟨(ENNReal.ofReal_pos.2 (pow_pos (by nlinarith [hx.2]) _)).ne', a, b, hx.2⟩

/-- **Control: exponents precede the toss.** On each of the three rows, at each admissible challenge and under an exact rotation, some proper entries of nearly
full stretch have this property. At each exponent that is fixed before the toss, the cosine `ω` passes a value `u` with its due chance. If the exponent is
chosen from 0 and 256 after the rotation, it passes each `u` from 0.01 on with twice this chance, and the mean of a rising function of `ω` doubles, apart from its value at
0.01. The extreme score `m⁺` rises with `ω`, so the bound on the lack rests on this order. -/
theorem late_turn : ∀ r ∈ rows, ∀ c, Fit c → ∀ (T : Type) [MeasurableSpace T] τ rot, Scores.Exact T τ rot →
    ∃ (x : Early) (a : T → ZMod 512), (∀ b, x.Proper r (back b c) ∧ 0.99 ≤ x.nu r (back b c)) ∧ (∀ u, 0.01 ≤ u → u < 1 →
      0 < projLaw 256 1 (Set.Ioi u) ∧ (∀ b, τ {t | u < x.omega r (back b c) (rot t)} = projLaw 256 1 (Set.Ioi u)) ∧
      τ {t | u < x.omega r (back (a t) c) (rot t)} = 2 * projLaw 256 1 (Set.Ioi u)) ∧
      ∀ G : ℝ → ℝ≥0∞, Monotone G → 2 * ∫⁻ u, G u ∂projLaw 256 1 ≤ ∫⁻ t, G (x.omega r (back (a t) c) (rot t)) ∂τ + G 0.01 := by
  intro r hr c hc T _ τ rot ex
  obtain ⟨p1, p2, p3, p4⟩ := pads r hr
  set κ : ℤ := r.Bt / 7
  set p := Int.sqrt (r.Bt ^ 2 - 49 * κ ^ 2) with hp
  let x := plain κ
  let ω (b : ZMod 512) (t : T) := x.omega r (back b c) (rot t)
  let K (b : ZMod 512) := Relation.real (keyOf r (back b c) x.kappa)
  have fit (b) : Fit (back b c) := (Proof.turns b).2.1 c hc
  have p2' : (10 ^ 4 * p ^ 2 : ℝ) ≤ 49 * κ ^ 2 := by exact_mod_cast p2
  have p3' : (0 : ℝ) < κ := by exact_mod_cast p3
  have nK (b) : ‖K b‖ ^ 2 = 49 * κ ^ 2 + p ^ 2 := (norm_key r (fit b) κ).trans (by push_cast; rfl)
  have pos (b) : 0 < ‖K b‖ := (norm_nonneg _).lt_of_ne fun z => by have := nK b; rw [← z] at this; nlinarith [sq_nonneg (p : ℝ)]
  have := ex.1
  have law (b) : MeasurePreserving (ω b) τ (projLaw 256 1) :=
    Scores.Proof.preserving_cosine (n := 256) ex.2.1 ex.2.2 (Scores.Proof.norm_unit _) (Scores.Proof.norm_unit _)
  have apart (t) : ω 0 t + ω 256 t ≤ 0.02 := by
    have same : ‖K 256‖ = ‖K 0‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((nK _).trans (nK _).symm)
    have sum : ‖K 0 + K 256‖ ^ 2 = 4 * p ^ 2 := by
      have z (b) : padOf r (back b c) x.kappa = p := by rw [padOf, spin_sq (fit b)]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [K, Relation.real, keyOf, z, PiLp.add_apply, Fin.snoc_castSucc, Fin.snoc_last]
      simp only [x, spin_plain, back_half, show back 0 c = c from rot_zero (n := 1) c, Pi.neg_apply]
      push_cast; simp; ring
    have small : ‖K 0 + K 256‖ ≤ 0.02 * ‖K 0‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, sum, nK]; nlinarith [sq_nonneg (p : ℝ)]
    have u (b) : unit (K b) = ‖K b‖⁻¹ • K b := if_neg (norm_pos_iff.1 (pos b))
    show -⟪unit (K 0), _⟫ + -⟪unit (K 256), _⟫ ≤ _
    rw [← neg_add, ← inner_add_left, u, u, same, ← smul_add]
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [LinearIsometryEquiv.norm_map, Scores.Proof.norm_unit, mul_one, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (pos 0), mul_comm]
    exact small
  refine ⟨x, fun t => if ω 256 t ≤ ω 0 t then 0 else 256, fun b => ⟨⟨by simp [x, plain, Early.a, apply_ite (· ^ 2)], (spin_sq (fit b) κ).trans_le p1⟩, ?_⟩,
    fun u u0 u1 => ⟨proj_pos u1, fun b => (law b).measure_preimage measurableSet_Ioi.nullMeasurableSet, ?_⟩, fun G hG => ?_⟩
  · have B0 : (0 : ℝ) < r.Bt := by exact_mod_cast (show 0 < r.Bt by omega)
    have p4' : (9801 * r.Bt ^ 2 : ℝ) ≤ 10 ^ 4 * (49 * κ ^ 2) := by exact_mod_cast p4
    have na : ‖Relation.real x.a‖ = 2 ^ 13 := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [Relation.real, x, plain, Early.a, apply_ite (· ^ 2), apply_ite (Int.cast (R := ℝ))]; norm_num)
    rw [Early.nu, na, mul_comm, mul_div_mul_left _ _ (by positivity), le_div_iff₀ B0]
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [mul_pow, nK]; nlinarith [sq_nonneg (p : ℝ)]
  · have e : {t | u < ω (if ω 256 t ≤ ω 0 t then 0 else 256) t} = ω 0 ⁻¹' Set.Ioi u ∪ ω 256 ⁻¹' Set.Ioi u := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_Ioi]
      split_ifs with h
      · exact ⟨.inl, fun o => o.elim id (·.trans_le h)⟩
      · exact ⟨.inr, fun o => o.elim (·.trans (not_le.1 h)) id⟩
    have d : Disjoint (ω 0 ⁻¹' Set.Ioi u) (ω 256 ⁻¹' Set.Ioi u) := Set.disjoint_left.2 fun t (a : u < _) (b : u < _) => by linarith [apart t]
    rw [e, measure_union d ((law 256).measurable measurableSet_Ioi), (law 0).measure_preimage measurableSet_Ioi.nullMeasurableSet,
      (law 256).measure_preimage measurableSet_Ioi.nullMeasurableSet, two_mul]
  · rw [two_mul, ← mul_one (G 0.01), ← measure_univ (μ := τ), ← lintegral_const, ← lintegral_add_right _ measurable_const]
    nth_rw 1 [← (law 0).lintegral_comp hG.measurable]
    rw [← (law 256).lintegral_comp hG.measurable, ← lintegral_add_left (f := fun t => G (ω 0 t)) (hG.measurable.comp (law 0).measurable)]
    refine lintegral_mono fun t => ?_
    have := apart t
    show G (ω 0 t) + G (ω 256 t) ≤ G (ω (if ω 256 t ≤ ω 0 t then 0 else 256) t) + _
    split_ifs with h
    · exact add_le_add_right (hG (by linarith)) _
    · exact (add_comm _ _).trans_le (add_le_add_right (hG (by linarith)) _)

/-! ## Nonce and score of one signer -/
section Toy
open JointTest.Witness JointTest.Proof
/-- The nonce of a signer together with its score at the challenge `c`. -/
def both (T : Test) (κ : T.Known) (k : Key) (A : T.Team) (i : T.Member) (tw : T.Twist) (c : Chal) : PMF (Pair × ℤ) := do
  let d ← T.draw κ k A i tw; pure (d.2, (← T.score κ k A i d.1 c).1)
/-- The chance that the toy keeps a nonce. -/
abbrev keep (s : RealPair) (y : Pair) : ℝ≥0∞ := 32⁻¹ * .ofReal (densR Witness.dev (-s) y / densR Witness.dev 0 y)
theorem both_toy (k : Key) (i : Fin 2) (c) : both toy () k () i () c = scored k.1.2 (keep (shifted c (half k.2))) := ext_mean fun g => by
  simp only [both, toy, scored, mean_bind', mean_bind, mean_map, mean_pure']

theorem toy_apart {k : Key} (g : good () k) (tw) (c : Both → Chal) (y : Both → Pair) (v : ℤ) : toy.joint () k () tw c (y, v, true) ≤
    .ofReal (1 + 1 / 2 ^ 100) ^ 2 * (∏ i, inside (image k.1.2 (y i))) * toy.top () v *
      indep (fun i : Both => onCoset' k.1.2 (-shifted (c i) (half k.2)) (image k.1.2 (y i))) y := by
  have e := (congrFun (congrArg DFunLike.coe (joint_eq (p := 32⁻¹) (keep := keep) () () k tw c)) (y, v, true)).trans
    (map_pairs _ (fun n : Both → ℤ => (∑ i, n i, true)) y (v, true))
  simp only [scored_apply, Prod.mk.injEq, and_true] at e
  refine e.trans_le ?_
  rw [indep_apply]
  by_cases hv : v = 0
  · have one (i : Both) : nonce k.1.2 (y i) * min (keep (shifted (c i) (half k.2)) (y i)) 1 ≤ .ofReal (1 + 1 / 2 ^ 100) * inside (image k.1.2 (y i)) * 32⁻¹ *
        onCoset' k.1.2 (-shifted (c i) (half k.2)) (image k.1.2 (y i)) (y i) := by
      rw [nonce_apply]
      calc _ ≤ E ^ 2 * inside (image k.1.2 (y i)) * onCoset' k.1.2 0 (image k.1.2 (y i)) (y i) * keep (shifted (c i) (half k.2)) (y i) :=
            mul_le_mul' (mul_le_mul_left ((shows_near g.1).1 _) _) (min_le_left _ _)
        _ = E ^ 2 * inside (image k.1.2 (y i)) * 32⁻¹ * (onCoset' k.1.2 0 (image k.1.2 (y i)) (y i) * _) := by rw [keep]; ring
        _ ≤ E ^ 2 * inside (image k.1.2 (y i)) * 32⁻¹ * (E * _) := mul_le_mul_right (coset_move g.1 _ _ _) _
        _ = E ^ 2 * E * inside (image k.1.2 (y i)) * 32⁻¹ * onCoset' k.1.2 (-shifted (c i) (half k.2)) (image k.1.2 (y i)) (y i) := by ring
        _ ≤ _ := by gcongr; exact E_cube
    rw [hv, votes_zero]
    refine (prod_le_prod' fun i _ => one i).trans_eq ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, Fintype.card_coe]
    rfl
  by_cases hy : ∀ i, nonce k.1.2 (y i) ≠ 0
  · have i0 (i : Both) : inside (image k.1.2 (y i)) ≠ 0 := fun z => hy i <| by
      rw [nonce_apply, nonpos_iff_eq_zero.1 (((shows_near g.1).1 _).trans_eq (by rw [z, mul_zero])), zero_mul]
    rw [show toy.top () v = ⊤ from if_neg hv, ENNReal.mul_top, ENNReal.top_mul]
    · exact le_top
    · exact prod_ne_zero_iff.2 fun i _ => coset_ne g.1 _ _
    · exact mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.2 (by norm_num)).ne') (prod_ne_zero_iff.2 fun i _ => i0 i)
  · obtain ⟨i, hi⟩ := not_forall.1 hy
    rw [ENNReal.tsum_eq_zero.2 fun n => by rw [prod_eq_zero (mem_univ i) (by rw [not_not.1 hi, zero_mul]), zero_mul]]
    exact zero_le
/-- **The premises of the game with turns and audits can be met with a hidden key.** Two signers each hold half of a key of ML-DSA-65 and keep their nonces by
Gaussian rejection. They meet all premises at the factor `1 + 2⁻¹⁰⁰` and the moment one. -/
theorem toy_meets {α : ℝ} (hα : 1 < α) : Meets toy good (Witness.figures α 1) where
  toMeets := toyMeets.1 α hα
  apart _ _ g _ tw c _ := ⟨fun _ _ => 1, fun _ _ => by simp [Witness.figures], fun y v => (toy_apart g tw c y v).trans_eq (mul_one _).symm⟩
  audit _ k _ _ _ _ _ y := by
    refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by norm_num [Witness.figures])))
    have e : ((nonce k.1.2).map fun y => (y, y)).map (·.2) = nonce k.1.2 := ext_mean fun g => by rw [mean_map, mean_map]
    exact congrFun (congrArg DFunLike.coe e) y

theorem moments {A : Mat} (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A) (s : RealPair) (a : ℕ) :
    let m := mean (nonce A) fun y => .ofReal ((densR Witness.dev (-s) y / densR Witness.dev 0 y) ^ a)
    let x := exp (a * (a - 1) / 2 * len Witness.dev s)
    .ofReal (x * (1 - 1 / 2 ^ 108)) ≤ m ∧ m ≤ .ofReal (x * (1 + 1 / 2 ^ 108)) := by
  intro m x
  have split : m = mean (shows A) fun w => .ofReal x * (mass A Witness.dev (0 + (a : ℝ) • (-s - 0)) w * (mass A Witness.dev 0 w)⁻¹) := by
    have one (y : Pair) (u : ℝ≥0∞) : u = ∑ w, ind (image A y = w) * u := by
      rw [sum_eq_single (image A y) (fun w _ h => by rw [ind_neg h.symm, zero_mul]) (by simp), ind_pos rfl, one_mul]
    refine (mean_congr _ fun y _ => one y _).trans ?_
    rw [mean_sum, mean, tsum_fintype]
    refine sum_congr rfl fun w _ => (mean_nonce hA w _).trans (congrArg _ ?_)
    have := moment d1 d2 a 0 (-s) w (mass_ne hA 0 w).1
    rw [sub_zero, len_neg] at this
    simpa only [ENNReal.rpow_natCast, ENNReal.ofReal_pow (div_pos (densR_pos d1 d2 _ _) (densR_pos d1 d2 _ _)).le, sub_zero] using this
  rw [split, ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_mul (exp_pos _).le]
  refine ⟨le_mean _ fun w _ => mul_le_mul_right ?_ _, mean_le _ fun w _ => mul_le_mul_right (near hA _ _ w).1 _⟩
  refine le_trans (le_of_eq (mul_one _).symm) ((mul_le_mul_right (near hA (0 + (a : ℝ) • (-s - 0)) 0 w).2 _).trans ?_)
  rw [← mul_assoc, E, ← ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by norm_num))
theorem gap {x : ℝ} (h : 0 ≤ x) : 32 + (4 * x ^ 3 + 2 * x ^ 1) ≤
    32 * (max (min (x / 32) 1) (1 / 32) + max (1 - min (x / 32) 1) (31 / 32)) + (x ^ 4 + 5 * x ^ 2) := by
  have a := le_max_left (min (x / 32) 1) (1 / 32); have b := le_max_right (min (x / 32) 1) (1 / 32)
  have c := le_max_left (1 - min (x / 32) 1) (31 / 32); have d := le_max_right (1 - min (x / 32) 1) (31 / 32)
  rcases le_total 2 x with l | l
  · nlinarith [mul_nonneg (sq_nonneg (x - 1)) (mul_nonneg h (sub_nonneg.2 l))]
  rw [min_eq_left (by linarith)] at *
  rcases le_total 1 x with m | m
  · nlinarith [mul_nonneg (sub_nonneg.2 m) (sub_nonneg.2 l), sq_nonneg ((x - 1) ^ 2)]
  · nlinarith [mul_nonneg (sub_nonneg.2 m) h, sq_nonneg ((x - 1) ^ 2)]

/-- **Control: audited or scored, never both.** In the design above the nonce alone, and images with the summed score, lie within `1 + 2⁻¹⁰⁰` for each signer of distributions that read no key.
For nonce and score of one signer together, a distribution that reads only matrix and challenge needs a factor of at least `1 + 2⁻²³` to cover all good keys. -/
theorem both_shown {A : Mat} (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A) {c : Chal} (hc : Fit c) (ρ : Rho) (i : Fin 2)
    (ν : PMF (Pair × ℤ)) (K : ℝ≥0∞) (h : ∀ s, good () ((ρ, A), s) → RatioLe K (both toy () ((ρ, A), s) () i () c) ν) :
    .ofReal (1 + 1 / 2 ^ 23) ≤ K := by
  let s := shifted c (half flatKey)
  let x (y : Pair) := densR Witness.dev (-s) y / densR Witness.dev 0 y
  have x0 (y) : 0 ≤ x y := (div_pos (densR_pos d1 d2 _ _) (densR_pos d1 d2 _ _)).le
  have h0 := h 0 ⟨hA, by simp [size], by simp [size]⟩
  have h1 := h flatKey ⟨hA, size_le_iff_abs.2 fun _ => by simp [flatKey], size_le_iff_abs.2 fun i => by simp only [flatKey]; split_ifs <;> norm_num⟩
  have z : shifted c (half 0) = 0 := by
    rw [show half 0 = 0 from Prod.ext (funext fun _ => by simp [half, JointTest.real]) (funext fun _ => by simp [half, JointTest.real])]
    exact Prod.ext (scale_zero _) (scale_zero _)
  have i32 : (32⁻¹ : ℝ≥0∞) = .ofReal (1 / 32) := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have k0 (y) : min (keep 0 y) 1 = .ofReal (1 / 32) := by
    rw [keep, neg_zero, div_self (densR_pos d1 d2 _ _).ne', ENNReal.ofReal_one, mul_one, min_eq_left (by simp), i32]
  have k1 (y) : min (keep s y) 1 = .ofReal (min (x y / 32) 1) := by
    rw [keep, i32, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_min, ENNReal.ofReal_one, mul_comm, mul_one_div]
  replace h0 := both_toy _ i c ▸ h0; replace h1 := both_toy _ i c ▸ h1
  have each (y : Pair) : nonce A y * .ofReal (max (min (x y / 32) 1) (1 / 32) + max (1 - min (x y / 32) 1) (31 / 32)) ≤ K * (ν (y, 0) + ν (y, 1)) := by
    have a := h0 (y, 0); have b := h0 (y, 1); have a' := h1 (y, 0); have b' := h1 (y, 1)
    simp only [scored_apply, vote_zero, vote_one, z, k0] at a b a' b'
    rw [k1] at a' b'
    have p : 0 ≤ min (x y / 32) 1 := le_min (div_nonneg (x0 y) (by norm_num)) zero_le_one
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ p] at b'
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num), show (1 - 1 / 32 : ℝ) = 31 / 32 by norm_num] at b
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_max, ENNReal.ofReal_max, mul_add, mul_add, mul_max, mul_max]
    exact add_le_add (max_le a' a) (max_le b' b)
  have total : ∑' y, (ν (y, 0) + ν (y, 1)) ≤ 1 := by
    refine le_trans ?_ (ENNReal.tsum_prod'.symm.trans ν.tsum_coe).le
    exact ENNReal.tsum_le_tsum fun y => (sum_pair zero_ne_one (f := fun n => ν (y, n))).ge.trans (ENNReal.sum_le_tsum _)
  have top := (ENNReal.tsum_le_tsum each).trans (ENNReal.tsum_mul_left.trans_le (mul_le_of_le_one_right' total))
  have pt (y : Pair) : .ofReal 32 + (.ofReal 4 * .ofReal (x y ^ 3) + .ofReal 2 * .ofReal (x y ^ 1)) ≤ .ofReal 32 *
      .ofReal (max (min (x y / 32) 1) (1 / 32) + max (1 - min (x y / 32) 1) (31 / 32)) + (.ofReal (x y ^ 4) + .ofReal 5 * ENNReal.ofReal (x y ^ 2)) := by
    have g := gap (x0 y); have p := x0 y
    generalize x y = u at g p
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    exact ENNReal.ofReal_le_ofReal g
  have m := mean_mono (nonce A) fun y _ => pt y
  simp only [mean_add, mean_mul, mean_const] at m
  have l : len Witness.dev s = 6 / 10 ^ 6 := len_flat hc
  have m1 := (moments hA s 1).1; have m2 := (moments hA s 2).2; have m3 := (moments hA s 3).1; have m4 := (moments hA s 4).2
  rw [l] at m1 m2 m3 m4
  replace m := ((add_le_add_right (add_le_add (mul_le_mul_right m3 _) (mul_le_mul_right m1 _)) _).trans m).trans
    (add_le_add (mul_le_mul_right top _) (add_le_add m4 (mul_le_mul_right m2 _)))
  rcases eq_or_ne K ⊤ with rfl | fin
  · exact le_top
  rw [← ENNReal.ofReal_toReal fin] at m ⊢
  have K0 := ENNReal.toReal_nonneg (a := K)
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at m
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at m ⊢
  have e2 := exp_bound_div_one_sub_of_interval (x := 6 / 10 ^ 6) (by norm_num) (by norm_num)
  have e4 := exp_bound_div_one_sub_of_interval (x := 36 / 10 ^ 6) (by norm_num) (by norm_num)
  have e3 := add_one_le_exp (18 / 10 ^ 6 : ℝ)
  norm_num at m e2 e3 e4 ⊢
  linarith
end Toy

end Pingo.Robust.Witness.Design
