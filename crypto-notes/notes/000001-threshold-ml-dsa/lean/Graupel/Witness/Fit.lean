import Graupel.Proof.Fit.Tests
import Graupel.Proof.SignWitKey
import Graupel.Witness.FitSpec
/-! # Graupel: the witness and the controls for the fit of the rejection test -/
noncomputable section
namespace Graupel.Rejection.Fit
open Classical Finset Function Common Matrix Graupel.Rejection.Abstract Graupel.Proof Graupel.Proof.Plan
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
attribute [local irreducible] valueDistribution acceptRate

theorem shiftOccurs : ShiftOccurs := ⟨_, Sign.Wit.unit_keyed, fun Γ hΓ =>
  ⟨_, (dealerCovered _ Γ hΓ _ Sign.cok_chal).2, fun e => by
    obtain ⟨k, hk⟩ := card_pos.1 (Sign.cok_chal.2.2.2.2.ge.trans_lt' (by norm_num : 0 < 49))
    have h := congrFun (congrArg Prod.fst e) (finProdFinEquiv (0, k))
    have t := Sign.Wit.times_unit Sign.Ball.chal 0 k
    rw [← Signer.Gate.scale_part, if_pos rfl] at t
    exact (mem_filter.1 hk).2 (t.symm.trans ((Int.cast_eq_zero (α := ℝ)).1 h))⟩⟩

/-- At zero residues the nonce of the source is zero. -/
theorem x_zero (ε) : blockSource.x (ε, 0) = 0 := by
  have : (fun i : Coordinate => unmixed ((0 : Coordinate → (ZP × ZP) × ZP × ZP) i)) = 0 :=
    funext fun _ => by simp [unmixed, step0, step1, stepMap]
  show rho • Abstract.flip ε (mixing *ᵥ fun i => unmixed ((0 : Coordinate → (ZP × ZP) × ZP × ZP) i)) = 0
  rw [this, mulVec_zero]
  funext i; simp [Abstract.flip]
/-- At a zero nonce, fair tests accept within the relative error of the window. -/
theorem window_zero {V : Type} {A : Tests layout V (Fin P4) (Hidden Coordinate)} (h : Fair blockSource A) (k a l ε) :
    0 < A.P0 k a l * A.g k a l ∧
      |A.pa k a l (ε, 0) - A.P0 k a l * A.g k a l * Real.exp (-(normSq (A.v k a) / (2 * rho ^ 2)))| ≤
        3 / 2 ^ 45 * (A.P0 k a l * A.g k a l * Real.exp (-(normSq (A.v k a) / (2 * rho ^ 2)))) := by
  obtain ⟨b, top, zt, b0, b1, bt, G⟩ := h
  have w := G.window k a l (ε, 0)
  have v := G.v_le k a
  have n : 0 ≤ normSq (A.v k a) := sum_nonneg fun _ _ => sq_nonneg _
  simp only [Tests.theta, Tests.theta', Abstract.logRatio, x_zero, zero_dotProduct, neg_zero, zero_div, zero_sub, abs_zero,
    mul_zero, add_zero, ← mul_assoc, abs_neg] at w
  rw [rho_sq] at w v ⊢
  refine ⟨mul_pos (G.P0_pos ..) (G.g_pos ..), ?_⟩
  simpa only [mul_assoc] using w (by
    rw [abs_of_nonneg (by positivity)]
    have : b ^ 2 ≤ b := by norm_num at b1; nlinarith
    norm_num at v ⊢; linarith) (by
    have : 0 ≤ normSq (A.v k a) / (2 * (120 / 121)) := by positivity
    linarith)

theorem energy_lo {s c} (ne : challengeTimes c s ≠ 0) (k) : 6e-11 ≤ normSq (placed k (challengeTimes c s)) / (2 * rho ^ 2) := by
  have e : 1 ≤ energy c s := by
    refine Int.add_one_le_of_lt (a := 0) (lt_of_le_of_ne (by unfold energy; positivity) fun z => ne ?_)
    have a : ∑ i, scale c s.1 i ^ 2 = 0 ∧ ∑ i, scale c s.2 i ^ 2 = 0 := by
      have : 0 ≤ ∑ i, scale c s.1 i ^ 2 := by positivity
      have : 0 ≤ ∑ i, scale c s.2 i ^ 2 := by positivity
      unfold energy at z; omega
    simp only [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, mem_univ, true_imp_iff, sq_eq_zero_iff] at a
    exact Prod.ext (funext fun i => Int.cast_eq_zero.2 (a.1 i)) (funext fun i => Int.cast_eq_zero.2 (a.2 i))
  have e' : (1 : ℝ) ≤ energy c s := by exact_mod_cast e
  rw [← normSq_co, placed_shift, sq_shift (slots.1 k), step_eq, rho_sq]
  norm_num; linarith
theorem shiftIsRead : ShiftIsRead := fun s Γ c hs hc ne fair => by
  obtain ⟨p, real⟩ := window_zero (meets s Γ hs).1 0 ⟨c, hc⟩ ⟨0, by decide⟩ fun _ => true
  obtain ⟨-, none⟩ := window_zero fair 0 ⟨c, hc⟩ ⟨0, by decide⟩ fun _ => true
  have n : 6e-11 ≤ normSq ((tests s Γ).v 0 ⟨c, hc⟩) / (2 * rho ^ 2) := energy_lo ne 0
  simp only [normSq, zero_pow two_ne_zero, sum_const_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at none
  generalize normSq ((tests s Γ).v 0 ⟨c, hc⟩) / (2 * rho ^ 2) = θ at real n
  generalize (tests s Γ).P0 _ _ _ * _ = m at p real none
  have x : Real.exp (-θ) * (1 + θ) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one, add_comm]; exact Real.add_one_le_exp θ
  have y : Real.exp (-θ) ≤ 1 - 5e-11 := by nlinarith [Real.exp_pos (-θ)]
  nlinarith [(abs_le.1 real).2, (abs_le.1 none).1, mul_le_mul_of_nonneg_left y p.le]

/-- At a nonce whose inner product with the shift is small, fair tests accept within the relative error of the window. -/
theorem window_small {V : Type} {A : Tests layout V (Fin P4) (Hidden Coordinate)} (h : Fair blockSource A) (k a l ξ)
    (hx : (blockSource.x ξ ⬝ᵥ A.v k a) ^ 2 ≤ rho ^ 2 * normSq (A.v k a)) :
    0 < A.P0 k a l * A.g k a l ∧ |blockSource.x ξ ⬝ᵥ A.v k a / rho ^ 2| ≤ 1 / 10 ∧
    |A.pa k a l ξ - A.P0 k a l * A.g k a l * Real.exp (-(blockSource.x ξ ⬝ᵥ A.v k a / rho ^ 2) - normSq (A.v k a) / (2 * rho ^ 2))| ≤
      (3 / 2 ^ 45 + 17 / 2 ^ 39 * |blockSource.x ξ ⬝ᵥ A.v k a / rho ^ 2|) *
        (A.P0 k a l * A.g k a l * Real.exp (-(blockSource.x ξ ⬝ᵥ A.v k a / rho ^ 2) - normSq (A.v k a) / (2 * rho ^ 2))) := by
  obtain ⟨b, top, zt, b0, b1, bt, G⟩ := h
  have w := G.window k a l ξ
  have v := G.v_le k a
  have n : 0 ≤ normSq (A.v k a) := sum_nonneg fun _ _ => sq_nonneg _
  simp only [Tests.theta, Tests.theta', Abstract.logRatio, neg_div, abs_neg, ← mul_assoc] at w
  generalize blockSource.x ξ ⬝ᵥ A.v k a = y at *
  generalize normSq (A.v k a) = N at *
  rw [rho_sq] at w v hx ⊢
  have hb : b ≤ 1 / 10 := by norm_num at b1; linarith
  have d : |y / (120 / 121)| ≤ b := by
    apply abs_le_of_sq_le_sq' _ b0.le |> abs_le.2
    rw [div_pow, div_le_iff₀ (by norm_num)]; nlinarith
  have m : N / (2 * (120 / 121)) ≤ b := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have m0 : 0 ≤ N / (2 * (120 / 121)) := by positivity
  have d' := abs_le.1 d
  have c1 : (16.8 : ℝ) * b ≥ 2 * b := by nlinarith [show (2 : ℝ) ≤ 16.8 by norm_num]
  have c2 : (8.6 : ℝ) * b ≥ b := by nlinarith [show (1 : ℝ) ≤ 8.6 by norm_num]
  exact ⟨mul_pos (G.P0_pos ..) (G.g_pos ..), d.trans hb, (w (abs_le.2 ⟨by linarith [d'.1, d'.2], by linarith [d'.1, d'.2]⟩)
    (by linarith [d'.1, d'.2])).trans_eq (by ring)⟩
/-- One residue other than zero, and signs that line the nonce up with `v`. -/
def oneState (v : Coordinate → ℝ) (j : Coordinate) : Hidden Coordinate :=
  (fun i => decide (0 ≤ mixing i j * v i), Function.update 0 j ((17, 0), (0, 0)))
theorem dot_one (v j) : blockSource.x (oneState v j) ⬝ᵥ v = rho * (14 / √(12531020 / 769)) * ∑ i, |mixing i j * v i| := by
  have s0 : step0 17 = 14 := by decide +kernel
  have z0 : step0 0 = 0 := by decide +kernel
  have z1 : step1 0 = 0 := by decide +kernel
  have e : (fun i : Coordinate => unmixed ((oneState v j).2 i)) = Pi.single j (14 / √(12531020 / 769)) := funext fun i => by
    by_cases h : i = j
    · subst h; simp [oneState, unmixed, s0, z0, z1]
    · simp [oneState, unmixed, h, z0, z1]
  show (rho • Abstract.flip (oneState v j).1 (mixing *ᵥ fun i => unmixed ((oneState v j).2 i))) ⬝ᵥ v = _
  rw [e, dotProduct, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have u : (mixing *ᵥ Pi.single j (14 / √(12531020 / 769))) i = mixing i j * (14 / √(12531020 / 769)) := by
    simp [mulVec, dotProduct_single]
  simp only [Pi.smul_apply, smul_eq_mul, Abstract.flip, u, Abstract.sign, oneState, decide_eq_true_eq]
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.1 h)]; ring
theorem directionIsRead : DirectionIsRead := fun s Γ c hs hc ne fair => by
  have n : 6e-11 ≤ normSq ((tests s Γ).v 0 ⟨c, hc⟩) / (2 * rho ^ 2) := energy_lo ne 0
  have real := window_small (meets s Γ hs).1 0 ⟨c, hc⟩ ⟨0, by decide⟩ (oneState ((tests s Γ).v 0 ⟨c, hc⟩) default)
  have neg := window_small fair 0 ⟨c, hc⟩ ⟨0, by decide⟩ (oneState ((tests s Γ).v 0 ⟨c, hc⟩) default)
  have nn (v : Coordinate → ℝ) : normSq (-v) = normSq v := by simp [normSq]
  simp only [dotProduct_neg, neg_sq, neg_div, abs_neg, neg_neg, nn] at neg
  generalize (tests s Γ).v 0 ⟨c, hc⟩ = v at *
  rw [dot_one] at real neg
  have fl (i : Coordinate) : mixing i default ^ 2 = 1 / 20480 := by rw [mixes.1.flat]; simp
  have up : (∑ i, |mixing i default * v i|) ^ 2 ≤ normSq v := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun i => |mixing i default|) fun i => |v i|
    simp only [sq_abs, fl, ← abs_mul, sum_const, card_univ] at this
    simpa [normSq] using this
  have lo : normSq v / 20480 ≤ (∑ i, |mixing i default * v i|) ^ 2 := by
    refine le_trans (le_of_eq ?_) (sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg (mixing i default * v i))
    simp only [sq_abs, mul_pow, fl, normSq, sum_div]
    exact sum_congr rfl fun i _ => by ring
  have S0 : 0 ≤ ∑ i, |mixing i default * v i| := sum_nonneg fun _ _ => abs_nonneg _
  generalize ∑ i, |mixing i default * v i| = S at *
  have r : (128 : ℝ) ≥ √(12531020 / 769) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have r' : (14 : ℝ) ≤ √(12531020 / 769) := Real.le_sqrt_of_sq_le (by norm_num)
  have a1 : 14 / √(12531020 / 769 : ℝ) ≤ 1 := (div_le_one (by linarith)).2 r'
  have a0 : 1 / 10 ≤ 14 / √(12531020 / 769 : ℝ) := by rw [le_div_iff₀ (by linarith)]; linarith
  generalize 14 / √(12531020 / 769 : ℝ) = a at *
  have rp := rho_pos
  have r1 : rho ≤ 1 := by nlinarith [rho_sq]
  have hx : (rho * a * S) ^ 2 ≤ rho ^ 2 * normSq v := by
    have : a ^ 2 * S ^ 2 ≤ 1 * normSq v := mul_le_mul (by nlinarith) up (by positivity) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg rho)]
  obtain ⟨p, D1, w1⟩ := real hx
  obtain ⟨-, -, w2⟩ := neg hx
  have S1 : 7e-8 ≤ S := by
    rw [rho_sq, le_div_iff₀ (by norm_num)] at n
    exact le_of_sq_le_sq (by norm_num at n lo ⊢; linarith) S0 |> id
  have D0 : 7e-9 ≤ rho * a * S / rho ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : 7e-9 ≤ a * S := by norm_num at S1 ⊢; nlinarith
    norm_num at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left this rp.le]
  generalize rho * a * S / rho ^ 2 = D at *
  generalize normSq v / (2 * rho ^ 2) = N at *
  generalize (tests s Γ).P0 _ _ _ * _ = m at *
  have Dp : 0 ≤ D := by norm_num at D0; linarith
  rw [abs_of_nonneg Dp] at w1 w2 D1
  have x : Real.exp (-D - N) * (1 + 2 * D) ≤ Real.exp (D - N) := by
    rw [show D - N = (-D - N) + 2 * D by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * D)]) (Real.exp_pos _).le
  have q := mul_pos p (Real.exp_pos (-D - N))
  have x' := mul_le_mul_of_nonneg_left x p.le
  rw [← mul_assoc] at x'
  generalize m * Real.exp (-D - N) = A at *
  generalize m * Real.exp (D - N) = B at *
  have h1 := (abs_le.1 w1).2
  have h2 := (abs_le.1 w2).1
  have dl : 3 / 2 ^ 45 + 17 / 2 ^ 39 * D ≤ D / 2 := by norm_num at D0 ⊢; linarith
  generalize 3 / 2 ^ 45 + 17 / 2 ^ 39 * D = δ at *
  have B0 : 0 ≤ B := by nlinarith
  have k1 : B * (1 - D / 2) ≤ A * (1 + D / 2) := by nlinarith [mul_le_mul_of_nonneg_left dl q.le, mul_le_mul_of_nonneg_left dl B0]
  have k2 : A * (1 + 2 * D) * (1 - D / 2) ≤ A * (1 + D / 2) := (mul_le_mul_of_nonneg_right x' (by linarith)).trans k1
  rw [mul_assoc] at k2
  have k3 := le_of_mul_le_mul_left k2 q
  norm_num at D0
  nlinarith

theorem given_never {α : Type} {p : PMF α} {T E : α → Prop} (h : ∃ x, T x ∧ p x ≠ 0) (no : ∀ x, T x → ¬ E x) :
    chance (given p T) E = 0 :=
  (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun x hx => no x (given_meets h hx))
theorem freshSignsNeeded : FreshSignsNeeded := fun s Γ c hc fair => by
  obtain ⟨p, w⟩ := window_zero fair 0 ⟨c, hc⟩ ⟨0, by decide⟩ fun _ => true
  have z : revealed (0, fun _ => true) = (fun _ => true, 0) := by
    have e (z t i) : entry (0 : Residues) z t i = 0 := by simp [entry]
    refine Prod.ext (funext fun i => decide_eq_true ?_) (funext fun i => ?_)
    · refine (signs_block 0 _ _).trans (prod_eq_one fun z _ => ?_)
      rw [e]; simp [signOf, quarter]
    · simp only [revealed, hidden, lookUps, e]; rfl
  have never : (revealedTests s Γ).pa 0 ⟨c, hc⟩ ⟨0, by decide⟩ (fun _ => true, 0) = 0 := by
    simp only [revealedTests]
    rw [given_never (T := (revealed · = _)) ⟨(0, fun _ => true), z, PMF.mem_support_uniformOfFintype _⟩ fun ω r v => ?_,
      ENNReal.toReal_zero]
    have m : maskBits (plain ω.1) 0 = 0 := sum_eq_zero fun i _ => by
      rw [of_decide_eq_true (congrFun (congrArg Prod.fst r) (3, maskSpot 0 i false)),
        of_decide_eq_true (congrFun (congrArg Prod.fst r) (3, maskSpot 0 i true))]
      simp
    obtain ⟨a, b⟩ := Prod.mk.inj v
    rw [a] at b
    replace b : window (maskBits (plain ω.1) 0) (rangeOf ⟨0, by decide⟩) = true := b
    rw [m] at b
    exact absurd b (by decide)
  rw [never] at w
  nlinarith [(abs_le.1 w).1, mul_pos p (Real.exp_pos (-(normSq ((revealedTests s Γ).v 0 ⟨c, hc⟩) / (2 * rho ^ 2))))]

theorem premiseCanFail : PremiseCanFail := fun s Γ a b t hb h => by
  have := h Empty Unit (MeasureTheory.Measure.dirac ()) (fun _ _ => (none : Option _)) (fun _ => measurable_const)
    (fun _ _ _ _ _ e => by cases e) 0 1 (fun _ => by simp [used]) Set.univ MeasurableSet.univ
  have one (A : Tests layout {c // Covered s Γ c} (Fin P4) (Hidden Coordinate)) :
      process (β := Empty) blockSource rho A (MeasureTheory.Measure.dirac ()) (fun _ _ => (none : Option _))
        (fun _ => measurable_const) 0 Set.univ = 1 := by
    unfold Abstract.process
    rw [Fintype.sum_unique, Fintype.prod_empty, ENNReal.ofReal_one, one_smul]
    exact MeasureTheory.measure_univ (μ := MeasureTheory.Measure.dirac ())
  rw [one, one] at this
  simp only [Fintype.card_empty, Nat.zero_min, pow_zero, one_mul, pow_one, ENNReal.one_rpow, mul_one, Nat.cast_zero,
    zero_mul, add_zero, ENNReal.one_le_ofReal] at this
  by_contra lt
  exact absurd this (not_le.2 (Real.rpow_lt_one hb (not_le.1 lt) (by norm_num)))

theorem controls : Controls := ⟨shiftOccurs, shiftIsRead, directionIsRead, freshSignsNeeded, premiseCanFail⟩
end Graupel.Rejection.Fit
