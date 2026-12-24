import LowerBounds.Leak.Statement.Standard
import LowerBounds.Leak.Proof.Numbers
import LowerBounds.Leak.Proof.Affine
import Common.Tools.ChallengeLaw
import Common.Tools.StatDistBind
import Common.Tools.GaussTail
import Common.Tools.Verify
/-! # The standard's challenges, hints, a hidden commitment and the forgery -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
open scoped ENNReal NNReal
variable {St α C : Type} {ℓ : ℕ}

theorem ball_49 : Ball 49 = Common.Ball := rfl
attribute [local irreducible] LowerBounds.Leak.Ball Common.Ball sampleInBall

/-- A change of the distribution of the outside values costs its distance in each attempt. -/
theorem excess_run (P : Signer St α C) (ν ν' : PMF C) :
    ∀ n st, excess (P.run ν n st) (P.run ν' n st) ≤ n * excess ν ν'
  | 0, _ => by simp [run_zero]
  | n + 1, st => by
    rw [run_succ, run_succ]
    refine (excess_bind_right _ _ _).trans (Common.mean_le _ fun p _ => ?_)
    refine (excess_bind_le_add ν ν' fun c _ => (excess_bind_left _ _ _).trans (excess_run P ν ν' n _)).trans (le_of_eq ?_)
    push_cast; ring

/-- The chance that some attempt draws bad data. -/
theorem run_exists_le (P : Signer St α C) (ν : PMF C) (bad : α → Prop) {δ : ℝ≥0∞}
    (h : ∀ st, (P.draw st).toOuterMeasure {p | bad p.1} ≤ δ) :
    ∀ n st, (P.run ν n st).toOuterMeasure {L | ∃ p ∈ L, bad p.1} ≤ n * δ
  | 0, _ => by simp [run_zero]
  | n + 1, st => by
    rw [← mean_ind_set, run_succ]
    simp only [mean_bind, mean_pure]
    have h1 : ∀ p : α × St, mean ν (fun c => mean (P.run ν n (P.learn p.2 c)) fun L =>
        Common.ind ((p.1, c) :: L ∈ {L : List (α × C) | ∃ p ∈ L, bad p.1})) ≤ Common.ind (p ∈ {p : α × St | bad p.1}) + n * δ :=
      fun p => Common.mean_le _ fun c _ => by
        refine le_trans (mean_mono _ (g := fun L => Common.ind (p ∈ {p : α × St | bad p.1}) +
          Common.ind (L ∈ {L : List (α × C) | ∃ p ∈ L, bad p.1})) fun L _ => ?_) ?_
        · refine (Common.ind_mono ?_).trans (ind_or_le _ _)
          rintro ⟨x, hx, hb⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact Or.inl hb
          · exact Or.inr ⟨x, hx, hb⟩
        · rw [mean_add, mean_const, mean_ind_set]; exact add_le_add le_rfl (run_exists_le P ν bad h n _)
    refine (mean_mono _ fun p _ => h1 p).trans ?_
    rw [mean_add, mean_const, mean_ind_set]
    refine (add_le_add (h st) le_rfl).trans (le_of_eq ?_)
    push_cast; ring

theorem fair_uniform : Fair (PMF.uniformOfFinset Common.Ball Ball_nonempty) := fun e c => by
  rw [PMF.uniformOfFinset_apply, PMF.uniformOfFinset_apply, ← ball_49]
  by_cases h : c ∈ Ball 49
  · rw [if_pos h, if_pos (flip_mem_ball e h)]
  · rw [if_neg h, if_neg (mt (flip_mem_ball_iff e c).1 h)]

theorem standardChallenges : StandardChallenges := by
  intro ℓ Q S B v St α P st y s hQ hv0 hs hv
  refine (event_le_add_excess _ (P.run (PMF.uniformOfFinset Common.Ball Ball_nonempty) Q st) _).trans (add_le_add ?_ ?_)
  · rw [← PMF.toOuterMeasure_apply_inter_support]
    refine (MeasureTheory.measure_mono ?_).trans
      (averaging ℓ 49 Q S B v St α P st _ y s (by norm_num) hQ hv0 fair_uniform hs hv)
    rintro L ⟨⟨hne, hB⟩, hL⟩
    refine ⟨hne, fun p hp => ⟨?_, hB p hp⟩⟩
    have := (mem_of_mem_run _ _ _ _ L hL p hp).1
    rwa [PMF.mem_support_uniformOfFinset_iff, ← ball_49] at this
  · refine (excess_run P _ _ Q st).trans ?_
    rw [excess_comm, div_eq_mul_inv, ← one_div]
    exact mul_le_mul_right excess_ballLaw _

/-- The signer that draws fresh noise in each attempt. -/
def fresh (ν : PMF α) : Signer Unit α Poly := ⟨fun _ => ν.map fun r => (r, ()), fun _ _ => ()⟩

theorem mean_hintsOf (ν : PMF Pair) (s : Pair) : ∀ (N : ℕ) (g : List (Poly × Vec 6 ℤ) → ℝ≥0∞),
    mean (hintsOf N ν s) (fun h => g (secondParts h)) =
      mean ((fresh ν).run ballLaw N ()) fun L => g (shown (·.2) s.2 L)
  | 0, g => by
    rw [run_zero, mean_pure]
    exact (mean_pure _ _).trans rfl
  | N + 1, g => by
    have ih := fun x => mean_hintsOf ν s N fun L => g (x :: L)
    unfold hintsOf at ih ⊢
    rw [each_cons, run_succ]
    simp only [fresh, ballLaw, mean_bind, mean_map, mean_pure, mean_bind', mean_map', mean_pure'] at ih ⊢
    rw [mean_comm]
    refine congrArg _ (funext fun r => congrArg _ (funext fun o => ?_))
    have := ih (sampleInBall o, r.2 + scale (sampleInBall o) s.2)
    simp only [shown, List.map_cons] at this ⊢
    rw [← this]
    refine congrArg _ (funext fun h => congrArg g ?_)
    simp [secondParts, List.ofFn_succ, add_comm]

theorem hints : Hints := by
  intro N S B v ν s hN hv0 hs hv
  have h1 := mean_hintsOf ν s N fun V => Common.ind (V ∈ {V | average 49 V ≠ s.2})
  have h2 := standardChallenges 6 N S B v Unit Pair (fresh ν) () (·.2) s.2 hN hv0 hs fun _ i =>
    (mean_map _ _ _).le.trans (hv i)
  have h3 := run_exists_le (fresh ν) ballLaw (fun r => B < size r.2) (δ := ν.toOuterMeasure {r | B < size r.2})
    (fun _ => by rw [← mean_ind_set, ← mean_ind_set]; exact (mean_map _ _ _).le) N ()
  have h4 : (hintsOf N ν s).toOuterMeasure {h | average 49 (secondParts h) ≠ s.2} =
      ((fresh ν).run ballLaw N ()).toOuterMeasure {L | average 49 (shown (·.2) s.2 L) ≠ s.2} := by
    rw [← mean_ind_set, ← mean_ind_set]
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    exact h1
  have h5 : {L : List (Pair × Poly) | average 49 (shown (·.2) s.2 L) ≠ s.2} ⊆
      {L | average 49 (shown (·.2) s.2 L) ≠ s.2 ∧ ∀ p ∈ L, size p.1.2 ≤ B} ∪ {L | ∃ p ∈ L, B < size p.1.2} := fun L hL => by
    by_cases h : ∃ p ∈ L, B < size p.1.2
    · exact Or.inr h
    · exact Or.inl ⟨hL, fun p hp => not_lt.1 fun x => h ⟨p, hp, x⟩⟩
  rw [h4, mul_add, ← add_assoc, mul_one_div]
  exact (MeasureTheory.measure_mono h5).trans ((MeasureTheory.measure_union_le _ _).trans (add_le_add h2 h3))

theorem one_add_sq_le (x : ℝ) : 2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith [Real.cosh_sq (x / 2)]
  have h2 : |x / 2| ^ 2 ≤ |Real.sinh (x / 2)| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (by rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg _)) 2
  rw [sq_abs, sq_abs] at h2
  rw [Real.cosh_eq] at h1
  nlinarith

/-- A discrete Gaussian of width `s` has mean square at most `s²`. -/
theorem gauss_meanSq {s : ℝ} (hs : 0 < s) : mean (gauss s) (fun x => ENNReal.ofReal ((x : ℝ) ^ 2)) ≤ ENNReal.ofReal (s ^ 2) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t * s ^ 2 ≤ 1 ∧ t * s ^ 4 ≤ ε :=
    ⟨min (1 / s ^ 2) (ε / s ^ 4), by positivity, (le_div_iff₀ (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  have hl : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have h1 := Gauss.mgf_le hs.ne' √(2 * t)
  have h2 := Gauss.mgf_le hs.ne' (-√(2 * t))
  rw [neg_sq] at h2
  rw [hl] at h1 h2
  have h3 : mean (gauss s) (fun x => ENNReal.ofReal 2 + ENNReal.ofReal (2 * t) * ENNReal.ofReal ((x : ℝ) ^ 2)) ≤
      mean (gauss s) fun x => ENNReal.ofReal (Real.exp (√(2 * t) * x)) + ENNReal.ofReal (Real.exp (-√(2 * t) * x)) :=
    mean_mono _ fun x _ => by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, neg_mul]
      exact ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by rw [mul_pow, hl])) (one_add_sq_le _))
  rw [mean_add, mean_add, mean_const, mean_mul_left] at h3
  have h4 : Real.exp (2 * t * s ^ 2 / 2) + Real.exp (2 * t * s ^ 2 / 2) ≤ 2 + 2 * t * (s ^ 2 + ε) := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := t * s ^ 2) (by rw [abs_of_pos (by positivity)]; exact ht1))).2
    rw [show 2 * t * s ^ 2 / 2 = t * s ^ 2 by ring]
    nlinarith [mul_le_mul_of_nonneg_left ht2 ht0.le]
  have h5 := (h3.trans (add_le_add h1 h2)).trans
    ((ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le).ge.trans (ENNReal.ofReal_le_ofReal h4))
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (p := 2 * t) (by positivity),
    ENNReal.mul_le_mul_iff_right (by simpa using ht0) ENNReal.ofReal_ne_top,
    ENNReal.ofReal_add (by positivity) hε'.le, ENNReal.ofReal_coe_nnreal] at h5
  exact h5

set_option exponentiation.threshold 400 in
theorem hints65 : Hints65 := by
  intro N σ1 σ2 s h1 h2 h0 hσ hs
  have hN1 : (2 : ℝ) ^ 30 ≤ N := by exact_mod_cast h1
  have hN2 : (N : ℝ≥0∞) ≤ 2 ^ 40 := by exact_mod_cast h2
  refine (hints N 4 (2 ^ 18) (24500 ^ 2) _ s (by omega) (by norm_num) hs fun i => ?_).trans ?_
  · rw [Gauss.mean_gauss₂]
    simp only [mean_const]
    rw [Gauss.mean_each_coord (fun _ => gauss σ2) i fun x => ENNReal.ofReal ((x : ℝ) ^ 2), ← ENNReal.ofReal_coe_nnreal]
    exact (gauss_meanSq h0).trans (ENNReal.ofReal_le_ofReal (by push_cast; gcongr))
  · have h3 : ENNReal.ofReal (bound 6 49 N ((24500 ^ 2 : ℝ≥0) : ℝ) 4 (2 ^ 18)) ≤ 1 / (16 : ℕ) := by
      rw [bound, neg_div]
      refine exp_small 10 0.89 16 (by norm_num) (by norm_num) ?_ (by norm_num)
      rw [le_div_iff₀ (by positivity)]; push_cast; linarith
    have h4 : (gauss₂ σ1 σ2).toOuterMeasure {r | 2 ^ 18 < size r.2} ≤ 1 / (2 ^ 60 : ℕ) := by
      rw [← mean_ind_set, Gauss.mean_gauss₂]
      simp only [Set.mem_ofPred_eq, mean_const]
      refine (Gauss.size_tail h0.ne' _).trans ?_
      rw [neg_div]
      refine exp_small 57 0 _ (by norm_num) le_rfl ?_ (by norm_num)
      have : σ2 ^ 2 ≤ 24500 ^ 2 := by gcongr
      rw [le_div_iff₀ (by positivity)]; norm_num at this ⊢; linarith
    refine (add_le_add h3 (mul_le_mul' hN2 (add_le_add le_rfl h4))).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num

/-! ## A hidden commitment -/

theorem modq_sub' {n : ℕ} (u v : Vec n ℤ) : modq (u - v) = modq u - modq v := by funext i; simp [modq]
theorem modq_add' {n : ℕ} (u v : Vec n ℤ) : modq (u + v) = modq u + modq v := by funext i; simp [modq]

theorem seenKey_holds : SeenKey := by
  intro A s
  have h : Common.image A (seenKey A s) = scaleUp (high (Common.image A s)) := by
    have := sub_scaleUp_high (Common.image A s)
    simp only [seenKey, Common.image, modq_sub'] at this ⊢
    linear_combination this
  refine ⟨h, fun hs => (size_sub_le _ _).trans (add_le_add hs (size_low_le _)), fun hA hs => ?_⟩
  rw [← h]; exact wholeKey A (seenKey A s) hA (hs.trans (by norm_num))

theorem size_scale_ball {n τ : ℕ} {c : Poly} (hc : c ∈ Ball τ) (v : Vec n ℤ) : size (scale c v) ≤ τ * size v := by
  refine size_scale_le (le_of_eq ?_) v
  have := sum_sq_of_ball hc
  simp only [← abs_of_ball hc] at this
  exact_mod_cast this

theorem secondEquation : SecondEquation := by
  intro A s y c hc hs hy
  have h1 := gap_of_response A c y s
  have h2 := highBits_add_lowBits (Common.image A y)
  have h3 : slack A (high (Common.image A s)) (highBits (Common.image A y)) c (modq (y.1 + scale c s.1)) =
      modq (-((y.2 - lowBits (Common.image A y)) + scale c (seenKey A s).2)) := by
    rw [neg_add', neg_sub]
    simp only [slack, seenKey, modq_sub', modq_add', modq_scale, scale_sub] at h1 ⊢
    linear_combination h2 - h1
  rw [secondLook, h3, centred_modq, neg_neg]
  rw [size_neg_eq]
  have h4 := (size_scale_ball hc _).trans (Nat.mul_le_mul_left 49 ((seenKey_holds A s).2.1 hs))
  have h5 := (size_sub_le _ _).trans (add_le_add hy (size_lowBits_le (Common.image A y)))
  exact (size_add_le _ _).trans ((add_le_add h5 h4).trans (by norm_num))

theorem hidden65 : Hidden65 := by
  intro Q St α P st ν y A s hQ hν hs
  have hb : ∀ a, size (0 - lowBits (Common.image A (y a, 0))) ≤ 261888 := fun a => by
    rw [zero_sub, size_neg_eq]; exact size_lowBits_le _
  have h := averaging 6 49 Q 4100 261888 (261888 ^ 2) St α P st ν (fun a => 0 - lowBits (Common.image A (y a, 0)))
    (seenKey A s).2 (by norm_num) (by omega) (by norm_num) hν ((seenKey_holds A s).2.1 hs) fun st i =>
      Common.mean_le _ fun p _ => by
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := size_le_iff_abs.1 (hb p.1) i
        have h2 : |(((0 - lowBits (Common.image A (y p.1, 0)) : Vec 6 ℤ) i : ℤ) : ℝ)| ≤ 261888 := by exact_mod_cast h1
        push_cast
        exact sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  refine (MeasureTheory.measure_mono ?_).trans (h.trans ?_)
  · rintro L ⟨hne, hL⟩
    refine ⟨?_, fun p hp => ⟨hL p hp, hb _⟩⟩
    rwa [List.map_congr_left fun p hp => by
      rw [secondEquation A s (y p.1, 0) p.2 (hL p hp) hs (size_zero.le.trans (Nat.zero_le _))]] at hne
  · have hQ' : (2 : ℝ) ^ 37 ≤ Q := by exact_mod_cast hQ
    rw [bound, neg_div]
    refine exp_small 11 0.9 32 (by norm_num) (by norm_num) ?_ (by norm_num)
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith

/-! ## The forgery -/

theorem hint_eq_mark {A t1 w1} {c : Poly} {z h} (hv : Valid A t1 w1 c (z, h)) : h = markHint A t1 w1 c z := by
  funext i
  have h1 := hv.2 i
  dsimp only at h1
  simp only [markHint, highBits_form, ← h1]
  cases h i
  · simp
  · simpa using (useHint_ne _).symm

theorem reusedNonce : ReusedNonce := by
  intro ν ω A t1 w1 y s1 c z
  congr 1; ext c'
  simp only [z, add_sub_cancel_right, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨h, hv, hw⟩ => hint_eq_mark hv ▸ ⟨hv, hw⟩⟩

theorem publicHint : PublicHint := by
  intro H ω k msg w1 z ct c ⟨h, hv, hw⟩
  rw [← hint_eq_mark hv]
  have e : w1At k ⟨ct, z, h⟩ (H ct) = w1 := funext hv.2
  unfold accepts
  rw [verify_fixed, e]
  exact congrArg Prog.ret (eq_true ⟨⟨hv.1, rfl⟩, hw⟩)

end LowerBounds.Leak
