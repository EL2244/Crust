import LowerBounds.Reject.Masked.Proof.SoundPoly
import LowerBounds.Reject.Masked.Proof.Chain
/-! # The model in standard units is sound -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (discount)
open scoped ENNReal NNReal InnerProductSpace

theorem passSame_holds : PassSame := by
  intro T R n M L D ι _ _ _ S X Ξ τ hS
  refine lintegral_congr fun d => ?_
  have hm : Measurable fun p : (Fin M → Gauss.Vec R n) × (Fin T → Gauss.Vec R n) => (S.acc d p.1 p.2 : ℝ≥0∞) :=
    (hS.2.2.1.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
  have : IsProbabilityMeasure S.pieces := by unfold Model.pieces; infer_instance
  rw [← (S.preserving_hiddenOf (ι := ι)).lintegral_comp (f := fun E => ∫⁻ y, S.acc d E y ∂S.pieces) hm.lintegral_prod_right']
  exact lintegral_congr fun g => S.preserving_piecesOf.lintegral_comp (f := fun y => S.acc d (S.hiddenOf g) y)
    (hm.comp (measurable_const.prodMk measurable_id))

namespace Sound
variable {T R n M L : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι]

theorem slice_score (S : Model T R n M D) (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) (d : D) (r : Fin (L + 1))
    (z : Euc (Fin T × (Fin R × Fin n))) (c : Fin R × Fin n) :
    slice c ((frame S X Ξ).score d r z) = (X.fresh r).starProjection (slice c ((frame S X Ξ).B d z)) :=
  slice_proj (X.fresh r) _ c

/-- The squared score of a level is a sum over the polynomials. -/
theorem norm_sq_score (S : Model T R n M D) (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) (d : D) (r : Fin (L + 1))
    (z : Euc (Fin T × (Fin R × Fin n))) : ‖(frame S X Ξ).score d r z‖ ^ 2 =
      ∑ m, ‖poly (S.spread m * √T / S.width m) (S.chal d) (fun h => (X.fresh r).starProjection (Ξ h)) (restr m z)‖ ^ 2 := by
  rw [norm_sq_slices, Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  rw [norm_sq_poly]
  refine sum_congr rfl fun b _ => ?_
  rw [slice_score, slice_B, map_sum]
  simp only [map_smul]
  rfl

theorem frob_score (S : Model T R n M D) (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) (d : D) (r : Fin (L + 1)) :
    frob ((frame S X Ξ).score d r) =
      ∑ m, frob (poly (S.spread m * √T / S.width m) (S.chal d) fun h => (X.fresh r).starProjection (Ξ h)) := by
  have e : ∀ q : Fin T × (Fin R × Fin n), EuclideanSpace.basisFun _ ℝ q =
      emb q.2.1 (EuclideanSpace.basisFun _ ℝ (q.1, q.2.2)) := fun q => by
    ext p
    by_cases h : p.2.1 = q.2.1 <;> simp [emb, Prod.ext_iff, h]
  simp only [frob, norm_sq_score, e, restr_emb, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun h _ => sum_congr rfl fun a _ => ?_
  rw [sum_eq_single m] <;> simp +contextual

theorem sum_score {S : Model T R n M D} {X : Chain T M L ι} {Ξ : Fin T → Euc (Fin M ⊕ ι)} (h : X.Shift Ξ) (d : D)
    (z : Euc (Fin T × (Fin R × Fin n))) : (frame S X Ξ).B d z = ∑ r, (frame S X Ξ).score d r z := by
  ext p
  have e : slice p.2 ((frame S X Ξ).B d z) = slice p.2 (∑ r, (frame S X Ξ).score d r z) := by
    simp only [map_sum, slice_score]
    refine (X.sum_fresh ?_).symm
    rw [slice_B]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Chain.shift_mem h i)
  exact congrArg (fun v : Euc (Fin M ⊕ ι) => v p.1) e

theorem sum_levels {X : Chain T M L ι} {Ξ : Fin T → Euc (Fin M ⊕ ι)} (h : X.Shift Ξ) (i : Fin T) :
    ∑ r, ‖(X.fresh r).starProjection (Ξ i)‖ ^ 2 = ‖Ξ i‖ ^ 2 := by
  conv_rhs => rw [← real_inner_self_eq_norm_sq]; lhs; rw [← X.sum_fresh (Chain.shift_mem h i)]
  rw [sum_inner]
  refine sum_congr rfl fun r _ => ?_
  rw [← real_inner_self_eq_norm_sq, Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2
    (Submodule.starProjection_apply_mem _ _), real_inner_comm]

theorem norm_sq_sum_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Y : Fin T → V) (c : Fin T → ℝ) :
    ‖∑ h, c h • Y h‖ ^ 2 ≤ (∑ h, ‖Y h‖ ^ 2) * ∑ h, c h ^ 2 := by
  have h : ‖∑ h, c h • Y h‖ ≤ ∑ h, ‖Y h‖ * |c h| :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun h _ => by rw [norm_smul, norm_eq_abs, mul_comm])
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
  simp only [sq_abs]

theorem prod_inverse {w A : Fin R → ℝ} {a j b n τ : ℝ} (hw : ∀ m, 0 ≤ w m) (h1 : ∑ m, w m = 1) (hb : 0 < b)
    (hd : ∀ m, 0 < 1 - 2 * τ * w m / n) (hA : ∀ m, A m * (a - j * w m) = w m * (b * (1 - 2 * τ * w m / n))) :
    (∏ m, (w m / (A m * (a - j * w m))) ^ w m) ^ j = (discount n τ w * b) ^ (-j) := by
  have e : ∀ m, (w m / (A m * (a - j * w m))) ^ w m = (b ^ w m * (1 - 2 * τ * w m / n) ^ w m)⁻¹ := fun m => by
    rcases (hw m).eq_or_lt with h | h
    · simp [← h]
    · rw [hA, div_mul_cancel_left₀ h.ne', inv_rpow (mul_pos hb (hd m)).le, mul_rpow hb.le (hd m).le]
  have hp : 0 ≤ discount n τ w * b := mul_nonneg (prod_nonneg fun m _ => rpow_nonneg (hd m).le _) hb.le
  simp only [e]
  rw [prod_inv_distrib, prod_mul_distrib, ← rpow_sum_of_pos hb, h1, rpow_one, rpow_neg hp, ← inv_rpow hp, mul_comm b]
  rfl

end Sound
open Sound

theorem frameSound_of (hI : Inverse) : FrameSound := by
  intro T R n M L D ι _ _ _ S X Ξ τ ς j l hS hX hΞ hP hς hj hb h0 hl hn
  obtain ⟨hd, hc, ha, ha1, hσ, hτ, hC⟩ := hS
  have hT : (0 : ℝ) < T := by
    rcases Nat.eq_zero_or_pos T with rfl | h
    · simp at hb
    · exact_mod_cast h
  have hbase0 : 0 ≤ S.base τ := sum_nonneg fun m _ => by positivity
  set tot := ∑ h, ‖Ξ h‖ ^ 2 with htot
  have htot0 : 0 ≤ tot := sum_nonneg fun _ _ => sq_nonneg _
  have hval : value Ξ = tot / T := rfl
  have hbase : 0 < S.base τ := hbase0.lt_of_ne fun h => by simp [← h] at hb
  have htotp : 0 < tot := htot0.lt_of_ne fun h => by simp [hval, ← h] at hb
  have hw : ∀ m, 0 ≤ S.weight τ m := fun m => div_nonneg (by positivity) hbase0
  have hw1 : ∑ m, S.weight τ m = 1 := by simp only [Model.weight, ← sum_div]; exact div_self hbase.ne'
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [Model.base] at hbase
    · exact_mod_cast h
  let θ : Fin R → ℝ := fun m => S.spread m * √T / S.width m
  have hθ : ∀ m, θ m ^ 2 = T * (S.weight τ m * S.base τ) / (n * τ) := fun m => by
    have := (hσ m).ne'
    simp only [θ, Model.weight, div_pow, mul_pow, sq_sqrt hT.le]
    field_simp
  let tr : Fin (L + 1) → ℝ := fun r => ∑ h, ‖(X.fresh r).starProjection (Ξ h)‖ ^ 2
  have htr0 : ∀ r, 0 ≤ tr r := fun r => sum_nonneg fun _ _ => sq_nonneg _
  have hsh : ∀ r, X.share Ξ r = tr r / tot := fun r => rfl
  have hς0 : 0 < ς := by
    by_contra hneg
    have h1 : 0 < tr 0 := by rwa [hsh, div_pos_iff_of_pos_right htotp] at h0
    refine h1.not_ge (sum_nonpos fun i _ => ?_)
    have := hP (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true, ite_pow, one_pow,
      zero_pow two_ne_zero, mul_one] at this
    exact this.trans (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) h1.le)
  let s : Fin (L + 1) → ℝ := fun r => if r = 0 then ς else 1
  have hs : ∀ r, 0 < s r ∧ s r ≤ 1 := fun r => by simp only [s]; split_ifs <;> simp [hς0, hς]
  have hpeak : ∀ r (c : Fin T → ℝ), ‖∑ h, c h • (X.fresh r).starProjection (Ξ h)‖ ^ 2 ≤ s r * tr r * ∑ h, c h ^ 2 :=
    fun r c => by
      simp only [s]
      split_ifs with h
      · subst h; exact hP c
      · rw [one_mul]; exact norm_sq_sum_le _ c
  have hroom : ∀ r m, 2 * (j * τ * s r) * S.weight τ m < n := fun r m => by
    have := hn m
    have h2 : 0 ≤ 2 * j * τ * S.weight τ m := by have := hw m; positivity
    nlinarith [mul_le_mul_of_nonneg_left (hs r).2 h2]
  have hdisc : ∀ r m, 0 < 1 - 2 * (j * τ * s r) * S.weight τ m / n := fun r m =>
    sub_pos.2 ((div_lt_one hn0).2 (hroom r m))
  have hfrob : ∀ d r m, frob (poly (θ m) (S.chal d) fun h => (X.fresh r).starProjection (Ξ h)) =
      θ m ^ 2 * (n * τ) * tr r := fun d r m => by rw [frob_poly, (hC d).1]
  refine ⟨hd, (measurable_B S X Ξ hc).1, (measurable_B S X Ξ hc).2, ?_, fun d g y => ha1 _ _ _, fun r r' hr => ?_,
    sum_score hΞ, fun r => div_nonneg (htr0 r) htot0, ?_, hb, fun r => prod_pos fun m _ => rpow_pos_of_pos (hdisc r m) _,
    fun d r => ?_, fun d r z => ?_, fun d r hr => ?_⟩
  · exact ha.comp (measurable_fst.prodMk ((S.preserving_hiddenOf.measurable.comp measurable_snd.fst).prodMk
      (S.preserving_piecesOf.measurable.comp measurable_snd.snd)))
  · refine Submodule.isOrtho_iff_inner_eq.2 fun u hu v hv => ?_
    rw [inner_slices]
    exact sum_eq_zero fun c _ => (X.fresh_orthogonal hr).inner_eq (mem_tens.1 hu c) (mem_tens.1 hv c)
  · simp only [hsh, tr, ← sum_div]
    rw [sum_comm, sum_congr rfl fun i _ => sum_levels hΞ i]
    exact div_self htotp.ne'
  · rw [frob_score, sum_congr rfl fun m _ => hfrob d r m, hsh, hval]
    have e : ∀ m, θ m ^ 2 * (n * τ) * tr r = S.weight τ m * (T * S.base τ * tr r) := fun m => by rw [hθ]; field_simp
    rw [sum_congr rfl fun m _ => e m, ← sum_mul, hw1]
    field_simp
  · rw [norm_sq_score, ← sum_restr z, mul_sum]
    refine sum_le_sum fun m _ => ?_
    have h1 := poly_le (θ := θ m) (k := tr r) (Y := fun h => (X.fresh r).starProjection (Ξ h)) (htr0 r)
      (norm_sq_sum_le _) (hC d).2 (restr m z)
    have h2 : θ m ^ 2 * τ ^ 2 * tr r = tr r / tot * (T ^ 2 * (tot / T * S.base τ) * τ * S.weight τ m / n) := by
      rw [hθ]; field_simp
    have h3 := mul_le_mul_of_nonneg_left (hl m) (div_nonneg (htr0 r) htot0)
    rw [hval, ← h2, ← hsh] at h3
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
  · have htr : 0 < tr r := by rwa [hsh, div_pos_iff_of_pos_right htotp] at hr
    have hsr := (hs r).1
    refine (hI _ (Fin R) (normal _) (fun z => ‖(frame S X Ξ).score d r z‖ ^ 2 / X.share Ξ r)
      (fun m => 2 * (θ m ^ 2 * τ ^ 2 * (s r * tr r)) / X.share Ξ r) (S.weight τ) (n / (2 * τ * s r)) j (by fun_prop)
      (fun z => by positivity) hj (fun m => by positivity) hw hw1 (fun m => ?_) (fun m hm => ?_) fun t ht => ?_).trans_eq ?_
    · rw [lt_div_iff₀ (by positivity)]; linarith [hroom r m]
    · rw [hθ]; positivity
    · have := laplace_sum (fun m => poly (θ m) (S.chal d) fun h => (X.fresh r).starProjection (Ξ h))
        (l := fun m => θ m ^ 2 * τ ^ 2 * (s r * tr r)) (a := n / (2 * τ * s r)) (div_nonneg ht hr.le)
        (fun m => by positivity) (fun m => poly_le (by positivity) (hpeak r) (hC d).2) fun m => by rw [hfrob]; field_simp
      refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun z => ?_))
        (this.trans_eq (prod_congr rfl fun m _ => by rw [div_mul_eq_mul_div, mul_div_assoc]))
      simp only [norm_sq_score]
      rw [div_mul_eq_mul_div, mul_div_assoc]
    · congr 1
      refine prod_inverse (τ := j * τ * s r) hw hw1 hb (hdisc r) fun m => ?_
      rw [hθ, hsh, hval]; field_simp

end LowerBounds.Reject.Masked
