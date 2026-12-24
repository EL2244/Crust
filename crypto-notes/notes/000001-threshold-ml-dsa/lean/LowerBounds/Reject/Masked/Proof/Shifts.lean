import LowerBounds.Reject.Masked.Proof.Chain
/-! # Each chain has its shifts, and they are no longer than the parts of a sharing -/
noncomputable section
namespace LowerBounds.Reject.Masked
open Real Finset
open scoped InnerProductSpace

namespace Shifts
variable {T M L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : Chain T M L ι} {a : Fin M → ℝ}

/-- The projection on the span keeps the products with its generators. -/
theorem inner_proj (X : Chain T M L ι) {r : ℕ} {J : ι} (h : (X.level J : ℕ) < r) (y : Euc (Fin M ⊕ ι)) :
    ⟪X.padded J, (X.span r).starProjection y⟫_ℝ = ⟪X.padded J, y⟫_ℝ := by
  have := (X.span r).starProjection_inner_eq_zero y _ (X.padded_mem h)
  rw [real_inner_comm, inner_sub_right, sub_eq_zero] at this
  exact this.symm

/-- A vector of the span is the projection of each vector with the same products. -/
theorem eq_proj (X : Chain T M L ι) {r : ℕ} {x y : Euc (Fin M ⊕ ι)} (hx : x ∈ X.span r)
    (h : ∀ J, (X.level J : ℕ) < r → ⟪X.padded J, x⟫_ℝ = ⟪X.padded J, y⟫_ℝ) : x = (X.span r).starProjection y :=
  sub_eq_zero.1 (X.eq_zero_of_inner (Submodule.sub_mem _ hx (Submodule.starProjection_apply_mem _ _)) fun J hJ => by
    rw [inner_sub_right, inner_proj X hJ, h J hJ, sub_self])

/-- Any products with the padded vectors can be met. -/
theorem exists_dual (hX : X.Ok a) (h : (∀ J, 0 < X.pad J) ∨ L = 0 ∧ ∃ lam, 0 < lam ∧ X.Gap lam) (t : ι → ℝ) :
    ∃ y, ∀ J, ⟪X.padded J, y⟫_ℝ = t J := by
  rcases h with hp | ⟨rfl, lam, hl, hg⟩
  · refine ⟨WithLp.toLp 2 (Sum.elim 0 fun J => t J / √(X.pad J)), fun J => ?_⟩
    have := (sqrt_pos.2 (hp J)).ne'
    simp [PiLp.inner_apply, Chain.padded, this]
  · let G : (Fin T → ℝ) →ₗ[ℝ] Fin T → ℝ :=
      { toFun := fun c h => ⟪X.padded (X.first h), ∑ k, c k • X.padded (X.first k)⟫_ℝ
        map_add' := fun c c' => by ext h; simp [add_smul, sum_add_distrib, inner_add_right]
        map_smul' := fun s c => by ext h; simp [mul_smul, ← smul_sum, real_inner_smul_right] }
    have hG : Function.Injective G := (injective_iff_map_eq_zero G).2 fun c hc => by
      have h0 : ‖∑ k, c k • X.padded (X.first k)‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        exact sum_eq_zero fun k _ => by
          rw [real_inner_smul_left, show ⟪X.padded (X.first k), _⟫_ℝ = 0 from congrFun hc k, mul_zero]
      have h1 : ∑ k, c k ^ 2 * ‖X.padded (X.first k)‖ ^ 2 ≤ 0 := by
        have := hg c
        rw [h0] at this
        exact nonpos_of_mul_nonpos_right this hl
      ext k
      have h2 := (sum_eq_zero_iff_of_nonneg fun k _ => by positivity).1
        (h1.antisymm (sum_nonneg fun k _ => by positivity)) k (mem_univ _)
      have h3 : X.padded (X.first k) ≠ 0 := fun e => by
        have : X.lack (X.first k) = 0 := funext fun m => congrArg (fun v : Euc (Fin M ⊕ ι) => v (Sum.inl m)) e
        simpa [this] using (hX.1 (X.first k)).2.2.1
      simpa [h3] using h2
    obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hG fun h => t (X.first h)
    refine ⟨∑ k, c k • X.padded (X.first k), fun J => ?_⟩
    obtain ⟨h, rfl⟩ := (hX.2.2.2.2 J).1 (Subsingleton.elim (α := Fin 1) _ _)
    exact congrFun hc h

/-- Averaging on finer blocks keeps an average on coarser blocks. -/
theorem avg_avg (hX : X.Ok a) {r s : ℕ} (h : r ≤ s) (i j : Fin T) : ∑ k, X.avg s j k * X.avg r i k = X.avg s j i := by
  rcases lt_or_ge s (L + 1) with hs | hs
  · exact Chain.avg_flat hX (r := ⟨s, hs⟩) h (Chain.row_mem hX le_rfl j) i
  · simp [X.avg_last hs]

/-- The terms of different levels do not meet in the sum of squared lengths. -/
theorem sum_norm_sq (hX : X.Ok a) (w : Fin (L + 1) → Fin T → Euc (Fin M ⊕ ι)) :
    ∑ h, ‖∑ r : Fin (L + 1), ∑ i, (X.avg r i h - X.avg (r + 1) i h) • w r i‖ ^ 2 =
      ∑ h, ∑ r : Fin (L + 1), ‖∑ i, (X.avg r i h - X.avg (r + 1) i h) • w r i‖ ^ 2 := by
  have cross : ∀ r s : Fin (L + 1), r < s → ∑ h, ⟪∑ j, (X.avg s j h - X.avg (s + 1) j h) • w s j,
      ∑ i, (X.avg r i h - X.avg (r + 1) i h) • w r i⟫_ℝ = 0 := fun r s hrs => by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    have h1 : (r : ℕ) + 1 ≤ s := hrs
    rw [← sum_mul]
    simp only [mul_sub, sub_mul, sum_sub_distrib, mul_comm (X.avg r _ _), mul_comm (X.avg (r + 1) _ _),
      avg_avg hX hrs.le, avg_avg hX h1, avg_avg hX (h1.trans (Nat.le_succ _)),
      avg_avg hX ((Nat.le_succ _).trans (h1.trans (Nat.le_succ _))), sub_self, zero_mul]
  simp only [← real_inner_self_eq_norm_sq, sum_inner (s := univ (α := Fin (L + 1))),
    inner_sum (s := univ (α := Fin (L + 1)))]
  rw [sum_comm, sum_comm (s := univ (α := Fin T))]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm, sum_eq_single r (fun s _ hs => ?_) fun h => absurd (mem_univ _) h]
  rcases lt_or_gt_of_ne hs with h | h
  · simpa only [real_inner_comm] using cross s r h
  · simpa only [real_inner_comm] using cross r s h

end Shifts

theorem shiftExists_holds : ShiftExists := by
  intro T M L ι _ _ X a hX h
  refine existsUnique_of_exists_of_unique ?_ ?_
  · choose i hi using fun J => (hX.1 J).1
    choose y hy using fun (r : Fin (L + 1)) k =>
      Shifts.exists_dual hX h fun J => X.avg r (i J) k - X.avg (r + 1) (i J) k
    refine ⟨_, fun r k => (X.span (r + 1)).starProjection (y r k), fun _ => rfl, fun r k =>
      ⟨Submodule.starProjection_apply_mem _ _, fun J hJ j hj => ?_⟩⟩
    have e := (hX.1 J).2.1 _ (hi J) j hj
    rw [Shifts.inner_proj X (Nat.lt_succ_iff.2 hJ), hy, Chain.avg_congr hX hJ e,
      Chain.avg_congr hX (Nat.le_succ_of_le hJ) e]
  · rintro Ξ Ξ' ⟨ξ, h1, h2⟩ ⟨ξ', h1', h2'⟩
    ext1 k
    rw [h1, h1']
    refine sum_congr rfl fun r _ => sub_eq_zero.1 (X.eq_zero_of_inner (Submodule.sub_mem _ (h2 r k).1 (h2' r k).1)
      fun J hJ => ?_)
    obtain ⟨i, hi⟩ := (hX.1 J).1
    rw [inner_sub_right, (h2 r k).2 J (Nat.lt_succ_iff.1 hJ) i hi, (h2' r k).2 J (Nat.lt_succ_iff.1 hJ) i hi, sub_self]

theorem underFactor_holds : UnderFactor := by
  rintro T M L ι _ _ X a v Ξ hX ⟨ξ, h1, h2⟩ hv ho
  let w : Fin T → Euc (Fin M ⊕ ι) := fun i => WithLp.toLp 2 (Sum.elim (v i) 0)
  have hw : ∀ J i, ⟪X.padded J, w i⟫_ℝ = v i ⬝ᵥ X.lack J := fun J i => by
    simp [w, PiLp.inner_apply, Chain.padded, dotProduct]
  have e : ∀ (r : Fin (L + 1)) k, ξ r k =
      (X.span (r + 1)).starProjection (∑ i, (X.avg r i k - X.avg (r + 1) i k) • w i) := fun r k => by
    refine Shifts.eq_proj X (h2 r k).1 fun J hJ => ?_
    have hJ' : X.level J ≤ r := Nat.lt_succ_iff.1 hJ
    obtain ⟨i, hi⟩ := (hX.1 J).1
    rw [(h2 r k).2 J hJ' i hi, ← mul_one (_ - _), ← (hX.1 J).2.2.1, ← hv, sum_dotProduct, mul_sum, inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, hw]
    by_cases hj : j ∈ X.miss J
    · have e := (hX.1 J).2.1 _ hi j hj
      rw [Chain.avg_congr hX hJ' e, Chain.avg_congr hX (Nat.le_succ_of_le hJ') e]
    · rw [ho J j hj, mul_zero, mul_zero]
  have whole : ∀ k, ∑ r : Fin (L + 1), ∑ i, (X.avg r i k - X.avg (r + 1) i k) • w i = w k := fun k => by
    rw [sum_comm]
    simp_rw [← sum_smul]
    have one : ∀ i, ∑ r : Fin (L + 1), (X.avg r i k - X.avg (r + 1) i k) = if i = k then 1 else 0 := fun i => by
      rw [Chain.sum_steps fun r => X.avg r i k, X.avg_last le_rfl, sub_zero]
      have := Chain.avg_flat hX (r := 0) (s := 0) le_rfl (u := EuclideanSpace.single k 1)
        (Chain.flat_zero hX ▸ Submodule.mem_top) i
      simpa [Pi.single_apply] using this
    simp [one]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg T)
  calc ∑ k, ‖Ξ k‖ ^ 2 = ∑ k, ‖∑ r : Fin (L + 1), ∑ i,
        (X.avg r i k - X.avg (r + 1) i k) • (X.span (r + 1)).starProjection (w i)‖ ^ 2 := by
        simp only [h1, e, map_sum, map_smul]
    _ = ∑ k, ∑ r : Fin (L + 1), ‖(X.span (r + 1)).starProjection (∑ i, (X.avg r i k - X.avg (r + 1) i k) • w i)‖ ^ 2 := by
        rw [Shifts.sum_norm_sq hX]; simp only [map_sum, map_smul]
    _ ≤ ∑ k, ∑ r : Fin (L + 1), ‖∑ i, (X.avg r i k - X.avg (r + 1) i k) • w i‖ ^ 2 :=
        sum_le_sum fun k _ => sum_le_sum fun r _ =>
          pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2
    _ = ∑ k, v k ⬝ᵥ v k := by
        rw [← Shifts.sum_norm_sq hX fun _ => w]
        refine sum_congr rfl fun k _ => ?_
        rw [whole, EuclideanSpace.real_norm_sq_eq]
        simp [w, dotProduct, sq]

end LowerBounds.Reject.Masked
