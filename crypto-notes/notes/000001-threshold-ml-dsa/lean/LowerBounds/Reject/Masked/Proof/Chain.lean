import LowerBounds.Reject.Masked.Proof.Frame
/-! # Who sees what: the geometry of a chain -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LowerBounds.Reject.Masked.Chain
open Real Finset
open scoped InnerProductSpace

variable {T M L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : Chain T M L ι} {a : Fin M → ℝ}
  {Ξ : Fin T → Euc (Fin M ⊕ ι)}

theorem span_mono (X : Chain T M L ι) : Monotone X.span := fun _ _ h =>
  Submodule.span_mono (Set.image_mono fun _ hJ => lt_of_lt_of_le hJ h)

theorem span_zero (X : Chain T M L ι) : X.span 0 = ⊥ := by simp [span]

theorem padded_mem (X : Chain T M L ι) {J : ι} {r : ℕ} (h : (X.level J : ℕ) < r) : X.padded J ∈ X.span r :=
  Submodule.subset_span ⟨J, h, rfl⟩

/-- A vector of the span that is orthogonal to its generators is zero. -/
theorem eq_zero_of_inner (X : Chain T M L ι) {r : ℕ} {x : Euc (Fin M ⊕ ι)} (hx : x ∈ X.span r)
    (h : ∀ J, (X.level J : ℕ) < r → ⟪X.padded J, x⟫_ℝ = 0) : x = 0 := by
  have : ∀ y ∈ X.span r, ⟪y, x⟫_ℝ = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨J, hJ, rfl⟩ := hy; exact h J hJ
    | zero => exact inner_zero_left _
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul c y _ hy => rw [real_inner_smul_left, hy, mul_zero]
  exact inner_self_eq_zero.1 (this x hx)

/-- The projection on the complement of `U` in `W` is the difference of the two projections. -/
theorem proj_inf {α : Type} [Fintype α] {U W : Submodule ℝ (Euc α)} (h : U ≤ W) (x : Euc α) :
    (W ⊓ Uᗮ).starProjection x = W.starProjection x - U.starProjection x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨W.sub_mem (W.starProjection_apply_mem x)
    (h (U.starProjection_apply_mem x)), (Submodule.mem_orthogonal _ _).2 fun u hu => ?_⟩ fun w hw => ?_
  · have e : W.starProjection x - U.starProjection x = (x - U.starProjection x) - (x - W.starProjection x) := by abel
    rw [e, inner_sub_right, real_inner_comm, U.starProjection_inner_eq_zero x u hu, real_inner_comm,
      W.starProjection_inner_eq_zero x u (h hu), sub_zero]
  · have e : x - (W.starProjection x - U.starProjection x) = (x - W.starProjection x) + U.starProjection x := by abel
    rw [e, inner_add_left, W.starProjection_inner_eq_zero x w hw.1,
      (Submodule.mem_orthogonal _ _).1 hw.2 _ (U.starProjection_apply_mem x), add_zero]

theorem span_orthogonal (X : Chain T M L ι) {s : ℕ} {r : Fin (L + 1)} (h : s ≤ r) : X.span s ⟂ X.fresh r :=
  Submodule.isOrtho_iff_inner_eq.2 fun _ hu _ hv => (Submodule.mem_orthogonal _ _).1 hv.2 _ (X.span_mono h hu)

theorem fresh_orthogonal (X : Chain T M L ι) : Pairwise fun r r' => X.fresh r ⟂ X.fresh r' := fun r r' h => by
  rcases lt_or_gt_of_ne h with h | h
  · exact (X.span_orthogonal (s := r + 1) h).mono_left inf_le_left
  · exact ((X.span_orthogonal (s := r' + 1) h).mono_left inf_le_left).symm

/-- A sum of differences over the levels. -/
theorem sum_steps {G : Type} [AddCommGroup G] (f : ℕ → G) : ∑ r : Fin (L + 1), (f r - f (r + 1)) = f 0 - f (L + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun r => f r - f (r + 1)), sum_range_sub']

/-- A vector of the whole span is the sum of its parts on the levels. -/
theorem sum_fresh (X : Chain T M L ι) {x : Euc (Fin M ⊕ ι)} (hx : x ∈ X.span (L + 1)) :
    ∑ r, (X.fresh r).starProjection x = x := by
  have e : ∀ r : Fin (L + 1), (X.fresh r).starProjection x =
      -(X.span r).starProjection x - -(X.span (r + 1)).starProjection x := fun r => by
    rw [fresh, proj_inf (X.span_mono (Nat.le_succ _))]; abel
  have e0 : (X.span 0).starProjection x = 0 := by simp [span_zero]
  simp_rw [e]
  rw [sum_steps fun r => -(X.span r).starProjection x, e0, Submodule.starProjection_eq_self_iff.2 hx]; simp

theorem shift_mem (h : X.Shift Ξ) (i : Fin T) : Ξ i ∈ X.span (L + 1) := by
  obtain ⟨ξ, h1, h2⟩ := h
  rw [h1]
  exact Submodule.sum_mem _ fun r _ => X.span_mono (Nat.succ_le_of_lt r.2) (h2 r i).1

theorem flat_antitone (hX : X.Ok a) : Antitone X.flat := fun r r' h _ hu i j e => hu i j (hX.2.2.1 r r' h i j e)

theorem flat_zero (hX : X.Ok a) : X.flat 0 = ⊤ := eq_top_iff.2 fun _ _ _ _ e => by rw [hX.2.1 e]

/-- The row of the averaging matrix is the same for two signers of one block. -/
theorem avg_congr (hX : X.Ok a) {r : Fin (L + 1)} {s : ℕ} (hs : (r : ℕ) ≤ s) {i j : Fin T} (e : X.block r i = X.block r j)
    (k : Fin T) : X.avg s i k = X.avg s j k := by
  unfold avg
  split_ifs with h h1 h2 h2
  · rw [hX.2.2.1 r ⟨s, h⟩ hs i j e]
  · exact absurd ((hX.2.2.1 r ⟨s, h⟩ hs i j e).symm.trans h1) h2
  · exact absurd ((hX.2.2.1 r ⟨s, h⟩ hs i j e).trans h2) h1
  · rfl
  · rfl

theorem avg_symm (X : Chain T M L ι) (s : ℕ) (i j : Fin T) : X.avg s i j = X.avg s j i := by
  unfold avg
  split_ifs with h h1 h2 h2
  · rw [h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl
  · rfl

theorem avg_last (X : Chain T M L ι) {s : ℕ} (hs : L + 1 ≤ s) (i j : Fin T) : X.avg s i j = 0 := dif_neg (not_lt.2 hs)

/-- A row of the averaging matrix is constant on blocks. -/
theorem row_mem (hX : X.Ok a) {r : Fin (L + 1)} {s : ℕ} (hs : (r : ℕ) ≤ s) (i : Fin T) :
    (WithLp.toLp 2 (X.avg s i) : Euc (Fin T)) ∈ X.flat r := fun j k e => by
  change X.avg s i j = X.avg s i k
  rw [X.avg_symm s i j, X.avg_symm s i k, avg_congr hX hs e]

/-- Averaging keeps a vector that is constant on blocks. -/
theorem avg_flat (hX : X.Ok a) {r : Fin (L + 1)} {s : ℕ} (hs : s ≤ r) {u : Euc (Fin T)} (hu : u ∈ X.flat r) (i : Fin T) :
    ∑ h, u h * X.avg s i h = u i := by
  have hl : s < L + 1 := lt_of_le_of_lt hs r.2
  have hc : (#{k | X.block ⟨s, hl⟩ k = X.block ⟨s, hl⟩ i} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨i, by simp⟩)
  have e : ∀ h, u h * X.avg s i h = if X.block ⟨s, hl⟩ h = X.block ⟨s, hl⟩ i then
      u i / #{k | X.block ⟨s, hl⟩ k = X.block ⟨s, hl⟩ i} else 0 := fun h => by
    rw [avg, dif_pos hl]
    by_cases hb : X.block ⟨s, hl⟩ h = X.block ⟨s, hl⟩ i
    · rw [if_pos hb, if_pos hb.symm, flat_antitone hX (show ⟨s, hl⟩ ≤ r from hs) hu h i hb, mul_one_div]
    · rw [if_neg hb, if_neg fun e => hb e.symm, mul_zero]
  simp_rw [e]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc]

/-- Averaging kills a vector that is orthogonal to all vectors that are constant on finer blocks. -/
theorem avg_perp (hX : X.Ok a) {r : Fin (L + 1)} {s : ℕ} (hs : (r : ℕ) ≤ s) {u : Euc (Fin T)} (hu : u ∈ (X.flat r)ᗮ)
    (i : Fin T) : ∑ h, u h * X.avg s i h = 0 := by
  have := (Submodule.mem_orthogonal _ _).1 hu _ (row_mem hX hs i)
  simpa [PiLp.inner_apply] using this

/-- The product of a padded vector with a combination of the vectors of one level. -/
theorem inner_level {ξ : Fin T → Euc (Fin M ⊕ ι)} {r : ℕ} {J : ι} {i : Fin T}
    (h : ∀ h, ⟪X.padded J, ξ h⟫_ℝ = X.avg r i h - X.avg (r + 1) i h) (u : Euc (Fin T)) :
    ⟪X.padded J, ∑ h, u h • ξ h⟫_ℝ = ∑ h, u h * X.avg r i h - ∑ h, u h * X.avg (r + 1) i h := by
  simp only [inner_sum, real_inner_smul_right, h, mul_sub, sum_sub_distrib]

/-- A combination of the vectors of one level vanishes if the two averages agree. -/
theorem level_zero (hX : X.Ok a) {ξ : Fin T → Euc (Fin M ⊕ ι)} {r : Fin (L + 1)}
    (h : ∀ h, ξ h ∈ X.span (r + 1) ∧ ∀ J, X.level J ≤ r → ∀ i ∈ X.miss J,
      ⟪X.padded J, ξ h⟫_ℝ = X.avg r i h - X.avg (r + 1) i h) {u : Euc (Fin T)}
    (hu : ∀ i, ∑ h, u h * X.avg r i h = ∑ h, u h * X.avg (r + 1) i h) : ∑ h, u h • ξ h = 0 := by
  refine X.eq_zero_of_inner (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h k).1) fun J hJ => ?_
  obtain ⟨i, hi⟩ := (hX.1 J).1
  rw [inner_level fun k => (h k).2 J (Nat.lt_succ_iff.1 hJ) i hi, hu, sub_self]

theorem sum_shift {ξ : Fin (L + 1) → Fin T → Euc (Fin M ⊕ ι)} (h : ∀ h, Ξ h = ∑ r, ξ r h) (u : Euc (Fin T)) :
    ∑ h, u h • Ξ h = ∑ r, ∑ h, u h • ξ r h := by
  simp_rw [h, smul_sum]; exact sum_comm

/-- On a vector that is constant on the blocks, the shift has the product `u(A_J)` with the padded vector of `J`. -/
theorem shift_inner (hX : X.Ok a) (h : X.Shift Ξ) {J : ι} {u : Euc (Fin T)} (hu : u ∈ X.flat (X.level J)) {i : Fin T}
    (hi : i ∈ X.miss J) : ⟪X.padded J, ∑ h, u h • Ξ h⟫_ℝ = u i := by
  obtain ⟨ξ, h1, h2⟩ := h
  have e : ∀ r : Fin (L + 1), ⟪X.padded J, ∑ h, u h • ξ r h⟫_ℝ =
      ∑ h, u h * X.avg r i h - ∑ h, u h * X.avg (r + 1) i h := fun r => by
    rcases le_or_gt (X.level J) r with hr | hr
    · exact inner_level (fun k => (h2 r k).2 J hr i hi) u
    · have : ∀ i, ∑ h, u h * X.avg r i h = ∑ h, u h * X.avg (r + 1) i h := fun i => by
        rw [avg_flat hX hr.le hu, avg_flat hX (Nat.succ_le_of_lt hr) hu]
      rw [level_zero hX (h2 r) this, inner_zero_right, this, sub_self]
  rw [sum_shift h1, inner_sum]
  simp_rw [e]
  rw [sum_steps fun r => ∑ h, u h * X.avg r i h, avg_flat hX (Nat.zero_le _) hu]
  simp [X.avg_last le_rfl]

/-- The part of the shift on level `r` reads only the part of `u` that is constant on the blocks of level `r`. -/
theorem shift_blind (hX : X.Ok a) (h : X.Shift Ξ) {r : Fin (L + 1)} {u : Euc (Fin T)} (hu : u ∈ (X.flat r)ᗮ) :
    (X.fresh r).starProjection (∑ h, u h • Ξ h) = 0 := by
  obtain ⟨ξ, h1, h2⟩ := h
  rw [sum_shift h1, map_sum]
  refine sum_eq_zero fun r' _ => ?_
  rcases le_or_gt r r' with hr | hr
  · rw [level_zero hX (h2 r') fun i => by rw [avg_perp hX hr hu, avg_perp hX (Nat.le_succ_of_le hr) hu], map_zero]
  · exact (Submodule.starProjection_apply_eq_zero_iff _).2 (X.span_orthogonal (s := r' + 1) hr
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h2 r' k).1))

/-- The first level is the span of the vectors of the coalitions that miss one signer. -/
theorem fresh_zero (hX : X.Ok a) : X.fresh 0 = Submodule.span ℝ (Set.range fun h => X.padded (X.first h)) := by
  rw [fresh, Fin.val_zero, span_zero, Submodule.bot_orthogonal_eq_top, inf_top_eq, span]
  congr 1
  ext x
  constructor
  · rintro ⟨J, hJ, rfl⟩
    obtain ⟨h, rfl⟩ := (hX.2.2.2.2 J).1 (Fin.ext (Nat.lt_one_iff.1 hJ))
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, by simp [(hX.2.2.2.2 _).2 ⟨h, rfl⟩], rfl⟩

end LowerBounds.Reject.Masked.Chain
