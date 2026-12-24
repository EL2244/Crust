import LowerBounds.Reject.Masked.Counts.Proof.Value
/-! # Raising the later pads lowers the chain value continuously -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LowerBounds.Reject.Masked.Counts
open Real Finset Filter Topology
open scoped InnerProductSpace

namespace Lift
variable {T M L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : Chain T M L ι} {a : Fin M → ℝ}
  {Ξ Ξ' : Fin T → Euc (Fin M ⊕ ι)}

theorem inner_padded (X : Chain T M L ι) (J : ι) (y : Euc (Fin M ⊕ ι)) :
    ⟪X.padded J, y⟫_ℝ = ∑ k, y (Sum.inl k) * X.lack J k + y (Sum.inr J) * √(X.pad J) := by
  simp [PiLp.inner_apply, Chain.padded]

theorem norm_split (y : Euc (Fin M ⊕ ι)) : ‖y‖ ^ 2 = ∑ k, y (Sum.inl k) ^ 2 + ∑ J, y (Sum.inr J) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]

theorem ok_pad (hX : X.Ok a) {p : ι → ℝ} (hp : ∀ J, 0 < p J) : ({ X with pad := p } : Chain T M L ι).Ok a :=
  ⟨fun J => ⟨(hX.1 J).1, (hX.1 J).2.1, (hX.1 J).2.2.1, (hX.1 J).2.2.2.1, (hp J).le⟩, hX.2⟩

/-- If no pad falls by more than a factor `c`, the value rises by at most this factor. -/
theorem compare (hX : X.Ok a) {p : ι → ℝ} (hp : ∀ J, 0 < p J) {c : ℝ} (hc : 1 ≤ c) (hle : ∀ J, X.pad J ≤ c * p J)
    (h : X.Shift Ξ) (h' : ({ X with pad := p } : Chain T M L ι).Shift Ξ') : value Ξ' ≤ c * value Ξ := by
  obtain ⟨ξ, h1, h2⟩ := h
  have key := Value.le_of_products (ok_pad hX hp) h'
    (fun r k => WithLp.toLp 2 (Sum.elim (fun m => ξ r k (Sum.inl m)) fun J => ξ r k (Sum.inr J) * (√(X.pad J) / √(p J))))
    fun r k J hJ i hi => by
      have := (h2 r k).2 J hJ i hi
      rw [inner_padded] at this ⊢
      refine Eq.trans ?_ this
      have := (sqrt_pos.2 (hp J)).ne'
      simp only [Sum.elim_inl, Sum.elim_inr]
      field_simp
  rw [value, value, ← mul_div_assoc, Value.sum_parts hX h1 h2, mul_sum]
  refine div_le_div_of_nonneg_right (key.trans (sum_le_sum fun k _ => ?_)) (Nat.cast_nonneg T)
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [norm_split, norm_split, mul_add]
  refine add_le_add (le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) hc) ?_
  rw [mul_sum]
  refine sum_le_sum fun J _ => ?_
  simp only [Sum.elim_inr]
  rw [mul_pow, div_pow, sq_sqrt (hX.1 J).2.2.2.2, sq_sqrt (hp J).le, mul_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hp J)).2 (hle J)) (sq_nonneg _)

theorem raise_pos (hp : ∀ J, 0 < X.pad J) {t : ℝ} (ht : 0 < t) (J : ι) : 0 < (raise X t).pad J := by
  simp only [raise]
  split_ifs
  exacts [hp J, mul_pos ht (hp J)]

/-- The parts of the shifts on the first level are dual to its padded vectors. -/
theorem dual (hX : X.Ok a) (h : X.Shift Ξ) (k i : Fin T) :
    ⟪X.padded (X.first k), (X.fresh 0).starProjection (Ξ i)⟫_ℝ = if k = i then 1 else 0 := by
  have h0 : X.level (X.first k) = 0 := (hX.2.2.2.2 _).2 ⟨k, rfl⟩
  have hm : X.padded (X.first k) ∈ X.fresh 0 := by
    rw [Chain.fresh_zero hX]; exact Submodule.subset_span ⟨k, rfl⟩
  have e := (X.fresh 0).starProjection_inner_eq_zero (Ξ i) _ hm
  rw [real_inner_comm, inner_sub_right, sub_eq_zero] at e
  have := Chain.shift_inner hX h (J := X.first k) (u := EuclideanSpace.single i 1)
    (by rw [h0, Chain.flat_zero hX]; exact Submodule.mem_top) (i := k) (by simp [hX.2.2.2.1])
  rw [← e]
  simpa [Pi.single_apply] using this

/-- For large pads the value comes near that of the first level. -/
theorem far (hX : X.Ok a) (hp : ∀ J, 0 < X.pad J) (h : X.Shift Ξ) :
    ∃ C : ℝ, ∀ t Ξ', 0 < t → (raise X t).Shift Ξ' → value Ξ' ≤ one X Ξ + C / t := by
  choose i hi using fun J => (hX.1 J).1
  let η : Fin (L + 1) → Fin T → Euc (Fin M ⊕ ι) := fun r k =>
    ∑ j, (X.avg r j k - X.avg (r + 1) j k) • (X.fresh 0).starProjection (Ξ j)
  let c : Fin (L + 1) → Fin T → ι → ℝ := fun r k J =>
    X.avg r (i J) k - X.avg (r + 1) (i J) k - ∑ m, η r k (Sum.inl m) * X.lack J m
  refine ⟨(∑ k, ∑ r, ∑ J, c r k J ^ 2 / X.pad J) / T, fun t Ξ' ht h' => ?_⟩
  have key := Value.le_of_products (ok_pad hX (raise_pos hp ht)) h'
    (fun r k => WithLp.toLp 2 (Sum.elim (fun m => η r k (Sum.inl m)) fun J =>
      if X.level J = 0 then η r k (Sum.inr J) else c r k J / √(t * X.pad J)))
    fun r k J hJ j hj => by
      rw [inner_padded]
      by_cases h0 : X.level J = 0
      · obtain ⟨l, rfl⟩ := (hX.2.2.2.2 J).1 h0
        obtain rfl : j = l := by simpa [hX.2.2.2.1] using hj
        have : ⟪X.padded (X.first j), η r k⟫_ℝ = X.avg r j k - X.avg (r + 1) j k := by
          simp [η, inner_sum, real_inner_smul_right, dual hX h]
        rw [inner_padded] at this
        refine Eq.trans ?_ this
        simp [raise, h0]
      · have e := (hX.1 J).2.1 _ (hi J) j hj
        have := (sqrt_pos.2 (mul_pos ht (hp J))).ne'
        simp only [raise, h0, Sum.elim_inl, Sum.elim_inr, if_false, div_mul_cancel₀ _ this, c]
        change _ = X.avg r j k - X.avg (r + 1) j k
        rw [Chain.avg_congr hX hJ e, Chain.avg_congr hX (Nat.le_succ_of_le hJ) e]
        ring
  have e : ∑ k, ∑ r, ‖η r k‖ ^ 2 = ∑ k, ‖(X.fresh 0).starProjection (Ξ k)‖ ^ 2 := by
    rw [← Shifts.sum_norm_sq hX fun _ j => (X.fresh 0).starProjection (Ξ j)]
    simp only [Value.sum_whole hX]
  rw [one, value, value, div_right_comm, ← add_div, ← e]
  refine div_le_div_of_nonneg_right (key.trans ?_) (Nat.cast_nonneg T)
  rw [sum_div, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [sum_div, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [norm_split, norm_split, add_assoc, sum_div, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun J _ => ?_)
  have := hp J
  simp only [Sum.elim_inr]
  split_ifs
  · exact le_add_of_nonneg_right (by positivity)
  · rw [div_pow, sq_sqrt (by positivity), div_div, mul_comm t]
    exact le_add_of_nonneg_left (sq_nonneg _)

end Lift

theorem raise_of (h0 : ShiftExists) : Raise := by
  intro T M L ι _ _ X a Ξ v hX hp h hlt hle
  have pos : ∀ s : ℝ, 0 < max s 1 := fun s => lt_max_of_lt_right one_pos
  choose Z hZ _ using fun s : ℝ =>
    h0 T M L ι (raise X (max s 1)) a (Lift.ok_pad hX (Lift.raise_pos hp (pos s))) (Or.inl (Lift.raise_pos hp (pos s)))
  have cmp : ∀ s s', value (Z s') ≤ max 1 (max s 1 / max s' 1) * value (Z s) := fun s s' =>
    Lift.compare (X := raise X (max s 1)) (Lift.ok_pad hX (Lift.raise_pos hp (pos s))) (Lift.raise_pos hp (pos s'))
      (le_max_left _ _) (fun J => by
        have := hp J
        simp only [raise]
        split_ifs
        · exact le_mul_of_one_le_left this.le (le_max_left _ _)
        · rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (pos s')).1 (le_max_right _ _)) this.le) (hZ s) (hZ s')
  have cont : Continuous fun s => value (Z s) := continuous_iff_continuousAt.2 fun s => by
    have g : Continuous fun s' : ℝ => max s' 1 := by fun_prop
    have up : Continuous fun s' => max 1 (max s 1 / max s' 1) * value (Z s) :=
      (continuous_const.max (continuous_const.div g fun s' => (pos s').ne')).mul continuous_const
    have lo : Continuous fun s' => value (Z s) / max 1 (max s' 1 / max s 1) :=
      continuous_const.div (continuous_const.max (g.div_const _)) fun s' => (lt_max_of_lt_left one_pos).ne'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun s' => value (Z s) / max 1 (max s' 1 / max s 1))
      (h := fun s' => max 1 (max s 1 / max s' 1) * value (Z s)) ?_ ?_ (fun s' => ?_) fun s' => cmp s s'
    · simpa [div_self (pos s).ne'] using lo.tendsto s
    · simpa [div_self (pos s).ne'] using up.tendsto s
    · exact (div_le_iff₀' (lt_max_of_lt_left one_pos)).2 (cmp s' s)
  obtain ⟨C, hC⟩ := Lift.far hX hp h
  have start : v ≤ value (Z 1) := hle.trans (by
    simpa using Lift.compare (X := raise X (max 1 1)) (Lift.ok_pad hX (Lift.raise_pos hp (pos 1))) hp le_rfl
      (fun J => by simp [raise]) (hZ 1) h)
  have stop : value (Z (C / (v - one X Ξ))) ≤ v := by
    have hd := sub_pos.2 hlt
    refine (hC _ _ (pos _) (hZ _)).trans ?_
    rw [← le_sub_iff_add_le', div_le_iff₀ (pos _), ← div_le_iff₀' hd]
    exact le_max_left _ _
  obtain ⟨s, hs⟩ := intermediate_value_univ _ _ cont ⟨stop, start⟩
  exact ⟨max s 1, Z s, le_max_right _ _, hZ s, hs⟩

end LowerBounds.Reject.Masked.Counts
