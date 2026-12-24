import LowerBounds.Reject.Masked.Counts.Proof.Defs
import LowerBounds.Reject.Masked.Counts.Proof.DualCore
import LowerBounds.Reject.Masked.Proof.Chain
/-! # The first level: dual vectors and their eigenvalues -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts
open Real Finset
open scoped InnerProductSpace

variable {T M L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : Chain T M L ι} {a : Fin M → ℝ}
  {Ξ : Fin T → Euc (Fin M ⊕ ι)} {μ : ℝ}

namespace Dual

theorem inner_padded {J J' : ι} (h : 0 ≤ X.pad J) :
    ⟪X.padded J, X.padded J'⟫_ℝ = X.lack J ⬝ᵥ X.lack J' + if J = J' then X.pad J else 0 := by
  rw [PiLp.inner_apply]
  by_cases e : J = J'
  · subst e
    simp [Chain.padded, dotProduct, ← sq, sq_sqrt h]
  · simp [Chain.padded, dotProduct, e, Ne.symm e, mul_comm]

theorem norm_padded (hX : X.Ok a) (J : ι) : ‖X.padded J‖ ^ 2 ≤ 1 + X.pad J := by
  rw [← real_inner_self_eq_norm_sq, inner_padded (hX.1 J).2.2.2.2, if_pos rfl]
  linarith [(hX.1 J).2.2.2.1]

omit [Fintype ι] [DecidableEq ι] in
theorem first_injective (hX : X.Ok a) : Function.Injective X.first := fun i j e =>
  singleton_injective ((hX.2.2.2.1 i).symm.trans (e ▸ hX.2.2.2.1 j))

theorem proj_mem (hX : X.Ok a) (y : Euc (Fin M ⊕ ι)) :
    (X.fresh 0).starProjection y ∈ Submodule.span ℝ (Set.range fun h => X.padded (X.first h)) :=
  Chain.fresh_zero hX ▸ Submodule.starProjection_apply_mem _ _

theorem sum_eq (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) (hT : 0 < T) :
    ∑ h, ‖(X.fresh 0).starProjection (Ξ h)‖ ^ 2 = T * one X Ξ := by
  rw [one, value, mul_div_cancel₀ _ (Nat.cast_pos.2 hT).ne']

omit [Fintype ι] [DecidableEq ι] in
theorem head_ok (hX : X.Ok a) : (head X).Ok a :=
  ⟨fun h => ⟨(hX.1 _).1, fun i hi j hj => by
      have e1 : i = h := by simpa [head, hX.2.2.2.1] using hi
      have e2 : j = h := by simpa [head, hX.2.2.2.1] using hj
      rw [e1, e2], (hX.1 _).2.2⟩, Fin.val_injective, fun _ _ _ _ _ h => h, hX.2.2.2.1,
    fun J => ⟨fun _ => ⟨J, rfl⟩, fun _ => rfl⟩⟩

end Dual
open LowerBounds.Reject.Masked.Counts.Dual

/-- The parts of the shifts on the first level are dual to its padded vectors. -/
theorem inner_first (hX : X.Ok a) (h : X.Shift Ξ) (i j : Fin T) :
    ⟪X.padded (X.first i), (X.fresh 0).starProjection (Ξ j)⟫_ℝ = if i = j then 1 else 0 := by
  have hm : X.padded (X.first i) ∈ X.fresh 0 := Chain.fresh_zero hX ▸ Submodule.subset_span ⟨i, rfl⟩
  have e := (X.fresh 0).starProjection_inner_eq_zero (Ξ j) _ hm
  rw [real_inner_comm, inner_sub_right, sub_eq_zero] at e
  have := Chain.shift_inner hX h (J := X.first i) (u := EuclideanSpace.single j 1)
    (by rw [(hX.2.2.2.2 _).2 ⟨i, rfl⟩, Chain.flat_zero hX]; trivial) (i := i) (by simp [hX.2.2.2.1])
  rw [← e]
  simpa [Pi.single_apply] using this

theorem share_zero (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) : X.share Ξ 0 = one X Ξ / value Ξ := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [Chain.share, one, value]
  · rw [Chain.share, one, value, value, div_div_div_cancel_right₀ (Nat.cast_pos.2 hT).ne']

theorem one_le_value (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) : one X Ξ ≤ value Ξ :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ =>
    pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2) (Nat.cast_nonneg T)

theorem one_eq_value {X : Chain T M 0 ι} (h : X.Shift Ξ) : one X Ξ = value Ξ := by
  have : ∀ i, (X.fresh 0).starProjection (Ξ i) = Ξ i := fun i => by
    simpa using X.sum_fresh (Chain.shift_mem h i)
  simp only [one, this]

theorem le_one (hT : 0 < T) (hX : X.Ok a) (h : X.Shift Ξ) (hμ : ∀ i, X.pad (X.first i) = μ) : 1 / (1 + μ) ≤ one X Ξ := by
  have h0 : 0 < 1 + μ := by linarith [hμ ⟨0, hT⟩, (hX.1 (X.first ⟨0, hT⟩)).2.2.2.2]
  have := sum_le_sum fun i (_ : i ∈ univ) => one_le (inner_first hX h) (fun i => hμ i ▸ norm_padded hX _) i
  rw [← mul_sum, sum_eq X Ξ hT, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm] at this
  rw [div_le_iff₀' h0]
  exact le_of_mul_le_mul_left this (Nat.cast_pos.2 hT)

theorem Dual.peak_first (hT : 0 < T) (hX : X.Ok a) (h : X.Shift Ξ) (hμ : ∀ i, X.pad (X.first i) = μ) (c : Fin T → ℝ) :
    ‖∑ i, c i • (X.fresh 0).starProjection (Ξ i)‖ ^ 2 ≤ (T * one X Ξ - (T - 1) ^ 2 / (T * (1 + μ))) * ∑ i, c i ^ 2 := by
  have h0 : 0 < 1 + μ := by linarith [hμ ⟨0, hT⟩, (hX.1 (X.first ⟨0, hT⟩)).2.2.2.2]
  have := peak (inner_first hX h) (fun i => hμ i ▸ norm_padded hX _) h0 (by simpa using hT) c
  rwa [sum_eq X Ξ hT, Fintype.card_fin] at this

theorem peak_of_le (hT : 0 < T) (hX : X.Ok a) (h : X.Shift Ξ) (hμ : ∀ i, X.pad (X.first i) = μ) {F : ℝ} (hF : one X Ξ ≤ F) :
    X.Peak Ξ (1 - (T - 1) ^ 2 / (T ^ 2 * (1 + μ) * F)) := fun c => by
  have h0 : 0 < 1 + μ := by linarith [hμ ⟨0, hT⟩, (hX.1 (X.first ⟨0, hT⟩)).2.2.2.2]
  have h1 : 0 < one X Ξ := (one_div_pos.2 h0).trans_le (le_one hT hX h hμ)
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hF0 := h1.trans_le hF
  refine (peak_first hT hX h hμ c).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  have e : (1 - (T - 1 : ℝ) ^ 2 / (T ^ 2 * (1 + μ) * F)) * (T * one X Ξ) =
      T * one X Ξ - (T - 1) ^ 2 / (T * (1 + μ)) * (one X Ξ / F) := by field_simp
  rw [sum_eq X Ξ hT, e]
  exact sub_le_sub_left (mul_le_of_le_one_right (by positivity) ((div_le_one hF0).2 hF)) _

theorem peak_one (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) : X.Peak Ξ 1 := fun c => by
  rw [one_mul, mul_comm]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun h => |c h|) fun h => ‖(X.fresh 0).starProjection (Ξ h)‖) |>.trans
    (by simp only [sq_abs, le_refl])
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (by simp only [norm_smul, norm_eq_abs, le_refl])) 2

theorem Dual.sum_padded (hX : X.Ok a) (hμ : ∀ i, X.pad (X.first i) = μ) (c : Fin T → ℝ) :
    ∑ h, c h ^ 2 * ‖X.padded (X.first h)‖ ^ 2 ≤ (1 + μ) * ∑ h, c h ^ 2 := by
  rw [mul_comm, sum_mul]
  exact sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hμ h ▸ norm_padded hX _) (sq_nonneg _)

theorem gap_of_le (hT : 0 < T) (hX : X.Ok a) (h : X.Shift Ξ) (hμ : ∀ i, X.pad (X.first i) = μ) {F : ℝ} (hF : one X Ξ ≤ F) :
    X.Gap (1 / ((1 + μ) * (T * F - (T - 1) ^ 2 / (T * (1 + μ))))) := fun c => by
  have h0 : 0 < 1 + μ := by linarith [hμ ⟨0, hT⟩, (hX.1 (X.first ⟨0, hT⟩)).2.2.2.2]
  have hT' : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
  have h1 : T * one X Ξ ≤ T * F := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg T)
  have ht : 0 < T * F - (T - 1 : ℝ) ^ 2 / (T * (1 + μ)) := by
    have h2 := (div_le_iff₀ h0).1 ((le_one hT hX h hμ).trans hF)
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (T : ℝ))]
  have := gap (inner_first hX h) ht.le ((peak_first hT hX h hμ c).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_right h1 _) (sum_nonneg fun _ _ => sq_nonneg _)))
  rw [one_div, inv_mul_le_iff₀ (mul_pos h0 ht), mul_assoc]
  exact (sum_padded hX hμ c).trans (mul_le_mul_of_nonneg_left this h0.le)

theorem gap_pad (hX : X.Ok a) (hμ : ∀ i, X.pad (X.first i) = μ) : X.Gap (μ / (1 + μ)) := fun c => by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  have hm : 0 ≤ μ := hμ ⟨0, hT⟩ ▸ (hX.1 (X.first ⟨0, hT⟩)).2.2.2.2
  have e : ‖∑ h, c h • X.padded (X.first h)‖ ^ 2 =
      (∑ h, c h • X.lack (X.first h)) ⬝ᵥ (∑ h, c h • X.lack (X.first h)) + μ * ∑ h, c h ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      inner_padded (hX.1 _).2.2.2.2, (first_injective hX).eq_iff, hμ, mul_add, sum_add_distrib, sum_dotProduct,
      dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true,
      mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have h1 := mul_le_mul_of_nonneg_left (sum_padded hX hμ c) (show 0 ≤ μ / (1 + μ) by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)] at h1
  rw [e]
  exact h1.trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => mul_self_nonneg _))

theorem headValue_holds : HeadValue := by
  intro T M L ι _ _ X a Ξ Ξ₀ hX h h₀
  refine ⟨head_ok hX, ?_⟩
  rw [← one_eq_value h₀, one, one, value, value]
  congr 1
  refine sum_congr rfl fun j _ => norm_eq (inner_first (head_ok hX) h₀) (inner_first hX h) (fun i k => ?_)
    (proj_mem (head_ok hX) _) (proj_mem hX _)
  rw [inner_padded ((head_ok hX).1 _).2.2.2.2, inner_padded (hX.1 _).2.2.2.2]
  simp only [(first_injective hX).eq_iff]
  rfl

theorem Dual.gram_even {γ : ℝ} (hp : ∀ J, X.pad J = 0)
    (hG : ∀ i j, X.lack (X.first i) ⬝ᵥ X.lack (X.first j) = if i = j then 1 else γ) (i j : Fin T) :
    ⟪X.padded (X.first i), X.padded (X.first j)⟫_ℝ = if i = j then 1 else γ := by
  rw [inner_padded (hp _).ge, hp, ite_self, add_zero, hG]

/-- With no pads, unit vectors and equal products `γ`. -/
theorem gap_even {γ : ℝ} (h0 : 0 ≤ γ) (hp : ∀ J, X.pad J = 0)
    (hG : ∀ i j, X.lack (X.first i) ⬝ᵥ X.lack (X.first j) = if i = j then 1 else γ) : X.Gap (1 - γ) := fun c => by
  simpa only [← real_inner_self_eq_norm_sq (X.padded _), gram_even hp hG, if_true, mul_one] using
    Dual.gap_even h0 (gram_even hp hG) c

theorem one_even {γ : ℝ} (hT : 0 < T) (hX : X.Ok a) (h : X.Shift Ξ) (h0 : 0 ≤ γ) (h1 : γ < 1) (hp : ∀ J, X.pad J = 0)
    (hG : ∀ i j, X.lack (X.first i) ⬝ᵥ X.lack (X.first j) = if i = j then 1 else γ) :
    one X Ξ = (1 - γ / (1 + (T - 1) * γ)) / (1 - γ) ∧ X.Peak Ξ (1 / (T * (1 - γ / (1 + (T - 1) * γ)))) := by
  have hT' : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
  have h2 : 0 < 1 + (T - 1 : ℝ) * γ := by nlinarith [mul_nonneg (sub_nonneg.2 hT') h0]
  have h3 : 0 < 1 - γ / (1 + (T - 1 : ℝ) * γ) := by
    rw [sub_pos, div_lt_one h2]; nlinarith [mul_nonneg (sub_nonneg.2 hT') h0]
  have h4 := sub_pos.2 h1
  have e : ∑ j, ‖(X.fresh 0).starProjection (Ξ j)‖ ^ 2 = T * ((1 - γ / (1 + (T - 1) * γ)) / (1 - γ)) := by
    rw [sum_congr rfl fun j _ => norm_even (inner_first hX h) h1 (by simpa using h2) (gram_even hp hG) (proj_mem hX _)]
    simp
  refine ⟨by rw [one, value, e, mul_div_cancel_left₀ _ (by positivity)], fun c => ?_⟩
  have e2 : 1 / (T * (1 - γ / (1 + (T - 1 : ℝ) * γ))) * (T * ((1 - γ / (1 + (T - 1) * γ)) / (1 - γ))) = (1 - γ)⁻¹ := by
    generalize 1 - γ / (1 + (T - 1 : ℝ) * γ) = q at h3
    field_simp
  rw [e, e2, le_inv_mul_iff₀ h4]
  exact peak_even (inner_first hX h) h0 (gram_even hp hG) (fun j => proj_mem hX _) c

end LowerBounds.Reject.Masked.Counts
