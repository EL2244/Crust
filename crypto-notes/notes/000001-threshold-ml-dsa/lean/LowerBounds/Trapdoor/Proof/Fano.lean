import LowerBounds.Trapdoor.Proof.Count
/-! # The counting claim for one merge

`CountClaim` follows from `fano` with `α = min ζ (1/2)`. The hits that `fano` counts are at least the decoders' chances to be
right in a trial, and a key that falls short of min-entropy `κ` is counted with no entropy at all. -/
noncomputable section
namespace LowerBounds.Trapdoor
open Classical Function Common
open scoped ENNReal

variable {Γ : Scheme} {u : ℕ}

namespace Merge
variable (S : Merge Γ u)

/-- The signers' distributions on a view. -/
def signs (w : S.View) (i : Fin u) : PMF (Option Γ.Sig) := distr (Γ.sign (w.1 i).2 (S.msg i))
/-- The inner prover on any list of signatures, with a fixed output if a signer gave up. -/
def proveAll [Nonempty S.Y] (w : S.View) (σ : Fin u → Option Γ.Sig) : PMF S.Y :=
  match allSome σ with
  | some s => S.inner w.2 (pub w.1) s
  | none => PMF.pure (Classical.arbitrary S.Y)

theorem trial_eq (w : S.View) : S.trial w = (each u (S.signs w)).bind fun σ => match allSome σ with
    | some s => (S.inner w.2 (pub w.1) s).map fun y => some (s, y)
    | none => PMF.pure none := rfl

theorem missTest_eq (j : Fin u) (d : S.Decoder) (w : S.View) : S.missTest j d w = (S.trial w).bind fun t => match t with
    | some (σ, y) => (d w y).map fun g => decide (g ≠ σ j)
    | none => PMF.pure true := rfl

theorem allSome_get {Sg : Type} {σ : Fin u → Option Sg} {s : Fin u → Sg} (h : allSome σ = some s) (i : Fin u) :
    σ i = some (s i) := by
  unfold allSome at h
  split_ifs at h with hs
  · cases h; simp
  
/-- A decoder is right in a trial at most as often as `fano` counts a hit. -/
theorem right_le_hits [Nonempty S.Y] (j : Fin u) (d : S.Decoder) (w : S.View) :
    S.missTest j d w false ≤ ex (each u (S.signs w)) fun σ => ex (S.proveAll w σ) fun y => hitAt (d w) (σ j) y := by
  rw [missTest_eq, PMF.bind_apply]
  change ex (S.trial w) _ ≤ _
  rw [trial_eq, ex_bind]
  refine ex_mono _ fun σ => ?_
  rcases hσ : allSome σ with _ | s
  · simp only; rw [ex_pure]; simp
  · simp only [hσ, proveAll]; rw [ex_map]
    refine ex_mono _ fun y => ?_
    rw [allSome_get hσ j]; simp only [hitAt]
    rw [PMF.map_apply]
    rw [tsum_eq_single (s j)]
    · simp
    · intro g hg; simp [hg]
end Merge

/-- A test's two answers have chances that sum to one. -/
theorem true_add_false (q : PMF Bool) : q true + q false = 1 := by
  have := q.tsum_coe; rw [tsum_fintype, Fintype.sum_bool] at this; exact this

theorem toReal_false (q : PMF Bool) : (q false).toReal = 1 - (q true).toReal := by
  have h := true_add_false q
  have ht : q true ≠ ∞ := PMF.apply_ne_top _ _
  have hf : q false ≠ ∞ := PMF.apply_ne_top _ _
  have : (q true).toReal + (q false).toReal = 1 := by rw [← ENNReal.toReal_add ht hf, h]; simp
  linarith

/-- The count for any chances `H` of a hit. A key with min-entropy `κ₀` is hit from a fixed output with chance `2^-κ` at most. -/
theorem count_narrow (S : Merge Γ u) (D : PMF S.View) {Y : Type} (prove : S.View → (Fin u → Option Γ.Sig) → PMF Y)
    {M : ℕ} (hM1 : 1 ≤ M) (hN : ∀ w, Narrow (each u (S.signs w)) (prove w) M)
    (H : Fin u → S.View → Option Γ.Sig → Y → ℝ≥0∞) (hH : ∀ i w o y, H i w o y ≤ 1) (κ₀ κ β ζ : ℝ) (hκ : 0 ≤ κ)
    (hζ0 : 0 < ζ) (hshort : ∀ i, S.short D κ₀ i ≤ β)
    (hfix : ∀ w i y, Spread Γ κ₀ (w.1 i).2 (S.msg i) →
      (ex (S.signs w i) fun o => H i w o y) ≤ ENNReal.ofReal (2 ^ (-κ)))
    (hmiss' : ∀ i, 1 - ζ ≤ (ex D fun w => ex (each u (S.signs w)) fun σ =>
      ex (prove w σ) fun y => H i w (σ i) y).toReal) :
    u * minBits κ β ζ ≤ Real.logb 2 M := by
  set α := min ζ (1 / 2) with hαdef
  have hζ : 0 < α := lt_min hζ0 (by norm_num)
  have hζ2 : α ≤ 1 / 2 := min_le_right _ _
  set good : S.View → Fin u → Prop := fun w i => Spread Γ κ₀ (w.1 i).2 (S.msg i)
  set κv : S.View → Fin u → ℝ := fun w i => if good w i then κ else 0
  have hκv0 : ∀ w i, 0 ≤ κv w i := by intro w i; simp only [κv]; split_ifs <;> linarith
  have hκv : ∀ w i y, (ex (S.signs w i) fun o => H i w o y) ≤ ENNReal.ofReal (2 ^ (-κv w i)) := by
    intro w i y; simp only [κv]; split_ifs with h
    · exact hfix w i y h
    · simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one]; exact ex_le_one _ fun o => hH ..
  have F := fano D S.signs prove hM1 hN H hH κv hκv0 hκv hζ hζ2
  set c0 := Real.log ((1 - α) / α)
  have hc0 : 0 ≤ c0 := Real.log_nonneg (by rw [le_div_iff₀ hζ]; linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : ∀ w i, ENNReal.ofReal (Real.log (2 ^ κv w i * (1 - α) / α)) =
      ENNReal.ofReal c0 + (if good w i then ENNReal.ofReal (κ * Real.log 2) else 0) := by
    intro w i
    have e : Real.log (2 ^ κv w i * (1 - α) / α) = κv w i * Real.log 2 + c0 := by
      rw [mul_div_assoc, Real.log_mul (by positivity) (by have := div_pos (by linarith : (0:ℝ) < 1 - α) hζ; positivity),
        Real.log_rpow two_pos]
    rw [e]; simp only [κv]; split_ifs
    · rw [ENNReal.ofReal_add (by positivity) hc0, add_comm]
    · simp
  -- the hits of each signer
  set Hin : Fin u → S.View → ℝ≥0∞ := fun i w =>
    ex (each u (S.signs w)) fun σ => ex (prove w σ) fun y => H i w (σ i) y
  have hHin1 : ∀ i w, Hin i w ≤ 1 := fun i w => ex_le_one _ fun σ => ex_le_one _ fun y => hH ..
  have hL : ex D (fun w => ex (each u (S.signs w)) fun σ => ex (prove w σ) fun y =>
      ∑ i, ENNReal.ofReal (Real.log (2 ^ κv w i * (1 - α) / α)) * H i w (σ i) y) =
      ∑ i, (ENNReal.ofReal c0 * ex D (Hin i) +
        ENNReal.ofReal (κ * Real.log 2) * ex D (fun w => (if good w i then 1 else 0) * Hin i w)) := by
    simp only [hw, add_mul, ex_add, ex_sum, ex_mul_left, Hin]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← ex_mul_left]; congr 1; funext w; split_ifs <;> simp
  rw [hL] at F
  -- each signer's hits, as reals
  replace hmiss' : ∀ i, 1 - ζ ≤ (ex D (Hin i)).toReal := hmiss'
  have hgood : ∀ i, (ex D (Hin i)).toReal ≤ (ex D (fun w => (if good w i then 1 else 0) * Hin i w)).toReal + β := by
    intro i
    have h1 : ex D (Hin i) ≤ ex D (fun w => (if good w i then 1 else 0) * Hin i w) +
        D.toOuterMeasure {w | ¬ good w i} := by
      rw [toOuterMeasure_eq_ex, ← ex_add]
      refine ex_mono _ fun w => ?_
      by_cases h : good w i
      · simp [h]
      · simp only [h, if_false, zero_mul, zero_add]
        rw [Set.indicator_of_mem (show w ∈ {w | ¬ good w i} from h)]; exact hHin1 i w
    have hA : ex D (fun w => (if good w i then 1 else 0) * Hin i w) ≠ ∞ :=
      ex_ne_top D ENNReal.one_ne_top fun w => by split_ifs <;> simp [hHin1 i w]
    have hB : D.toOuterMeasure {w | ¬ good w i} ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [toOuterMeasure_eq_ex]; exact ex_le_one _ fun w => Set.indicator_le_self' (fun _ _ => zero_le_one) w)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hB⟩) h1
    rw [ENNReal.toReal_add hA hB] at h2
    have h3 := hshort i; simp only [Merge.short] at h3
    linarith
  -- to reals
  have hfin : ∀ i, ex D (Hin i) ≠ ∞ := fun i => ex_ne_top D ENNReal.one_ne_top (hHin1 i)
  have hfin' : ∀ i, ex D (fun w => (if good w i then 1 else 0) * Hin i w) ≠ ∞ := fun i =>
    ex_ne_top D ENNReal.one_ne_top fun w => by split_ifs <;> simp [hHin1 i w]
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hRHS : 0 ≤ Real.log M - u * Real.log α := by
    have := Real.log_nonneg hM; have := Real.log_neg hζ (by linarith)
    nlinarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have hκl : 0 ≤ κ * Real.log 2 := mul_nonneg hκ hl2.le
  have F' := ENNReal.toReal_mono ENNReal.ofReal_ne_top F
  rw [ENNReal.toReal_ofReal hRHS, ENNReal.toReal_sum fun i _ => ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin' i)⟩] at F'
  simp only [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin' _)), ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0,
    ENNReal.toReal_ofReal hκl] at F'
  have hsum : (u : ℝ) * (c0 * (1 - ζ) + κ * Real.log 2 * (1 - ζ - β)) ≤
      ∑ i, (c0 * (ex D (Hin i)).toReal +
        κ * Real.log 2 * (ex D (fun w => (if good w i then 1 else 0) * Hin i w)).toReal) := by
    have hc : (u : ℝ) * (c0 * (1 - ζ) + κ * Real.log 2 * (1 - ζ - β)) =
        ∑ _i : Fin u, (c0 * (1 - ζ) + κ * Real.log 2 * (1 - ζ - β)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun i _ => ?_
    have a1 := hmiss' i; have a2 := hgood i
    have : 1 - ζ - β ≤ (ex D (fun w => (if good w i then 1 else 0) * Hin i w)).toReal := by linarith
    gcongr
  have hbin : c0 * (1 - ζ) + Real.log α = -Real.binEntropy α := by
    rcases le_total ζ (1 / 2) with h | h
    · have e : α = ζ := min_eq_left h
      simp only [c0, Real.binEntropy, Real.log_inv]
      rw [Real.log_div (by linarith) hζ.ne', ← e]; ring
    · have e : α = 1 / 2 := min_eq_right h
      have e0 : c0 = 0 := by simp only [c0, e]; norm_num
      simp only [e0, e, Real.binEntropy, Real.log_inv]; norm_num; ring
  simp only [minBits, Real.logb]
  rw [le_div_iff₀ hl2]
  have : (u : ℝ) * ((1 - ζ - β) * κ - Real.binEntropy α / Real.log 2) * Real.log 2 =
      u * (c0 * (1 - ζ) + κ * Real.log 2 * (1 - ζ - β)) + u * Real.log α := by
    field_simp; linear_combination (-(u : ℝ)) * hbin
  rw [this]; linarith

/-- The same for the inner prover of the merge. -/
theorem count_hits (S : Merge Γ u) [Fintype S.Y] [Nonempty S.Y] (D : PMF S.View)
    (H : Fin u → S.View → Option Γ.Sig → S.Y → ℝ≥0∞) (hH : ∀ i w o y, H i w o y ≤ 1) (κ₀ κ β ζ : ℝ) (hκ : 0 ≤ κ)
    (hζ0 : 0 < ζ) (hshort : ∀ i, S.short D κ₀ i ≤ β)
    (hfix : ∀ w i y, Spread Γ κ₀ (w.1 i).2 (S.msg i) →
      (ex (S.signs w i) fun o => H i w o y) ≤ ENNReal.ofReal (2 ^ (-κ)))
    (hmiss' : ∀ i, 1 - ζ ≤ (ex D fun w => ex (each u (S.signs w)) fun σ =>
      ex (S.proveAll w σ) fun y => H i w (σ i) y).toReal) :
    u * minBits κ β ζ ≤ Real.logb 2 (Fintype.card S.Y) :=
  count_narrow S D S.proveAll Fintype.card_pos (fun _ => narrow_card _ _) H hH κ₀ κ β ζ hκ hζ0 hshort hfix hmiss'

/-- **Counting** (`CountClaim`). -/
theorem count_claim : CountClaim (Γ := Γ) (u := u) := by
  intro S _ _ D dec κ β ζ hκ hζ hshort hmiss
  refine count_hits S D (fun i w => hitAt (dec i w)) (fun _ _ _ _ => hitAt_le_one ..) κ κ β ζ hκ hζ hshort
    (fun w i y h => ex_hitAt _ _ _ h) fun i => ?_
  have h1 : (D.bind (S.missTest i (dec i))) false ≤ ex D fun w => ex (each u (S.signs w)) fun σ =>
      ex (S.proveAll w σ) fun y => hitAt (dec i w) (σ i) y := ex_mono D fun w => S.right_le_hits i (dec i) w
  have h2 := toReal_false (D.bind (S.missTest i (dec i)))
  have h3 := ENNReal.toReal_mono (ex_ne_top D ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ =>
    hitAt_le_one ..) h1
  have h4 := hmiss i; simp only [Merge.miss] at h4
  linarith

end LowerBounds.Trapdoor
