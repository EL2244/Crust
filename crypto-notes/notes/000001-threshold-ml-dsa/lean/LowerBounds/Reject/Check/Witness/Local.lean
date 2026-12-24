import LowerBounds.Reject.Check.Main
/-! # Local tests meet the premise at their own error

If each party tests its own state and errs by `ε` for each response that it accepts, the product of the tests is
key-free within `ε` under free inputs. For boxes, let each party keep the responses that lie `b` inside its box. This
cut errs only for key parts whose shift passes `b`. -/
noncomputable section
namespace LowerBounds.Reject.Check
open Classical Common Function Finset
open scoped ENNReal

variable {U R Z D : Type} {T : ℕ}

/-- The `L¹` distance as an error measure. -/
def l1Measure (κ : PMF U) : ErrorMeasure U Z := ⟨l1Error κ, fun _ w F => l1Error_mix κ w F⟩

theorem l1Error_smul (κ : PMF U) (F : U → Z → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    l1Error κ (fun u z => C * F u z) ≤ C * l1Error κ F := by
  by_cases h0 : C = 0
  · subst h0
    refine (iInf_le _ (fun _ => 0)).trans ?_
    simp [mean]
  rw [l1Error, l1Error, ENNReal.mul_iInf_of_ne h0 hC]
  refine le_iInf fun G => (iInf_le _ (fun z => C * G z)).trans (le_of_eq ?_)
  rw [← mean_mul_left]
  congr 1; funext u
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [mul_add, ENNReal.mul_sub (fun _ _ => hC), ENNReal.mul_sub (fun _ _ => hC)]

theorem shown_smul (A : Party U R Z) (C : ℝ≥0∞) (f : U × R → ℝ≥0∞) :
    A.shown (fun y => C * f y) = fun u z => C * A.shown f u z := by
  funext u z
  unfold Party.shown
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun r => ?_
  split_ifs
  · ring
  · simp

/-- **A product of local tests is key-free within the error of its factors**, under free inputs. -/
theorem local_meets (g : Game D U R Z T) (keep : D → Fin T → U × R → ℝ≥0∞) (hk : ∀ d j y, keep d j y ≤ 1)
    (hacc : ∀ d x, g.acc d x = ∏ j, keep d j (x j)) (ε : ℝ≥0∞)
    (herr : ∀ d j, l1Error (g.party d j).key ((g.party d j).shown (keep d j)) ≤
      ε * mean (g.party d j).state (keep d j)) :
    g.KeyFreeWithin (fun d j => l1Measure (g.party d j).key) ε := by
  intro j σ _ hj
  let C : D → (Fin T → U × R) → ℝ≥0∞ := fun d x => ∏ i ∈ univ.erase j, keep d i (x i)
  have hC : ∀ d x, C d x ≠ ⊤ := fun d x =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (prod_le_one' fun i _ => hk d i _)
  have hup : ∀ d x y, g.acc d (update x j y) = C d x * keep d j y := by
    intro d x y
    rw [hacc, ← mul_prod_erase univ _ (mem_univ j), update_self, mul_comm]
    congr 1
    exact prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)
  unfold Game.passWith
  rw [← mean_mul_left]
  refine mean_mono _ fun d _ => ?_
  have hp : passUnder (σ d) (g.acc d) = mean (g.party d j).state (keep d j) * mean (each T (σ d)) (C d) := by
    unfold passUnder
    rw [mean_slice _ j, hj d, mul_comm, ← mean_mul_left]
    congr 1; funext y
    simp only [slice, hup, mul_comm (C d _), mean_mul_left]
    rw [mul_comm]
  rw [hp, ← mul_assoc, ← mean_mul_left]
  refine mean_mono _ fun x _ => ?_
  simp only [hup, shown_smul]
  rw [mul_comm]
  exact (l1Error_smul _ _ _ (hC d x)).trans (mul_le_mul_of_nonneg_left (herr d j) zero_le)

/-- Keep a state if its response lies `b` inside the box of half-width `a`. -/
def boxCut (c : Fin 256 → ℤ) (a b : ℕ) (y : Vec 5 ℤ × Vec 5 ℤ) : ℝ≥0∞ :=
  if ∀ i, -(a : ℤ) + 1 + b ≤ (y.2 + scale c y.1) i ∧ (y.2 + scale c y.1) i ≤ a - b then 1 else 0

theorem shown_boxCut (c : Fin 256 → ℤ) (κ : PMF (Vec 5 ℤ)) (a b : ℕ) (u z : Vec 5 ℤ) :
    (boxParty c κ a).shown (boxCut c a b) u z = if ∀ i, -(a : ℤ) + 1 + b ≤ z i ∧ z i ≤ a - b then
      boxInt 5 (-(a : ℤ) + 1) (2 * a - 1) (z - scale c u) else 0 := by
  unfold Party.shown
  rw [tsum_eq_single (z - scale c u)]
  · have e : z - scale c u + scale c u = z := sub_add_cancel _ _
    rw [if_pos (show (boxParty c κ a).resp u (z - scale c u) = z from e)]
    show boxInt 5 (-(a : ℤ) + 1) (2 * a - 1) (z - scale c u) * boxCut c a b (u, z - scale c u) = _
    by_cases h : ∀ i, -(a : ℤ) + 1 + b ≤ z i ∧ z i ≤ a - b
    · rw [if_pos h, boxCut, if_pos (by dsimp only; rw [e]; exact h), mul_one]
    · rw [if_neg h, boxCut, if_neg (by dsimp only; rw [e]; exact h), mul_zero]
  · intro r hr
    exact if_neg fun h => hr (eq_sub_of_add_eq h)

/-- **The error of the cut.** If the shift passes `b` for key parts of mass `q ≤ 1/2` at most, the cut errs by at most
`2 q` for each accepted response. -/
theorem boxCut_err (c : Fin 256 → ℤ) (κ : PMF (Vec 5 ℤ)) (a b : ℕ) (ha : 1 ≤ a) (q : ℝ≥0∞) (hq : q ≤ 2⁻¹)
    (hbad : mean κ (fun s => if ∀ i, |scale c s i| ≤ b then 0 else 1) ≤ q) :
    l1Error κ ((boxParty c κ a).shown (boxCut c a b)) ≤ 2 * q * mean (boxParty c κ a).state (boxCut c a b) := by
  have hw : 2 * a - 1 + 1 = 2 * a := by omega
  set F := (boxParty c κ a).shown (boxCut c a b) with hF
  set W := ∑' z, wBox a b z
  have hle : ∀ u z, F u z ≤ wBox a b z := by
    intro u z
    rw [hF, shown_boxCut, wBox_eq, boxInt_apply, hw]
    split_ifs <;> simp
  have hgood : ∀ u : Vec 5 ℤ, (∀ i, |scale c u i| ≤ b) → ∀ z, F u z = wBox a b z := by
    intro u hu z
    rw [hF, shown_boxCut, wBox_eq, boxInt_apply, hw]
    by_cases h : ∀ i, -(a : ℤ) + 1 + b ≤ z i ∧ z i ≤ a - b
    · rw [if_pos h, if_pos h, if_pos fun i => ?_]
      have h1 := h i
      have h2 := abs_le.1 (hu i)
      simp only [Pi.sub_apply]
      omega
    · rw [if_neg h, if_neg h]
  set bad := mean κ fun s => if ∀ i, |scale c s i| ≤ b then (0 : ℝ≥0∞) else 1 with hb
  set good := mean κ fun s => if ∀ i, |scale c s i| ≤ b then (1 : ℝ≥0∞) else 0 with hg
  have hsum : good + bad = 1 := by
    rw [hg, hb, ← mean_add]
    refine Eq.trans (congrArg _ (funext fun s => ?_)) (mean_const κ 1)
    by_cases h : ∀ i, |scale c s i| ≤ b
    · rw [if_pos h, if_pos h, add_zero]
    · rw [if_neg h, if_neg h, zero_add]
  have h2 : 1 ≤ 2 * good := by
    have h3 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ ≤ good + 2⁻¹ := by
      rw [ENNReal.inv_two_add_inv_two, ← hsum]; exact add_le_add le_rfl (hbad.trans hq)
    have h4 := (ENNReal.add_le_add_iff_right (by simp)).1 h3
    calc (1 : ℝ≥0∞) = 2 * 2⁻¹ := (ENNReal.mul_inv_cancel (by simp) (by simp)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 zero_le
  have herr : l1Error κ F ≤ W * bad := by
    refine (iInf_le _ (wBox a b)).trans ?_
    rw [hb, ← mean_mul_left]
    refine mean_mono _ fun u _ => ?_
    split_ifs with hu
    · simp [hgood u hu]
    · rw [mul_one]
      refine ENNReal.tsum_le_tsum fun z => ?_
      rw [tsub_eq_zero_of_le (hle u z), zero_add]
      exact tsub_le_self
  have hm : W * good ≤ mean (boxParty c κ a).state (boxCut c a b) := by
    rw [mean_state, mul_comm, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [mul_comm, hg, ← mean_mul_left]
    refine mean_mono _ fun u _ => ?_
    split_ifs with hu
    · rw [mul_one]; exact (hgood u hu z).ge
    · simp
  calc l1Error κ F ≤ W * q * 1 := by rw [mul_one]; exact herr.trans (mul_le_mul_of_nonneg_left hbad zero_le)
    _ ≤ W * q * (2 * good) := mul_le_mul_of_nonneg_left h2 zero_le
    _ = 2 * q * (W * good) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm zero_le

end LowerBounds.Reject.Check
