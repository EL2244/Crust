import LowerBounds.Reject.Proof.Free
import LowerBounds.Reject.Proof.Box
/-! # A bound for one party in statistical distance

At a response `z`, the key parts that give `z` a chance of at most `g z` have mass `π`. A simulation `G` cannot lie far
above `M g z` without erring on them, and the mean of `F u z` cannot lie far above `G z`. -/
noncomputable section
namespace LowerBounds.Reject
open Classical Common Function Finset
open scoped ENNReal

variable {U R Z : Type}

/-- The cost of one simulation `G`. -/
def l1Cost (κ : PMF U) (F : U → Z → ℝ≥0∞) (G : Z → ℝ≥0∞) : ℝ≥0∞ :=
  mean κ fun u => ∑' z, ((F u z - G z) + (G z - F u z))

theorem mix_sub {O : Type} (w : PMF O) (a b : O → ℝ≥0∞) :
    ∑' o, w o * a o - ∑' o, w o * b o ≤ ∑' o, w o * (a o - b o) := by
  rw [tsub_le_iff_right, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun o => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left le_tsub_add zero_le

theorem l1Cost_mix {O : Type} (κ : PMF U) (w : PMF O) (F : O → U → Z → ℝ≥0∞) (G : O → Z → ℝ≥0∞) :
    l1Cost κ (fun u z => ∑' o, w o * F o u z) (fun z => ∑' o, w o * G o z) ≤ ∑' o, w o * l1Cost κ (F o) (G o) := by
  unfold l1Cost mean
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm (f := fun o u => ∑' z, w o * (κ u * ((F o u z - G o z) + (G o z - F o u z))))]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun z => ?_
  simp only [mul_left_comm (w _), ENNReal.tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  simp only [mul_add, ENNReal.tsum_add]
  exact add_le_add (mix_sub w _ _) (mix_sub w _ _)

theorem l1Error_mix {O : Type} (κ : PMF U) (w : PMF O) (F : O → U → Z → ℝ≥0∞) :
    l1Error κ (fun u z => ∑' o, w o * F o u z) ≤ ∑' o, w o * l1Error κ (F o) := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have pick : ∀ o, ∃ G, l1Cost κ (F o) G ≤ l1Error κ (F o) + δ := by
    intro o
    by_cases ht : l1Error κ (F o) = ⊤
    · exact ⟨0, by simp [ht]⟩
    · have : (⨅ G, l1Cost κ (F o) G) < l1Error κ (F o) + δ :=
        ENNReal.lt_add_right ht (by exact_mod_cast hδ.ne')
      obtain ⟨G, hG⟩ := iInf_lt_iff.1 this
      exact ⟨G, hG.le⟩
  choose G hG using pick
  calc _ ≤ l1Cost κ (fun u z => ∑' o, w o * F o u z) (fun z => ∑' o, w o * G o z) := iInf_le _ _
    _ ≤ ∑' o, w o * l1Cost κ (F o) (G o) := l1Cost_mix κ w F G
    _ ≤ ∑' o, w o * (l1Error κ (F o) + δ) :=
        ENNReal.tsum_le_tsum fun o => mul_le_mul_of_nonneg_left (hG o) zero_le
    _ = _ := by simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem mean_state (A : Party U R Z) (ψ : U × R → ℝ≥0∞) :
    mean A.state ψ = ∑' z, mean A.key fun u => A.shown ψ u z := by
  unfold mean
  simp only [← Party.key_cut, ← Party.tsum_cut, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun z u => ∑' y, A.key u * (A.cut u z y * ψ y))]
  refine tsum_congr fun u => ?_
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun z => tsum_congr fun y => by ring

theorem shown_le_mul (A : Party U R Z) (ψ : U × R → ℝ≥0∞) (M : ℝ≥0∞) (h : ∀ x ∈ A.state.support, ψ x ≤ M)
    (u : U) (hu : u ∈ A.key.support) (z : Z) : A.shown ψ u z ≤ M * A.shown 1 u z := by
  unfold Party.shown
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  split_ifs
  · by_cases h0 : A.nonce u r = 0
    · simp [h0]
    · have : (u, r) ∈ A.state.support := by
        rw [PMF.mem_support_iff, Party.state_apply]; exact mul_ne_zero hu h0
      rw [Pi.one_apply, mul_one, mul_comm M]
      exact mul_le_mul_of_nonneg_left (h _ this) zero_le
  · simp

theorem mean_add (p : PMF U) (f g : U → ℝ≥0∞) : mean p (fun u => f u + g u) = mean p f + mean p g := by
  simp only [mean, mul_add, ENNReal.tsum_add]

theorem oneParty_quantile (A : Party U R Z) (E : ErrorMeasure U Z) (hE : E.err = l1Error A.key) (g : Z → ℝ≥0∞)
    (π : ℝ≥0∞) (hπ : π ≠ 0) (hq : ∀ z, π ≤ mean A.key fun u => if A.shown 1 u z ≤ g z then 1 else 0) :
    OneParty A E (∑' z, g z) (1 + π⁻¹) := by
  intro ψ M hM
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · rw [mean_state]; simp
  have hπ1 : π ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((hq z₀).trans (mean_le_one _ fun u => by split_ifs <;> simp))
  have hlam : 1 + π⁻¹ ≠ ⊤ := by simp [hπ]
  rw [hE, l1Error, ENNReal.mul_iInf_of_ne (by simp) hlam, ENNReal.add_iInf]
  refine le_iInf fun G => ?_
  set F := A.shown ψ
  let e : Z → ℝ≥0∞ := fun z => mean A.key fun u => (F u z - G z) + (G z - F u z)
  have hG : ∀ z, G z ≤ g z * M + π⁻¹ * e z := by
    intro z
    have h1 : π * (G z - g z * M) ≤ e z := by
      calc π * (G z - g z * M) ≤ (mean A.key fun u => if A.shown 1 u z ≤ g z then 1 else 0) * (G z - g z * M) :=
            mul_le_mul_of_nonneg_right (hq z) zero_le
        _ = mean A.key fun u => (if A.shown 1 u z ≤ g z then 1 else 0) * (G z - g z * M) := by
            simp only [mean, ← ENNReal.tsum_mul_right, mul_assoc]
        _ ≤ e z := mean_mono _ fun u hu => by
            split_ifs with h
            · rw [one_mul]
              refine le_add_left (tsub_le_tsub_left ?_ _)
              rw [mul_comm]
              exact (shown_le_mul A ψ M hM u hu z).trans (mul_le_mul_of_nonneg_left h zero_le)
            · simp
    have h2 : G z - g z * M ≤ π⁻¹ * e z := by
      calc G z - g z * M = π⁻¹ * (π * (G z - g z * M)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hπ hπ1, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 zero_le
    rwa [tsub_le_iff_left] at h2
  have hF : ∀ z, (mean A.key fun u => F u z) ≤ g z * M + (1 + π⁻¹) * e z := by
    intro z
    calc _ ≤ mean A.key fun u => G z + ((F u z - G z) + (G z - F u z)) :=
          mean_mono _ fun u _ => by rw [← add_assoc]; exact le_add_right le_add_tsub
      _ = G z + e z := by rw [mean_add, mean_const]
      _ ≤ g z * M + π⁻¹ * e z + e z := add_le_add_left (hG z) _
      _ = _ := by ring
  rw [mean_state]
  refine (ENNReal.tsum_le_tsum hF).trans (le_of_eq ?_)
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  congr 2
  simp only [e, mean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

theorem quantile_holds : Quantile := fun _ _ _ A =>
  ⟨⟨l1Error A.key, fun _ w F => l1Error_mix A.key w F⟩, rfl, fun g π hπ hq => oneParty_quantile A _ rfl g π hπ hq⟩

theorem boxQuantile_holds : BoxQuantile := by
  intro c κ a b π E hE hπ ha hb hq
  let g : Vec 5 ℤ → ℝ≥0∞ := fun z => (((2 * a : ℕ) : ℝ≥0∞) ^ (5 * 256))⁻¹ *
    ∏ i, (if -(a : ℤ) + 1 + b ≤ z i ∧ z i ≤ a - b then (1 : ℝ≥0∞) else 0)
  have hsum : ∑' z, g z = (((a - b : ℕ) : ℝ≥0∞) / a) ^ 1280 := by
    simp only [g]
    rw [ENNReal.tsum_mul_left, tsum_pi_prod (fun _ t => if -(a : ℤ) + 1 + b ≤ t ∧ t ≤ a - b then (1 : ℝ≥0∞) else 0)]
    simp_rw [tsum_interval]
    rw [prod_const, card_univ, Fintype.card_fin]
    have hn : ((a : ℤ) - b + 1 - (-(a : ℤ) + 1 + b)).toNat = 2 * (a - b) := by omega
    have h3 : ∀ (n : ℕ) (N M : ℝ≥0∞), (M ^ n)⁻¹ * N ^ n = (N / M) ^ n := by
      intro n N M; rw [div_eq_mul_inv, mul_pow, ENNReal.inv_pow, mul_comm]
    rw [hn, h3, show (1280 : ℕ) = 5 * 256 by norm_num]
    refine congrArg (fun t : ℝ≥0∞ => t ^ (5 * 256)) ?_
    rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  rw [← hsum]
  refine oneParty_quantile (boxParty c κ a) E hE g π hπ fun z => ?_
  have hw : 2 * a - 1 + 1 = 2 * a := by omega
  by_cases hin : ∀ i, -(a : ℤ) + 1 + b ≤ z i ∧ z i ≤ a - b
  · refine (hq 0).1.trans (mean_mono _ fun s _ => ?_)
    have h1 : (boxParty c κ a).shown 1 s z ≤ g z := by
      have hg : g z = (((2 * a : ℕ) : ℝ≥0∞) ^ (5 * 256))⁻¹ := by
        simp only [g]; rw [prod_eq_one fun i _ => if_pos (hin i), mul_one]
      rw [hg, box_shown, boxInt_apply, hw]
      split_ifs
      · exact le_rfl
      · exact zero_le
    rw [if_pos h1]; split_ifs <;> simp
  · obtain ⟨i, hi⟩ := not_forall.1 hin
    have hz : ∀ s, ¬ (-(a : ℤ) + 1 ≤ (z - scale c s) i ∧ (z - scale c s) i ≤ -(a : ℤ) + 1 + ((2 * a - 1 : ℕ) : ℤ)) →
        (boxParty c κ a).shown 1 s z ≤ g z := by
      intro s hs
      rw [box_shown, boxInt_apply, if_neg fun h => hs (h i)]
      exact zero_le
    by_cases hlo : -(a : ℤ) + 1 + b ≤ z i
    · refine (hq i).2.trans (mean_mono _ fun s _ => ?_)
      by_cases h : scale c s i ≤ -(b : ℤ)
      · rw [if_pos h, if_pos (hz s (by simp only [Pi.sub_apply]; omega))]
      · rw [if_neg h]; exact zero_le
    · refine (hq i).1.trans (mean_mono _ fun s _ => ?_)
      by_cases h : (b : ℤ) ≤ scale c s i
      · rw [if_pos h, if_pos (hz s (by simp only [Pi.sub_apply]; omega))]
      · rw [if_neg h]; exact zero_le

end LowerBounds.Reject
