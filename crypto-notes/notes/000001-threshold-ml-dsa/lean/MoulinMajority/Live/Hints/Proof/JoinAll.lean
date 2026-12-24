import MoulinMajority.Live.Hints.Proof.JoinOne
import MoulinMajority.Live.Hints.Fails
/-! # The mean over challenges, and the share of matrices and keys -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof MoulinMajority.Correct Classical Shared.Games Real
open Moulin.Live (Chal49)
open scoped ENNReal

theorem low_part_le (t : Vec 6 Fq) (i) : |Correct.low t i| ≤ 4096 := by
  simp only [Correct.low_form, modpm]
  rw [abs_le]; split_ifs <;> omega
theorem share_le : share ≤ 1 := mean_ind_le_one ..

theorem succeeds_of (cnt : Counting) (pl : PlacesEq) (spr : Spread) (pr : Products) (sm : Smooth) {a b : List ℕ} (cr : Crossing a b)
    (fm : FilteredMean) (cp : Capped) {σ : ℝ} (sh : .ofReal σ ≤ share)
    {m lo hi η V M₀ M₁ z G} (fig : Figures (fun r => a.getD (cls r) 0 / 2 ^ 40) (fun r => b.getD (cls r) 0 / 2 ^ 72) m lo hi η V M₀ M₁ z G)
    {γ : ℝ} (hV : 332800000 ≤ V) (hγ : γ + G * 0.000072 ≤ G * (σ * (1 - 332800000 / V))) (γ0 : 0 ≤ γ)
    {A : Mat} (ev : Smoothing.Even (1 / 2 ^ 40) 69000 165 A) (ap : Apart (16 * m) z A) {k} (light : Light A k) : Succeeds γ A k := by
  intro rho κ small
  obtain ⟨-, -, -, V0, -, -, -, -, G0⟩ := fig.signs
  obtain ⟨s, hs⟩ : ∃ s : ℝ, share.toReal = s := ⟨_, rfl⟩
  have fin : share ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top share_le
  have es : share = .ofReal s := by rw [← hs, ENNReal.ofReal_toReal fin]
  have s0 : 0 ≤ s := hs ▸ ENNReal.toReal_nonneg
  have σs : σ ≤ s := by rwa [es, ENNReal.ofReal_le_ofReal_iff s0] at sh
  obtain ⟨t, ht⟩ : ∃ t, Correct.low (Common.image A k) = t := ⟨_, rfl⟩
  have GV : 0 ≤ G / V := div_nonneg G0 V0.le
  have sq (c : Fin 256 → ℤ) : 0 ≤ ∑ i, (((scale c t i : ℤ) : ℝ) + -κ.2 i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have point (c : Chal49) : .ofReal G * ind (Filter c.1) ≤ ind (Filter c.1) * (ideal κ fun z => ind (Good rho A k c.1 z)) +
      (.ofReal (G / V * (35 / 34 / 1536)) * (ind (Filter c.1) * .ofReal (∑ i, (((scale c.1 t i : ℤ) : ℝ) + -κ.2 i) ^ 2)) +
        .ofReal (G / V * (35 * 512 ^ 2)) * ind (Filter c.1) + .ofReal G * ind (∃ i, 170000 < |scale c.1 t i|)) := by
    by_cases f : Filter c.1
    swap; · rw [ind_neg f, mul_zero]; exact zero_le
    simp only [ind_pos f, mul_one, one_mul]
    by_cases cap : ∃ i, 170000 < |scale c.1 t i|
    · rw [ind_pos cap, mul_one]; exact le_add_left le_add_self
    refine (one_challenge cnt pl spr pr sm cr fig ev ap rho k c.1 small fun i => ?_).trans (add_le_add le_rfl (le_add_right (le_of_eq ?_)))
    · rw [tilt, ht]; exact not_lt.1 fun h => cap ⟨i, h⟩
    · rw [← ENNReal.ofReal_mul (mul_nonneg GV (by norm_num)), ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg GV (by norm_num)) (sq _))
        (mul_nonneg GV (by norm_num)), tilt, ht, reach]
      exact congrArg _ (by ring)
  have all := mean_mono (unif Chal49) fun c _ => point c
  simp only [mean_add, mean_mul] at all
  rw [fm t fun i => -κ.2 i, show mean (unif Chal49) (fun c => ind (Filter c.1)) = .ofReal s from es, es] at all
  have len : 49 * ∑ i, (t i : ℝ) ^ 2 + ∑ i, (-κ.2 i) ^ 2 ≤ 49 * 9671000000 + 1536 * 2420 ^ 2 := by
    have := small.2.2
    rw [Light, ht] at light
    simp only [neg_sq]; linarith
  have rest : ENNReal.ofReal (G / V * (35 / 34 / 1536)) * (.ofReal s * .ofReal (49 * ∑ i, (t i : ℝ) ^ 2 + ∑ i, (-κ.2 i) ^ 2)) +
      .ofReal (G / V * (35 * 512 ^ 2)) * .ofReal s + .ofReal G * mean (unif Chal49) (fun c => ind (∃ i, 170000 < |scale c.1 t i|)) ≤
      .ofReal (G / V * s * 332800000 + G * 0.000072) := by
    have Gs := mul_nonneg GV s0
    rw [ENNReal.ofReal_add (mul_nonneg Gs (by norm_num)) (mul_nonneg G0 (by norm_num)), ENNReal.ofReal_mul G0]
    refine add_le_add ((add_le_add (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal len) _) _) le_rfl).trans ?_)
      (mul_le_mul_right (cp t fun i => ht ▸ low_part_le _ i) _)
    rw [← ENNReal.ofReal_mul s0, ← ENNReal.ofReal_mul (mul_nonneg GV (by norm_num)), ← ENNReal.ofReal_mul (mul_nonneg GV (by norm_num)),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg GV (by norm_num)) (mul_nonneg s0 (by norm_num))) (mul_nonneg (mul_nonneg GV (by norm_num)) s0)]
    exact ENNReal.ofReal_le_ofReal (by clear * - Gs; nlinarith)
  have := cancel (c := 0) (mul_nonneg G0 s0) (add_nonneg (mul_nonneg (mul_nonneg GV s0) (by norm_num)) (mul_nonneg G0 (by norm_num))) le_rfl γ0
    ((ENNReal.ofReal_mul G0).trans_le (all.trans (add_le_add le_rfl rest))) (by
      have p : 0 ≤ 1 - 332800000 / V := sub_nonneg.2 ((div_le_one V0).2 hV)
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right σs p) G0
      have e : G / V * s * 332800000 = G * (s * (332800000 / V)) := by ring
      rw [e]; clear * - this hγ; nlinarith)
  rwa [ENNReal.ofReal_zero, add_zero] at this

theorem failsFit_of (tr : Transfer) (sm : Smooth) (ks : Keys) {s₀ z} (ps : Pairs s₀ z) {γ : ℝ} (γ0 : 0 ≤ γ)
    (h : ∀ A k, Smoothing.Even (1 / 2 ^ 40) 69000 165 A → Apart s₀ z A → Light A k → Succeeds γ A k) :
    FailsFit (.ofReal (1 - 0.58 * γ + 1 / 2 ^ 54)) (1 / 2 ^ 40 + 1 / 2 ^ 21 + 1 / 2 ^ 21) := by
  refine le_trans (mean_mono _ fun A _ => ?_) ((mean_add ..).trans_le (add_le_add ((mean_add ..).trans_le (add_le_add sm.1 ps)) ks))
  refine le_trans (mean_mono _ fun k _ => ?_) ((mean_add _ (fun _ => ind (¬ Smoothing.Even (1 / 2 ^ 40) 69000 165 A) + ind ¬ Apart s₀ z A)
    fun k => ind ¬ Light A k).trans_le (add_le_add (mean_le _ fun _ _ => le_rfl) le_rfl))
  refine (ind_mono fun ⟨_, n⟩ => ?_).trans ((ind_or_le ..).trans (add_le_add (ind_or_le ..) le_rfl))
  by_contra c
  simp only [not_or, not_not] at c
  exact n fun G past rho i ok range pass => tr G past rho A k i γ ok range pass γ0 (h A k c.1.1 c.1.2 c.2)
end MoulinMajority.Live.Hints
