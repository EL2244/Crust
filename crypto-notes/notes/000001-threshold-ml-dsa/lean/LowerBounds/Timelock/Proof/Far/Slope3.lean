import LowerBounds.Timelock.Proof.Far.Slope2
import LowerBounds.Timelock.Proof.Far.Binary
/-! The sharper slope for averages over time. -/
namespace LowerBounds.Timelock.Far
open Real Finset Filter
open scoped Classical ENNReal Topology

variable {K : Type*} (S : Sched K)

theorem transfer {ε : ℝ} {T H r E : ℕ} (hE : 1 ≤ E) {ρ c : ℝ}
    (h : ∀ (G : ℕ) (a b : ℤ), (cap ε T : ℤ) ≤ a → b - a = G → 1 ≤ G →
      ρ * G - c ≤ ∑ v ∈ Ioo a b, ((S.ld (cap ε T) v - (H + E - 1) : ℕ) : ℝ)) :
    ENNReal.ofReal ρ ≤ liminf (S.avgAt H r E) atTop := by
  set C := cap ε T
  have E0 : (0 : ℝ) < E := by exact_mod_cast hE
  have lim : Tendsto (fun J : ℕ => ENNReal.ofReal (ρ + (ρ * ((H + 1 : ℝ) - C) - c) / E / J)) atTop
      (𝓝 (ENNReal.ofReal ρ)) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_const_nhds (x := ρ)).add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [← lim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop (C + 1)] with J hJ
  have J0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJE : C + 1 ≤ J * E := by nlinarith
  set X := Ioo ((r : ℤ) + C) (r + J * E + H + 1)
  have hb := h (J * E + H + 1 - C) ((r : ℤ) + C) (r + J * E + H + 1) (by omega)
    (by rw [Nat.cast_sub (by omega)]; push_cast; ring) (by omega)
  rw [Nat.cast_sub (by omega)] at hb
  let P : ℕ → ℤ → Prop := fun j v => v - S.ld C v ≤ r + j * E ∧ (r : ℤ) + j * E + H < v
  set n := ∑ j ∈ range J, (X.filter (P j)).card with hn
  have dc : ∑ v ∈ X, (S.ld C v - (H + E - 1)) ≤ E * n := by
    have : n = ∑ v ∈ X, ((range J).filter fun j => P j v).card := by simp only [hn, card_filter]; exact sum_comm
    rw [this, mul_sum]
    refine sum_le_sum fun v hv => ?_
    have hv := mem_Ioo.1 hv
    have hM : S.ld C v ≤ C := Nat.findGreatest_le _
    by_cases hm : S.ld C v ≤ H
    · omega
    obtain ⟨lo, hlo⟩ : ∃ lo : ℕ, (lo : ℤ) = v - S.ld C v - r := ⟨(v - S.ld C v - r).toNat, by omega⟩
    obtain ⟨hi, hhi⟩ : ∃ hi : ℕ, (hi : ℤ) = v - H - r := ⟨(v - H - r).toNat, by omega⟩
    have k := count_mul (lo := lo) (hi := hi) (J := J) hE (by
      have : (hi : ℤ) ≤ (J * E : ℕ) := by push_cast; omega
      exact_mod_cast this)
    have e : ((range J).filter fun j => lo ≤ j * E ∧ j * E < hi) = (range J).filter fun j => P j v := by
      refine filter_congr fun j _ => ?_
      have : ((j * E : ℕ) : ℤ) = j * E := by push_cast; ring
      simp only [P]; omega
    rw [e] at k; omega
  have dr : ∑ v ∈ X, ((S.ld C v - (H + E - 1) : ℕ) : ℝ) ≤ E * n := by exact_mod_cast dc
  have far : ∀ j, ((X.filter (P j)).card : ℝ≥0∞) ≤ S.far H (r + j * E) := fun j => by
    have sub : ((X.filter (P j) : Finset ℤ) : Set ℤ) ⊆ S.view '' {k | (r : ℤ) + j * E + H < S.view k ∧ S.made k ≤ r + j * E} := by
      intro v hv
      obtain ⟨h1, h2⟩ := (mem_filter.1 (mem_coe.1 hv)).2
      obtain ⟨k, hx, hc⟩ := S.ld_ex (M := C) (v := v) (by omega)
      exact ⟨k, ⟨by omega, by omega⟩, hx⟩
    have h := (Set.encard_le_encard sub).trans (Set.encard_image_le _ _)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    simpa [Sched.far] using ENat.toENNReal_le.2 h
  have e : ρ + (ρ * ((H + 1 : ℝ) - C) - c) / E / J = (ρ * ((J * E + H + 1 : ℝ) - C) - c) / E / J := by
    field_simp; ring
  rw [e, ENNReal.ofReal_div_of_pos J0, ENNReal.ofReal_natCast]
  refine ENNReal.div_le_div_right ?_ _
  calc _ ≤ ENNReal.ofReal n := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ E0]; push_cast at hb; linarith
    _ = ∑ j ∈ range J, ((X.filter (P j)).card : ℝ≥0∞) := by rw [ENNReal.ofReal_natCast, hn, Nat.cast_sum]
    _ ≤ _ := sum_le_sum fun j _ => far j

theorem boundSlope_cut {ε θ M : ℝ} {T H r E : ℕ} (hε : 0 < ε) (hE : 1 ≤ E) (hR : S.Serves ε T) (hH : H + E - 1 < T)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hM : (1 - θ) * M = len ε (H + E - 1) + ε) :
    ENNReal.ofReal (θ * kstar ε * ((log ((len ε T - len ε (H + E - 1)) * log 2 / (θ * ε * kstar ε)) - log M + 1) / log 2))
      ≤ liminf (S.avgAt H r E) atTop := by
  refine transfer S (ε := ε) (T := T) (c := (len ε T - len ε (H + E - 1)) / ε) hE fun G a b h1 h2 h3 => ?_
  have h := (interval_sharp S hε hH hR hθ hθ1 hM G a b h1 h2 h3).2
  have l := ln2_pos
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))) (mul_pos l hε)
  · field_simp
  · ring

theorem step5 {ε κ L L0 lam : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (hk : 0 < κ) (hκ : ε * κ ≤ 3 / 2) (hε0 : ε ≤ L0)
    (h4 : 4 * L0 ≤ L) (hl : lam * log 2 = log L - log L0) (h2 : 2 ≤ lam) :
    κ * (lam - logb 2 lam - 2.1) ≤
      (1 - 1 / lam) * κ * ((log ((L - L0) * log 2 / ((1 - 1 / lam) * ε * κ)) - log ((L0 + ε) * lam) + 1) / log 2) := by
  have l := ln2_pos
  have L0p : 0 < L0 := by linarith
  have lp : 0 < lam := by linarith
  have i0 : 0 < 1 / lam := by positivity
  have i1 : 1 / lam ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have t0 : 0 < 1 - 1 / lam := by linarith
  have ek : 0 < ε * κ := by positivity
  have a : log (L * log 2 / 2) ≤ log ((L - L0) * log 2 / ((1 - 1 / lam) * ε * κ)) := by
    refine log_le_log (by apply div_pos (mul_pos (by linarith) l); norm_num) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (1 - 1 / lam) * ε * κ ≤ 3 / 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ L * log 2 by apply mul_nonneg <;> linarith)
    nlinarith
  have b : log ((L0 + ε) * lam) ≤ log (2 * L0 * lam) := log_le_log (by positivity) (by nlinarith)
  rw [log_div (by apply ne_of_gt; apply mul_pos <;> linarith) (by norm_num), log_mul (by linarith) l.ne'] at a
  rw [log_mul (x := 2 * L0) (by positivity) lp.ne', log_mul (by norm_num) L0p.ne'] at b
  have c := offset_mul
  have c2 := mul_le_mul_of_nonneg_right offset_gt.le l.le
  have lb : logb 2 lam * log 2 = log lam := by rw [logb]; field_simp
  have lb0 : 0 ≤ logb 2 lam := logb_nonneg (by norm_num) (by linarith)
  have d : lam - logb 2 lam - 1.1 ≤
      (log ((L - L0) * log 2 / ((1 - 1 / lam) * ε * κ)) - log ((L0 + ε) * lam) + 1) / log 2 := by
    rw [le_div_iff₀ l]; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left d (by positivity))
  have e : 1 / lam * lam = 1 := by field_simp
  have f : 0 ≤ κ * (1 / lam * (logb 2 lam + 1.1)) := by positivity
  have g : (1 - 1 / lam) * κ * (lam - logb 2 lam - 1.1) =
      κ * (lam - logb 2 lam - 1.1) - κ * (1 / lam * lam) + κ * (1 / lam * (logb 2 lam + 1.1)) := by ring
  rw [g, e]; linarith

theorem boundSlope : BoundSlope K := by
  intro S ε T H r E hε h1 hE hR h4
  have l0 := len_gt hε (H + E - 1)
  have l := ln2_pos
  set lam := logb 2 (len ε T / len ε (H + E - 1)) with hlam
  have h2 : 2 ≤ lam := by
    rw [hlam, le_logb_iff_rpow_le (by norm_num) (by apply div_pos <;> linarith), le_div_iff₀ (by linarith)]
    norm_num; linarith
  have hl : lam * log 2 = log (len ε T) - log (len ε (H + E - 1)) := by
    rw [hlam, logb, log_div (by linarith) (by linarith)]; field_simp
  have hk : 0 < kstar ε := lt_of_lt_of_le (by positivity) (inv_le_kstar hε)
  have hκ : ε * kstar ε ≤ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left (kstar_le hε) hε.le
    rw [mul_add, mul_one_div_cancel hε.ne'] at this; linarith
  have hH : H + E - 1 < T := by
    by_contra hc
    have := len_mono hε (not_lt.1 hc); linarith
  have i0 : 0 < 1 / lam := by positivity
  have i1 : 1 / lam ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  refine le_trans (ENNReal.ofReal_le_ofReal (step5 hε h1 hk hκ (by linarith) h4 hl h2))
    (boundSlope_cut S (M := (len ε (H + E - 1) + ε) * lam) hε hE hR hH (by linarith) (by linarith) ?_)
  field_simp; ring

end LowerBounds.Timelock.Far
