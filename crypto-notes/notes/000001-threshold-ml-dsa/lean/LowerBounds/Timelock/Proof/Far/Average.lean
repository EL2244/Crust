import LowerBounds.Timelock.Proof.Far.Interval
/-! From sums of leads over views to averages of far keys over time. -/
namespace LowerBounds.Timelock.Far
open Real Finset Filter
open scoped Classical ENNReal Topology

theorem count_mul {lo hi J E : ℕ} (hE : 1 ≤ E) (hhi : hi ≤ J * E) :
    hi - lo - (E - 1) ≤ E * ((range J).filter fun j => lo ≤ j * E ∧ j * E < hi).card := by
  have a1 := Nat.div_add_mod (lo + E - 1) E
  have a2 := Nat.mod_lt (lo + E - 1) hE
  have b1 := Nat.div_add_mod (hi + E - 1) E
  have b2 := Nat.mod_lt (hi + E - 1) hE
  set u := (lo + E - 1) / E
  set v := (hi + E - 1) / E
  have sub : Ico u v ⊆ (range J).filter fun j => lo ≤ j * E ∧ j * E < hi := by
    intro j hj
    rw [mem_Ico] at hj
    have c1 : E * u ≤ j * E := by rw [mul_comm j]; exact Nat.mul_le_mul_left E hj.1
    have c2 : E * (j + 1) ≤ E * v := Nat.mul_le_mul_left E hj.2
    rw [mul_add, mul_one, mul_comm E j] at c2
    have c3 : j * E < hi := by omega
    exact mem_filter.2 ⟨mem_range.2 (lt_of_mul_lt_mul_right (c3.trans_le hhi) (Nat.zero_le E)), by omega, c3⟩
  have h := Nat.mul_le_mul_left E (card_le_card sub)
  rw [Nat.card_Ico, Nat.mul_sub] at h
  omega

variable {K : Type*} (S : Sched K)

def Sched.Cnt (ε : ℝ) (T H : ℕ) (y v : ℤ) : Prop := v - (min (S.ld (cap ε T) v) T : ℕ) ≤ y ∧ y + H < v

theorem cnt_le_far (ε : ℝ) (T H : ℕ) (y : ℤ) (X : Finset ℤ) :
    ((X.filter (S.Cnt ε T H y)).card : ℝ≥0∞) ≤ S.far H y := by
  have sub : ((X.filter (S.Cnt ε T H y) : Finset ℤ) : Set ℤ) ⊆ S.view '' {k | y + H < S.view k ∧ S.made k ≤ y} := by
    intro v hv
    obtain ⟨h1, h2⟩ := (mem_filter.1 (mem_coe.1 hv)).2
    obtain ⟨k, hx, hc⟩ := S.ld_ex (M := cap ε T) (v := v) (by omega)
    exact ⟨k, ⟨by omega, by omega⟩, hx⟩
  have h := (Set.encard_le_encard sub).trans (Set.encard_image_le _ _)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  have h2 := ENat.toENNReal_le.2 h
  simpa [Sched.far] using h2

theorem w_le_count (ε : ℝ) {T H r E J : ℕ} (hE : 1 ≤ E) {v : ℤ} (h1 : (r : ℤ) + T - 1 < v)
    (h2 : v < r + J * E + H + 1) :
    S.w ε T (H + E - 1) v ≤ E * ((range J).filter fun j : ℕ => S.Cnt ε T H (r + j * E) v).card := by
  by_cases hm : min (S.ld (cap ε T) v) T ≤ H
  · simp only [Sched.w]; omega
  obtain ⟨lo, hlo⟩ : ∃ lo : ℕ, (lo : ℤ) = v - (min (S.ld (cap ε T) v) T : ℕ) - r :=
    ⟨(v - (min (S.ld (cap ε T) v) T : ℕ) - r).toNat, by omega⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ℕ, (hi : ℤ) = v - H - r := ⟨(v - H - r).toNat, by omega⟩
  have h := count_mul (lo := lo) (hi := hi) (J := J) hE (by
    have : (hi : ℤ) ≤ (J * E : ℕ) := by push_cast; omega
    exact_mod_cast this)
  have e : ((range J).filter fun j => lo ≤ j * E ∧ j * E < hi) =
      (range J).filter fun j : ℕ => S.Cnt ε T H (r + j * E) v := by
    refine filter_congr fun j _ => ?_
    have : ((j * E : ℕ) : ℤ) = j * E := by push_cast; ring
    simp only [Sched.Cnt]; omega
  rw [e] at h
  simp only [Sched.w]; omega

theorem boundFin : BoundFin K := by
  intro S ε T H r E J hε hE hR hH hJ
  set X := Ioo ((r : ℤ) + T - 1) (r + J * E + H + 1)
  have hb := (interval_bound S hε hH hR (J * E + H + 2 - T) ((r : ℤ) + T - 1) (r + J * E + H + 1) (by omega)
    (by rw [Nat.cast_sub (by omega)]; push_cast; ring) (by omega)).2
  rw [Nat.cast_sub (by omega)] at hb
  set n := ∑ j ∈ range J, (X.filter (S.Cnt ε T H (r + j * E))).card with hn
  have dc : ∑ v ∈ X, S.w ε T (H + E - 1) v ≤ E * n := by
    have : n = ∑ v ∈ X, ((range J).filter fun j : ℕ => S.Cnt ε T H (r + j * E) v).card := by
      simp only [hn, card_filter]; exact sum_comm
    rw [this, mul_sum]
    exact sum_le_sum fun v hv => w_le_count S ε hE (mem_Ioo.1 hv).1 (mem_Ioo.1 hv).2
  have dr : ∑ v ∈ X, (S.w ε T (H + E - 1) v : ℝ) ≤ E * n := by exact_mod_cast dc
  have E0 : (0 : ℝ) < E := by exact_mod_cast hE
  calc _ ≤ ENNReal.ofReal n := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left dr hε.le
        simp only [rate] at hb
        push_cast at hb ⊢
        nlinarith
    _ = ∑ j ∈ range J, ((X.filter (S.Cnt ε T H (r + j * E))).card : ℝ≥0∞) := by
        rw [ENNReal.ofReal_natCast, hn, Nat.cast_sum]
    _ ≤ _ := sum_le_sum fun j _ => cnt_le_far S ε T H _ X

theorem boundSharp : BoundSharp K := by
  intro S ε T H r E hε hE hR
  by_cases hH : H + E - 1 ≤ T
  swap
  · have l0 := len_gt hε T
    have lm := len_mono hε (show T ≤ H + E - 1 by omega)
    have h1 : logb 2 (len ε T / len ε (H + E - 1)) ≤ 0 :=
      logb_nonpos (by norm_num) (by apply div_nonneg <;> linarith) (div_le_one_of_le₀ lm (by linarith))
    rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [offset_lt]) hε.le)]
    exact bot_le
  set κ := logb 2 (len ε T / len ε (H + E - 1)) + offset
  set C := (κ * ((H + 2 : ℝ) - T) - (len ε T - len ε (H + E - 1))) / (ε * E)
  have E0 : (0 : ℝ) < E := by exact_mod_cast hE
  have lim : Tendsto (fun J : ℕ => ENNReal.ofReal (κ / ε + C / J)) atTop (𝓝 (ENNReal.ofReal (κ / ε))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_const_nhds (x := κ / ε)).add (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [← lim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop (T + 1)] with J hJ
  have J0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have h := boundFin S ε T H r E J hε hE hR hH (by nlinarith)
  have e : κ / ε + C / J = (κ * ((J * E + H + 2 : ℝ) - T) - (len ε T - len ε (H + E - 1))) / (ε * E) / J := by
    simp only [C]; field_simp; ring
  rw [e, ENNReal.ofReal_div_of_pos J0, ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right h _

theorem boundAt : BoundAt K := by
  intro S ε T H r E hε hE hR _
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (boundSharp S ε T H r E hε hE fun y _ => hR y)
  exact div_le_div_of_nonneg_right (by linarith [offset_gt]) hε.le

theorem avg_eq (H : ℕ) : S.avgAt H 0 1 = S.avg H := by
  funext J; simp [Sched.avgAt, Sched.avg]

theorem bound : Bound K := by
  intro S ε T H hε hR hL
  have h := boundAt S ε T H 0 1 hε le_rfl hR (by simpa using hL)
  rwa [avg_eq, Nat.add_sub_cancel] at h

end LowerBounds.Timelock.Far
