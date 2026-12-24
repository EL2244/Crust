import MirroredPick.Statement.Mirror
import Common.Tools.Given
/-! # The threshold of one step -/
noncomputable section
namespace MirroredPick
open Classical Finset Common

theorem P_pred : P - 1 = 524243 * 2 ^ 53 := rfl
theorem P_eq : P = 524243 * 2 ^ 53 + 1 := rfl
theorem P_int : ((P : ℕ) : ℤ) = 524243 * 2 ^ 53 + 1 := rfl

namespace Row
variable {r : Row} (hr : r.Ok)
include hr

theorem cells : r.U * 2 ^ r.n = 524243 * 2 ^ 53 := by
  rw [U, P_pred]
  exact Nat.div_mul_cancel (Dvd.dvd.mul_left (pow_dvd_pow 2 (by have := hr.2.1; omega)) _)

theorem U_ge : 2 ^ 44 ≤ r.U := by
  have h := cells hr
  have h2 : 2 ^ r.n ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) hr.2.1
  by_contra hc
  have : r.U * 2 ^ r.n ≤ 2 ^ 44 * 2 ^ 27 := Nat.mul_le_mul (by omega) h2
  omega

theorem U_le : 2 ^ 11 * r.U ≤ 524243 * 2 ^ 53 := by
  have h2 : 2 ^ 11 ≤ 2 ^ r.n := Nat.pow_le_pow_right (by norm_num) hr.1
  rw [← cells hr, mul_comm]
  exact Nat.mul_le_mul_left _ h2

theorem line_eq : (r.ϰ = 4 ∧ r.line = 524243 * 2 ^ 51) ∨ (r.ϰ = 8 ∧ r.line = 524243 * 2 ^ 50) := by
  rcases hr.2.2.2.2.2.2 with h | h
  · exact .inl ⟨h, by rw [line, h, P_pred]; norm_num⟩
  · exact .inr ⟨h, by rw [line, h, P_pred]; norm_num⟩

theorem low_le : (r.T - 1) * (r.U / 2 ^ r.l) ≤ r.U :=
  (Nat.mul_le_mul_right _ hr.2.2.2.2.2.1).trans (Nat.mul_div_le _ _)

theorem half_low : 2 * ((r.T - 1) * (r.U / 2 ^ (r.l + 1))) ≤ (r.T - 1) * (r.U / 2 ^ r.l) ∧
    (r.T - 1) * (r.U / 2 ^ r.l) ≤ 2 * ((r.T - 1) * (r.U / 2 ^ (r.l + 1))) + 16 := by
  have e : r.U / 2 ^ (r.l + 1) = r.U / 2 ^ r.l / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have t : r.T - 1 ≤ 16 := by have := hr.2.2.2.2.1; omega
  rw [e]
  generalize r.U / 2 ^ r.l = W, r.T - 1 = t' at *
  have h1 : 2 * (W / 2) ≤ W := by omega
  have h2 : W ≤ 2 * (W / 2) + 1 := by omega
  constructor <;> nlinarith

end Row

/-- The top bit of a difference of top parts, over the integers. -/
theorem top_bit {U h v ρ D w : ℤ} (hU : 0 < U) (hh : 0 < h) (v0 : 0 ≤ v) (v1 : v < 2 * h * U) (ρ0 : 0 ≤ ρ) (ρ1 : ρ < 2 * h * U)
    (e : ρ = v - D + w * (2 * h * U + 1)) (D0 : -(h * U) < D) (D1 : D < h * U - U) :
    (v / U - ρ / U) % (2 * h) < h ↔ v % U - U < D := by
  have ev := Int.mul_ediv_add_emod v U
  have eρ := Int.mul_ediv_add_emod ρ U
  have a0 := Int.emod_nonneg v hU.ne'
  have a1 := Int.emod_lt_of_pos v hU
  have b0 := Int.emod_nonneg ρ hU.ne'
  have b1 := Int.emod_lt_of_pos ρ hU
  have c0 : 0 ≤ v / U := Int.ediv_nonneg v0 hU.le
  have c1 : v / U < 2 * h := Int.ediv_lt_of_lt_mul hU v1
  have hU0 : 0 < h * U := mul_pos hh hU
  have w0 : -1 ≤ w := by by_contra c; nlinarith
  have w1 : w ≤ 1 := by by_contra c; nlinarith
  generalize v / U = vh, v % U = vl, ρ / U = ρh, ρ % U = ρl at *
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = vh - ρh + w * (2 * h) := ⟨_, rfl⟩
  have key : U * δ = D - w - vl + ρl := by rw [hδ]; linear_combination ev - eρ - e
  have m : (vh - ρh) % (2 * h) = δ % (2 * h) := by rw [hδ, Int.add_mul_emod_self_right]
  have d0 : -h ≤ δ := by by_contra c; nlinarith
  have d1 : δ < h := by by_contra c; nlinarith
  have sign : δ % (2 * h) < h ↔ 0 ≤ δ := by
    constructor
    · intro l
      by_contra c
      have : δ % (2 * h) = δ + 2 * h := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · intro l
      rwa [Int.emod_eq_of_lt l (by omega)]
  rw [m, sign]
  have hv : 0 ≤ U * vh := mul_nonneg hU.le c0
  have hv' : U * vh ≤ 2 * h * U - U := by nlinarith
  obtain rfl | rfl | rfl : w = -1 ∨ w = 0 ∨ w = 1 := by omega
  all_goals
    constructor
    · intro l; by_contra c; nlinarith
    · intro l; by_contra c; nlinarith

theorem mem_interval {lo : ℤ} {w : ℕ} {a : ℤ} : a ∈ (interval lo w).support ↔ lo ≤ a ∧ a ≤ lo + w := by
  rw [interval, show ∀ (f : Fin (w + 1) → ℤ) p, f <$> p = PMF.map f p from fun _ _ => rfl, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨v, -, rfl⟩
    have := v.2
    omega
  · rintro ⟨h0, h1⟩
    exact ⟨⟨(a - lo).toNat, by omega⟩, PMF.mem_support_uniformOfFintype _, by simp only; omega⟩

namespace Kit
variable {r : Row} {κ : Kit} {d a : ℤ}

theorem second_range (ha : a ∈ (κ.second r d).support) : 0 ≤ a ∧ a < 2 ^ 34 := by
  have := mem_interval.1 (support_given_subset ha)
  omega

theorem second_passes (ha : a ∈ (κ.second r d).support) : κ.v - κ.masked r d - a ≠ -1 := by
  refine given_passes (p := interval 0 (2 ^ 34 - 1)) (test := fun a : ℤ => κ.v - κ.masked r d - a ≠ -1) ?_ ha
  rw [event_ne_zero_iff]
  by_cases h : κ.v - κ.masked r d - ((0 : ℤ) : ZMod P) = -1
  · refine ⟨1, fun h1 => ?_, mem_interval.2 (by norm_num)⟩
    have : Fact (1 < P) := ⟨by rw [P_eq]; norm_num⟩
    have e : (1 : ZMod P) = 0 := by
      simp only [Int.cast_zero, Int.cast_one] at h h1
      linear_combination h - h1
    exact one_ne_zero e
  · exact ⟨0, h, mem_interval.2 (by norm_num)⟩

theorem low_bound (hr : r.Ok) (hκ : κ.Ok r) : κ.s + 2 ^ 34 + r.U ≤ r.zone ∧ r.zone ≤ 2 * r.U + r.U / 64 := by
  have t : r.T - 1 ≤ 16 := by have := hr.2.2.2.2.1; omega
  have h1 : (r.T - 1) * (r.U / 2 ^ r.l + 2 ^ 34 + 2 ^ 15) ≤ (r.T - 1) * (r.U / 2 ^ r.l) + 16 * (2 ^ 34 + 2 ^ 15) := by
    rw [add_assoc, mul_add]; gcongr
  have h2 := Row.U_ge hr
  have h3 := Row.low_le hr
  have h4 := Row.cells hr
  have h5 : 2 ^ r.n ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) hr.2.1
  have h6 : 524243 * 2 ^ 26 ≤ r.U := by
    by_contra hc
    have : r.U * 2 ^ r.n < 524243 * 2 ^ 26 * 2 ^ 27 := Nat.mul_lt_mul_of_lt_of_le (by omega) h5 (by norm_num)
    omega
  unfold Ok at hκ
  unfold Row.zone
  omega

theorem shift_range (hr : r.Ok) (hκ : κ.Ok r) (ha : a ∈ (κ.second r d).support) :
    -(r.c : ℤ) ≤ κ.shift r a ∧ κ.shift r a < r.c := by
  have h1 := second_range ha
  have h2 := low_bound hr hκ
  have h3 : κ.v.val % r.U < r.U := Nat.mod_lt _ (by have := Row.U_ge hr; omega)
  unfold shift Row.c
  omega

theorem zero_iff (hr : r.Ok) (hκ : κ.Ok r) (hd : 100 * |d| ≤ (50 * r.ϰ - 1) * r.line) (ha : a ∈ (κ.second r d).support) :
    κ.Zero r d a ↔ κ.shift r a < d := by
  unfold Zero
  split_ifs with hv
  · rfl
  have below (z : ZMod P) (hz : z ≠ -1) : z.val < 524243 * 2 ^ 53 := by
    have h1 := z.val_lt
    have h2 : z.val ≠ P - 1 := fun e => hz (by
      rw [← ZMod.natCast_zmod_val z, e, Nat.cast_sub (by rw [P_eq]; omega), ZMod.natCast_self]; simp)
    have h3 := P_eq
    omega
  have h1 := second_range ha
  have h2 := low_bound hr hκ
  have h3 := Row.U_ge hr
  have h4 := Row.U_le hr
  obtain ⟨m, hm⟩ : ∃ m, r.n = m + 1 := ⟨r.n - 1, by have := hr.1; omega⟩
  have cells : 2 * (2 : ℤ) ^ m * r.U = 524243 * 2 ^ 53 := by
    have := Row.cells hr
    rw [hm, pow_succ] at this
    have h : ((r.U * (2 ^ m * 2) : ℕ) : ℤ) = (524243 * 2 ^ 53 : ℕ) := by rw [this]
    push_cast at h ⊢
    linear_combination h
  have half : (2 : ℤ) ^ m * r.U = 524243 * 2 ^ 52 := by linarith
  set ρ := κ.v - κ.masked r d - a with hρ
  obtain ⟨w, hw⟩ : ((P : ℕ) : ℤ) ∣ (ρ.val : ℤ) - (κ.v.val - (d - r.c + κ.s + a)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [hρ, masked]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
    ring
  have hl := Row.line_eq hr
  have bound : -(524243 * 2 ^ 52 : ℤ) + 5 * r.U / 2 ≤ d ∧ d ≤ 524243 * 2 ^ 52 - 5 * r.U / 2 := by
    have := neg_abs_le d
    have := le_abs_self d
    rcases hl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hd <;> push_cast at hd <;> omega
  have key := top_bit (U := r.U) (h := 2 ^ m) (v := κ.v.val) (ρ := ρ.val) (D := d - r.c + κ.s + a) (w := w)
    (by omega) (by positivity) (by positivity) (by rw [cells]; exact_mod_cast below _ hv) (by positivity)
    (by rw [cells]; exact_mod_cast below _ (second_passes ha))
    (by rw [cells]; linear_combination hw + w * P_int)
    (by rw [half]; unfold Row.c; omega) (by rw [half]; unfold Row.c; omega)
  unfold TopZero shift
  rw [hm, Nat.add_sub_cancel, pow_succ']
  push_cast
  rw [key]
  omega

end Kit

theorem range_iff {k l : ℕ} {d : ℤ} : (d : ℚ) ≤ ((k : ℚ) / 2 - 0.01) * l ↔ 100 * d ≤ (50 * k - 1) * l := by
  rw [← Int.cast_le (R := ℚ)]
  push_cast
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

theorem threshold : Threshold := fun r κ hr hκ d hd a ha => by
  refine ⟨Kit.zero_iff hr hκ (range_iff.1 (by rwa [Int.cast_abs])) ha, ?_⟩
  have := Kit.shift_range hr hκ ha
  unfold Row.c at this
  rcases abs_cases (κ.shift r a) with h | h <;> omega

end MirroredPick
