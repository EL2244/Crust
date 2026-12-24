import Ml87.Glaze.Joined.Statement.List
import Ml87.Glaze.Centred.Proof.Check.Rows
-- A copy of `Glaze.Joined.Proof.Check.Rows` at the constants of ML-DSA-87.
/-! # The numbers of the lines: the program against the reals -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical Qty Real
open Finset hiding image
variable {L : Line}

/-- `B`, `t`, the scale and eight terms of the series of `ln (1 + x)`, with a rational `l` in the place of `ln 2`. -/
def bOf (L : Line) (l : ℚ) : ℤ := ⌊6 * 2 ^ 21 / (L.m₀ * l) * L.bt / 10 ^ 5⌋
def lenOf (L : Line) (l : ℚ) : ℚ := L.follow.b * L.m₀ / (6 * 2 ^ 21) * l
def tOf (L : Line) (l : ℚ) : ℚ := L.m₁ / (3 * 2 ^ 16) * l
def series (x : ℚ) : ℚ := -∑ i ∈ range 8, (-x) ^ (i + 1) / (i + 1)
def ctLo (L : Line) : ℚ := 257 / 2 * (series (tOf L lnLo) - 1 / 10 ^ 25) - lenOf L lnHi ^ 2 / (2 * (1 + tOf L lnLo))
def ctHi (L : Line) : ℚ := 257 / 2 * (series (tOf L lnHi) + 1 / 10 ^ 25) - lenOf L lnLo ^ 2 / (2 * (1 + tOf L lnHi))

theorem agree : ∀ L ∈ lines, 0 < L.m₀ ∧ 0 < L.follow.b ∧ bOf L lnLo = bOf L lnHi ∧ L.follow.b = bOf L lnHi ∧ L.m₁ ≤ 321 ∧ 0 ≤ ctLo L ∧
    ⌊ctHi L * (3 * 2 ^ 37) / lnLo + 1 / 2⌋ = ⌊ctLo L * (3 * 2 ^ 37) / lnHi + 1 / 2⌋ ∧ L.follow.C = ⌊ctLo L * (3 * 2 ^ 37) / lnHi + 1 / 2⌋ ∧
    unitsAt (L.level / 1000) lnLo = unitsAt (L.level / 1000) lnHi ∧ L.follow.level = unitsAt (L.level / 1000) lnHi := by decide +kernel

theorem b_eq (h : L ∈ lines) : L.b = L.follow.b := by
  obtain ⟨m, -, e, e', -⟩ := agree L h
  have m : (0 : ℝ) < L.m₀ := Nat.cast_pos.2 m
  have := lnLo_pos; have := log_two_pos
  rw [e', Line.b, Line.scale]
  refine floor_between ?_ ?_ e <;> push_cast <;> gcongr
  exacts [log_two_mem.2, log_two_mem.1]
theorem B_eq (L : Line) : L.B = L.b * L.m₀ / (6 * 2 ^ 21) * log 2 := by
  rw [Line.B, Line.scale, div_div_eq_mul_div]; ring
theorem t_eq (L : Line) : L.t = L.m₁ / (3 * 2 ^ 16) * log 2 := by rw [Line.t, unit]; ring
/-- Rational bounds on `B` and on `t`. -/
theorem B_mem (h : L ∈ lines) : (lenOf L lnLo : ℝ) ≤ L.B ∧ L.B ≤ lenOf L lnHi := by
  have b : (0 : ℝ) < L.follow.b := Int.cast_pos.2 (agree L h).2.1
  rw [B_eq, b_eq h, lenOf, lenOf]
  push_cast
  constructor <;> gcongr
  exacts [log_two_mem.1, log_two_mem.2]
theorem t_mem (L : Line) : (tOf L lnLo : ℝ) ≤ L.t ∧ L.t ≤ tOf L lnHi := by
  rw [t_eq, tOf, tOf]
  push_cast
  constructor <;> gcongr
  exacts [log_two_mem.1, log_two_mem.2]
theorem t_nonneg (L : Line) : 0 ≤ L.t := by have := log_two_pos; rw [t_eq]; positivity
theorem tOf_nonneg (L : Line) : (0 : ℝ) ≤ tOf L lnLo := by have := lnLo_pos; rw [tOf]; push_cast; positivity
theorem lenOf_nonneg (h : L ∈ lines) : (0 : ℝ) ≤ lenOf L lnLo := by
  have b : (0 : ℝ) < L.follow.b := Int.cast_pos.2 (agree L h).2.1
  have := lnLo_pos; rw [lenOf]; push_cast; positivity
theorem series_near {x : ℚ} (h0 : (0 : ℝ) ≤ x) (h1 : (x : ℝ) ≤ 1 / 800) : |log (1 + x) - series x| ≤ 1 / 10 ^ 25 := by
  have a := abs_log_sub_add_sum_range_le (x := -(x : ℝ)) (by rw [abs_neg, abs_of_nonneg h0]; linarith) 8
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add, add_comm] at a
  rw [series]; push_cast; rw [sub_neg_eq_add]
  refine a.trans ((div_le_div₀ (by positivity) (pow_le_pow_left₀ h0 h1 _) (show (0 : ℝ) < 799 / 800 by norm_num) (by linarith)).trans (by norm_num))
theorem tHi_le (h : L ∈ lines) : (tOf L lnHi : ℝ) ≤ 1 / 800 := by
  have m : (L.m₁ : ℝ) ≤ 321 := by exact_mod_cast (agree L h).2.2.2.2.1
  rw [tOf, lnHi]; push_cast; linarith
theorem Ct_mem (h : L ∈ lines) : (ctLo L : ℝ) ≤ L.Ct ∧ L.Ct ≤ ctHi L := by
  obtain ⟨t0, t1⟩ := t_mem L
  obtain ⟨b0, b1⟩ := B_mem h
  have z := tOf_nonneg L; have z' := lenOf_nonneg h; have u := tHi_le h
  have s0 := (abs_le.1 (series_near z (by linarith))).1
  have s1 := (abs_le.1 (series_near (z.trans (t0.trans t1)) u)).2
  have l0 : log (1 + tOf L lnLo) ≤ log (1 + L.t) := log_le_log (by linarith) (by linarith)
  have l1 : log (1 + L.t) ≤ log (1 + tOf L lnHi) := log_le_log (by linarith) (by linarith)
  have q0 : L.B ^ 2 / (2 * (1 + L.t)) ≤ (lenOf L lnHi : ℝ) ^ 2 / (2 * (1 + tOf L lnLo)) := by gcongr; linarith
  have q1 : (lenOf L lnLo : ℝ) ^ 2 / (2 * (1 + tOf L lnHi)) ≤ L.B ^ 2 / (2 * (1 + L.t)) := by gcongr; linarith
  rw [Line.Ct, ctLo, ctHi]; push_cast
  constructor <;> linarith
theorem C_eq (h : L ∈ lines) : L.C = L.follow.C := by
  obtain ⟨-, -, -, -, -, z, e, e', -⟩ := agree L h
  obtain ⟨c0, c1⟩ := Ct_mem h
  have z : (0 : ℝ) ≤ ctLo L := by exact_mod_cast z
  have := lnLo_pos; have := log_two_pos
  rw [e', Line.C, units, unit, div_div_eq_mul_div]
  have := log_two_mem.1; have := log_two_mem.2; have := z.trans c0; have := this.trans c1
  refine round_between ?_ ?_ e <;> push_cast <;> gcongr
theorem start_eq (h : L ∈ lines) : L.start = L.follow.level := by
  obtain ⟨-, -, -, -, -, -, -, -, e, e'⟩ := agree L h
  rw [e', ← units_eq (by positivity) e, Row.start]; push_cast; rfl
theorem N₁_eq (h : L ∈ lines) : L.N₁ = L.follow.N₁ := by rw [Line.N₁, b_eq h]; rfl
theorem far_eq (h : L ∈ lines) : L.far = L.follow.far := by
  rw [Row.far, start_eq h, window_eq, show (2081966214290 : ℤ) = inUnits (350 * 2 ^ 64 / 100) by decide +kernel]; rfl

/-- The scale of the check, `S √(1 + t)`, and rational bounds on its square. -/
def wide (L : Line) : ℝ := L.scale * √(1 + L.t)
theorem wide_sq (h : L ∈ lines) : ((6 * 2 ^ 21 / (L.m₀ * lnHi)) ^ 2 * (1 + tOf L lnLo) : ℚ) ≤ wide L ^ 2 ∧ wide L ^ 2 ≤ ((6 * 2 ^ 21 / (L.m₀ * lnLo)) ^ 2 * (1 + tOf L lnHi) : ℚ) := by
  have m : (0 : ℝ) < L.m₀ := Nat.cast_pos.2 (agree L h).1
  obtain ⟨t0, t1⟩ := t_mem L
  have := lnLo_pos; have := log_two_pos; have := t_nonneg L; have := tOf_nonneg L
  have := log_two_mem.1; have a := log_two_mem.2; have : (0 : ℝ) < lnHi := log_two_pos.trans_le a
  rw [wide, mul_pow, sq_sqrt (by linarith), Line.scale]
  push_cast
  constructor <;> gcongr
theorem wide_pos (h : L ∈ lines) : 0 < wide L := by
  have m : (0 : ℝ) < L.m₀ := Nat.cast_pos.2 (agree L h).1
  have := log_two_pos; have := t_nonneg L
  rw [wide, Line.scale]; positivity
/-- The room of the check, `(B² - D₀²)/(1 + t)`, between rationals. -/
theorem room_mem (h : L ∈ lines) (z : (L.reserve / 10 ^ 4 : ℚ) ^ 2 ≤ lenOf L lnLo ^ 2) :
    (((lenOf L lnLo ^ 2 - (L.reserve / 10 ^ 4) ^ 2) / (1 + tOf L lnHi) : ℚ) : ℝ) ≤ (L.B ^ 2 - (L.reserve / 10 ^ 4) ^ 2) / (1 + L.t) ∧
    (L.B ^ 2 - (L.reserve / 10 ^ 4) ^ 2) / (1 + L.t) ≤ ((lenOf L lnHi ^ 2 - (L.reserve / 10 ^ 4) ^ 2) / (1 + tOf L lnLo) : ℚ) := by
  obtain ⟨t0, t1⟩ := t_mem L
  obtain ⟨b0, b1⟩ := B_mem h
  have z := (Rat.cast_le (K := ℝ)).2 z
  push_cast at z
  have := tOf_nonneg L; have z' := lenOf_nonneg h
  have a := pow_le_pow_left₀ z' b0 2
  have b := pow_le_pow_left₀ (z'.trans b0) b1 2
  push_cast
  exact ⟨div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith), div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)⟩

theorem fine : ∀ L ∈ lines, let f := L.follow
    (2 ^ 14 ≤ f.b ∧ 2 ^ 52 ≤ f.half ∧ f.half < 2 ^ 58 ∧ 2 ^ 82 ≤ f.scale ∧ f.scale < 2 ^ 85) ∧ 0 < L.D ∧
    (∀ p, 0 < (L.reduced p).2 ∧ 0 < (L.reduced p).1 ∧ 2 * f.half < 60 * (2 ^ 42 * ((L.reduced p).2 * 2 ^ 64) / ((L.reduced p).1 * L.D ^ 2))) ∧
    (8 * (1200 ^ 2 * (L.reduced 2).2) ≤ (L.reduced 2).1 ∧ 8 * (32 * 941 ^ 2 * (L.reduced 0).2) ≤ (L.reduced 0).1) ∧
    ((f.scale / 2 ^ 64 / (1 + 2⁻¹ ^ 60) : ℚ) ^ 2 ≤ (6 * 2 ^ 21 / (L.m₀ * lnHi)) ^ 2 * (1 + tOf L lnLo) ∧
      (6 * 2 ^ 21 / (L.m₀ * lnLo)) ^ 2 * (1 + tOf L lnHi) ≤ (f.scale / 2 ^ 64 / (1 - 2⁻¹ ^ 60) : ℚ) ^ 2) ∧
    (L.reserve / 10 ^ 4 : ℚ) ^ 2 ≤ lenOf L lnLo ^ 2 ∧
    2 * f.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 64 * ((lenOf L lnLo ^ 2 - (L.reserve / 10 ^ 4) ^ 2) / (1 + tOf L lnHi)) ≤ (4 : ℚ) ∧
    -4 ≤ 2 * f.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 64 * ((lenOf L lnHi ^ 2 - (L.reserve / 10 ^ 4) ^ 2) / (1 + tOf L lnLo) : ℚ) ∧
    [(L.number : ℤ), f.m₀, f.b, f.C, f.N₁, f.level, f.far, f.halfT, f.lift, f.root96] ∈ vectors := by decide +kernel

theorem scale_near (h : L ∈ lines) : L.follow.scale / 2 ^ 64 / (1 + 2⁻¹ ^ 60) ≤ wide L ∧ wide L ≤ L.follow.scale / 2 ^ 64 / (1 - 2⁻¹ ^ 60) := by
  obtain ⟨n, -, -, -, ⟨s0, s1⟩, -⟩ := fine L h
  obtain ⟨w0, w1⟩ := wide_sq h
  have p := wide_pos h
  have n : (2 ^ 82 : ℝ) ≤ L.follow.scale := by exact_mod_cast n.2.2.2.1
  have s0 := ((Rat.cast_le (K := ℝ)).2 s0).trans w0
  have s1 := w1.trans ((Rat.cast_le (K := ℝ)).2 s1)
  rw [Rat.cast_pow] at s0 s1
  push_cast at s0 s1
  exact ⟨abs_le_of_sq_le_sq' s0 p.le |>.2, (abs_le_of_sq_le_sq' s1 (div_nonneg (by positivity) (by norm_num))).2⟩
theorem half_near (h : L ∈ lines) : |2 * L.follow.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 64 * ((L.B ^ 2 - (L.reserve / 10 ^ 4) ^ 2) / (1 + L.t))| ≤ 4 := by
  obtain ⟨-, -, -, -, -, z, a, b, -⟩ := fine L h
  obtain ⟨r0, r1⟩ := room_mem h z
  have a := (Rat.cast_le (K := ℝ)).2 a
  have b := (Rat.cast_le (K := ℝ)).2 b
  generalize ((lenOf L lnLo ^ 2 - (L.reserve / 10 ^ 4) ^ 2) / (1 + tOf L lnHi) : ℚ) = x at r0 a
  generalize ((lenOf L lnHi ^ 2 - (L.reserve / 10 ^ 4) ^ 2) / (1 + tOf L lnLo) : ℚ) = y at r1 b
  push_cast at a b
  rw [abs_le]; constructor <;> linarith

theorem programmed : Programmed := fun L h => by
  obtain ⟨a, b⟩ := scale_near h
  have p := wide_pos h
  refine ⟨(fine L h).2.2.2.2.2.2.2.2, (b_eq h).symm, (C_eq h).symm, (N₁_eq h).symm, (start_eq h).symm, (far_eq h).symm, ?_, half_near h⟩
  rw [div_le_iff₀ (by norm_num)] at a
  rw [le_div_iff₀ (by norm_num)] at b
  rw [show L.scale * √(1 + L.t) = wide L from rfl, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ p, div_le_iff₀ p]
  constructor <;> linarith

/-- Ranges that hold all lines. The reserve is at most 1/8, and at each variance an entry of size 2^21 leaves no room. -/
structure In (L : Line) : Prop where
  numbers : 2 ^ 14 ≤ L.follow.b ∧ 2 ^ 52 ≤ L.follow.half ∧ L.follow.half < 2 ^ 58 ∧ 2 ^ 82 ≤ L.follow.scale ∧ L.follow.scale < 2 ^ 85
  scaled : 0 < L.D
  variances : ∀ p, 0 < (L.reduced p).2 ∧ 0 < (L.reduced p).1 ∧
    2 * L.follow.half < 60 * (2 ^ 42 * ((L.reduced p).2 * 2 ^ 64) / ((L.reduced p).1 * L.D ^ 2))
  reserve : 8 * (1200 ^ 2 * (L.reduced 2).2) ≤ (L.reduced 2).1 ∧ 8 * (32 * 941 ^ 2 * (L.reduced 0).2) ≤ (L.reduced 0).1
  scale : 1 ≤ wide L ∧ wide L ≤ L.follow.scale / 2 ^ 64 + 1 / 2 ^ 10
  len : 2 * L.follow.half / 2 ^ 64 - 1 / 2 ^ 54 - 0.016 ^ 2 ≤ (L.B ^ 2 - (L.reserve / 10 ^ 4) ^ 2) / (1 + L.t)
theorem inside (h : L ∈ lines) : In L := by
  obtain ⟨a, b, c, d, -⟩ := fine L h
  obtain ⟨s0, s1⟩ := scale_near h
  have e := (abs_le.1 (half_near h)).2
  have n0 : (2 ^ 82 : ℝ) ≤ L.follow.scale := by exact_mod_cast a.2.2.2.1
  have n1 : (L.follow.scale : ℝ) < 2 ^ 85 := by exact_mod_cast a.2.2.2.2
  rw [div_le_iff₀ (by norm_num)] at s0
  rw [le_div_iff₀ (by norm_num)] at s1
  refine ⟨a, b, c, d, ⟨?_, ?_⟩, ?_⟩ <;> norm_num at * <;> linarith

theorem In.real (h : In L) (p) : 0 < ((L.reduced p).2 : ℝ) ∧ 0 < ((L.reduced p).1 : ℝ) := by
  exact_mod_cast And.intro (h.variances p).1 (h.variances p).2.1
theorem sigma_sq (h : In L) (p) : Centred.sigma L.toRow p ^ 2 = (L.reduced p).1 / (L.reduced p).2 := by
  have t : (0 : ℝ) < L.T' := by simpa [Row.reduced] using (h.real 0).1
  have one {a : ℝ} (e : a - 16 ^ 2 = (L.reduced p).1 / (L.reduced p).2) : √(√a ^ 2 - 16 ^ 2) ^ 2 = (L.reduced p).1 / (L.reduced p).2 := by
    have := div_pos (h.real p).2 (h.real p).1
    rw [Real.sq_sqrt (by linarith : 0 ≤ a), Real.sq_sqrt (by linarith), e]
  fin_cases p
  · exact one (by simp [Row.reduced]; field_simp; ring)
  · refine one ?_
    by_cases c : L.dev₀ = 0 <;> simp [Row.reduced, c] <;> field_simp <;> ring
  · exact one (by simp [Row.reduced]; field_simp; ring)

end Glaze.Game.Joined.Check
