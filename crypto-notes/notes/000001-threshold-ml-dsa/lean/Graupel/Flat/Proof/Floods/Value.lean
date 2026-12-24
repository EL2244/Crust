import Graupel.Flat.Proof.Plan.Smudge
import Graupel.Proof.RoundTable
/-! # Flat Graupel: the split at z, and the cost of one request to the box of smudging -/
noncomputable section
namespace Graupel.Flat.Floods
open Classical Finset Function Common Real
open Graupel.Flat.Sums (draw)
open Graupel.Proof.Flood (ratio edge lam eps samp three join fold eps_le eps_pos lam_pos two_small two_le two_sq mix_band
  value_of fold_within ratio_mono ratio_le ratio_nonneg edge_anti edge_nonneg join_pos join_anti fold_pos fold_le samp_pos samp_le
  wide_sum wide_edge two_sum two_edge place_div)
variable {s : ℝ} {η bits : ℕ}

theorem lam_le : lam 1.49 ≤ 1.0001 / 2 ^ 62 := by
  have a := (eps_le (s := 1.49) (k := 62) (m := 0) (by norm_num) (by norm_num)).trans (two_small 62 (by norm_num))
  have := eps_pos 1.49
  unfold lam; nlinarith
/-- The draw at z is near the draw in two steps, where the first step is the error of a mask. -/
theorem split_within (hs : 2 ≤ s) (h : 1 ≤ η) (X : ℝ) :
    Proof.Flood.Within (1 / 2 ^ 59) (gauss (s * √η) X) (Flood.one bits .response s η X) := by
  have e1 : 1 ≤ √(η : ℝ) := one_le_sqrt.2 (by exact_mod_cast h)
  have b : 2 ≤ s * √η := by nlinarith
  have w : (216 * 2 ^ 8 * q / P4 : ℝ) ^ 2 ≤ 1.76 := by norm_num [q, P4, P]
  have p : (1 : ℝ) ≤ 2 ^ bits := one_le_pow₀ one_le_two
  have l : (3 : ℝ) ≤ 216 * (q * 2 ^ bits) := by norm_num [q]; linarith
  have z : (P4 : ℝ) ≠ 0 := by norm_num [P4, P]
  have r := sq_sqrt (x := (s * √η) ^ 2 - (216 * 2 ^ 8 * q / P4) ^ 2) (by nlinarith)
  have r0 := sqrt_nonneg ((s * √η) ^ 2 - (216 * 2 ^ 8 * q / P4) ^ 2)
  have e (j : ℤ) : X + 2 ^ 8 / (2 ^ bits * P4) * j = X + 2 ^ 8 * j / (2 ^ bits * P4) := by ring
  have := mix_band (σ := 216 * (q * 2 ^ bits)) (τ := √((s * √η) ^ 2 - (216 * 2 ^ 8 * q / P4) ^ 2)) (B := s * √η)
    (h := 2 ^ 8 / (2 ^ bits * P4)) (s₁ := 1.49) (s₂ := 1.49) (s₃ := 1.49) (s₄ := 1.49) 0 X (by rw [r]; field_simp; ring)
    (by norm_num) (by linarith) (by norm_num) (le_of_sq_le_sq (by rw [r]; nlinarith) r0) (by norm_num) (by linarith) (by norm_num)
    (by
      have t : s * √η ≤ 2 * √((s * √η) ^ 2 - (216 * 2 ^ 8 * q / P4) ^ 2) :=
        le_of_sq_le_sq (by rw [mul_pow 2, r]; nlinarith) (by linarith)
      rw [le_div_iff₀ (by linarith)]; nlinarith)
  simp only [mul_zero, add_zero, e] at this
  have a := lam_le
  have a0 := lam_pos 1.49
  exact this.symm.within (by linarith) (by linarith) (by nlinarith)

/-- A lower bound on the width of each party's noise. -/
def dev : Masked → ℝ | .w => 1314 | .lock => 4.25 | _ => 2
/-- The price of the split at the lock and at z. -/
def more : Masked → ℝ → ℝ | .lock, a => ratio a fold | .response, a => ratio a (1 / 2 ^ 59) | _, _ => 0
theorem two_le_dev (m : Masked) : 2 ≤ dev m := by cases m <;> norm_num [dev]
theorem dev_le (m : Masked) (i : ℕ) : dev m ≤ (draw m i).least := by
  cases m <;> simp only [draw, dev] <;> first | (split_ifs <;> norm_num [NoiseDraw.least]) | exact le_rfl
theorem value (hb : 10 ≤ bits) (m : Masked) : Proof.Flood.Value (dev m) (Flood.one bits m) (more m) :=
  value_of (two_le_dev m) fun a s η X ha hs h => by
    cases m
    · exact .self (by linarith) _
    · exact .self (by linarith) _
    · exact .self (by linarith) _
    · exact (fold_within hs h (Nat.pow_le_pow_right two_pos hb) X).div ha
    · exact (split_within hs h X).div ha
def flat (m : Masked) : ℝ := ratio 16384 (join (dev m)) + edge 16384 (dev m) + more m 16384 + 128 * samp
/-- The divergence of order 4,096 that one request adds. -/
def cost (m : Masked) : ℝ := (1 + 1 / 4096) * (16384 * m.cap / (2 * dev m ^ 2) + m.size * flat m)
theorem flat_nonneg (m : Masked) : 0 ≤ flat m := by
  have := ratio_nonneg (join_pos (dev m)).le; have := edge_nonneg (dev m); have := samp_pos
  have : 0 ≤ more m 16384 := by
    cases m <;> first | exact le_rfl | exact ratio_nonneg fold_pos.le | exact ratio_nonneg (by positivity)
  unfold flat; positivity
theorem cost_nonneg (m : Masked) : 0 ≤ cost m := by
  have := flat_nonneg m
  have : 0 ≤ m.cap := by cases m <;> simp only [Masked.cap] <;> positivity
  unfold cost; positivity
theorem three_le {m : Masked} {x : ℝ} (hs : dev m ≤ s) (hη : η ≤ 128) :
    three 16384 samp s x η + more m 16384 ≤ 16384 * x ^ 2 / (2 * dev m ^ 2) + flat m := by
  have d := two_le_dev m
  have a := ratio_mono (a := 16384) (by norm_num) (join_pos s).le (join_anti (by linarith) hs)
  have b := edge_anti (a := 16384) (by norm_num) (by linarith) hs
  have c : 16384 * x ^ 2 / (2 * s ^ 2) ≤ 16384 * x ^ 2 / (2 * dev m ^ 2) := by gcongr
  have e : (η : ℝ) * samp ≤ 128 * samp := mul_le_mul_of_nonneg_right (by exact_mod_cast hη) samp_pos.le
  unfold three flat; linarith
theorem ask_div (hb : 10 ≤ bits) (x : Flood) (h : x.Fits) : Proof.Flood.Div 4096 x.real (x.ideal bits) (cost x.m) := by
  obtain ⟨h1, hη, hm⟩ := h
  have e : (4 : ℝ) * 4096 = 16384 := by norm_num
  have one (i : Fin x.m.size) : Proof.Flood.Div (β := (Fin x.η → ℤ) × ℤ) 4096
      (shownSum fun j => tableSampler.distribution _ (x.input i j))
      (coined (each x.η fun _ => roundCoin (draw x.m i).bits) fun e => Flood.one bits x.m (draw x.m i).deviation x.η
        (x.centre i + ∑ j, (e j : ℝ) / 2 ^ (draw x.m i).bits))
      ((1 + 1 / 4096) * (16384 * (∑ j, (x.input i j).1.1 - x.centre i) ^ 2 / (2 * dev x.m ^ 2) + flat x.m)) := by
    have met := Proof.Round.met (draw x.m i)
    have d := (dev_le x.m i).trans met.1
    have t := three_le (x := ∑ j, (x.input i j).1.1 - x.centre i) d hη
    have := value hb x.m ℤ (roundCoin (draw x.m i).bits) (fun e => e / 2 ^ (draw x.m i).bits) x.η _ (fun j => (x.input i j).1.1)
      4096 samp _ (x.centre i) (∑ j, (x.input i j).1.1 - x.centre i) (by norm_num) d h1 hη (add_sub_cancel _ _).symm
      fun j => e ▸ met.2 (x.input i j)
    exact this.mono (by norm_num) (by rw [e]; gcongr)
  refine (Proof.Flood.Div.each (by norm_num) one).mono (by norm_num) ?_
  have := two_le_dev x.m
  rw [← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum, cost, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr

theorem squares : ((2 : ℝ) ^ (-49.3 : ℝ)) ^ 2 ≤ 1 / 2 ^ 98 ∧ ((2 : ℝ) ^ (-74 : ℝ)) ^ 2 ≤ 1 / 2 ^ 148 ∧
    ((2 : ℝ) ^ (-55.14 : ℝ)) ^ 2 ≤ 1 / 2 ^ 110 ∧ ((2 : ℝ) ^ (-43.62 : ℝ)) ^ 2 ≤ 1.6935 / 2 ^ 88 ∧
    ((2 : ℝ) ^ (-42.1 : ℝ)) ^ 2 ≤ 1.7412 / 2 ^ 85 := by
  simp only [two_sq]
  exact ⟨(two_le (-99) 2 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    (two_le (-148) 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    (two_le (-111) 18 25 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    (two_le (-88) 19 25 1.6935 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    (two_le (-85) 4 5 1.7412 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)⟩
/-- The costs of 2 ^ 60 requests of each kind. -/
theorem total : 2 ^ 60 * (cost .w + cost .key + cost .value + cost .lock + cost .response) ≤ 0.0044 := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := squares
  have s1 := wide_sum (s := 1314) (by norm_num)
  have e1 := wide_edge (s := 1314) (by norm_num)
  have s2 := wide_sum (s := 4.25) le_rfl
  have e2 := wide_edge (s := 4.25) le_rfl
  have r := ratio_le (th := 1 / 2 ^ 59) (by positivity) le_rfl (by norm_num)
  simp only [cost, flat, more, dev, Masked.cap, Masked.size, place_div]
  push_cast
  linarith [two_sum, two_edge, fold_le, samp_le]
end Graupel.Flat.Floods
