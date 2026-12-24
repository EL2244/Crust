import MoulinTables.Proof.Coin.Checks
import Common.Tools.GaussTail

/-! # The totals of the tables and the tail of the coin -/
noncomputable section
namespace MoulinTables
open Common Finset Classical
open MoulinCores (byMass restAtZero nearest bits)
open MoulinCores.CoinCheck (lo hi encl byMass_toReal sum_restAtZero)
namespace Coin

theorem circle_cast (r : Row) : (circleQ r : ℝ) = r.circle := by
  cases r <;> norm_num [circleQ, Row.circle, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
theorem circle_pos (r : Row) : 0 < r.circle := by
  rw [← circle_cast]; cases r <;> norm_num [circleQ, Row.k₁, Row.k₂]
/-- The ratio `exp (-L/2^22)` of the tail. -/
def ratio (r : Row) : ℝ := Real.exp (-(r.circle / 2 ^ 22))
theorem ratio_pos (r : Row) : 0 < ratio r := Real.exp_pos _
theorem ratio_lt (r : Row) : ratio r < 1 := Real.exp_lt_one_iff.2 (by have := circle_pos r; simp only [Left.neg_neg_iff]; positivity)
theorem ratio_pow (r : Row) (n : ℕ) : ratio r ^ n = Real.exp (-(n * r.circle / 2 ^ 22)) := by
  rw [ratio, ← Real.exp_nat_mul]; congr 1; ring

/-- The digits from the bit `s` on, on top of a number under `2^s`. -/
def under (r : Row) (p : PMF ℕ) (s : ℕ) (l : List (ℕ × ℕ)) : PMF ℕ := p.bind fun x => (r.above s l).map (x + ·)
theorem under_cons (r : Row) (p : PMF ℕ) (s : ℕ) (d : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    under r p s (d :: l) = under r (atop p (2 ^ s) (byMass (r.digitMasses s d.1 d.2))) (s + d.1) l := by
  change p.bind (fun x => ((byMass (r.digitMasses s d.1 d.2)).bind fun j => (r.above (s + d.1) l).bind fun y => PMF.pure (2 ^ s * j.val + y)).map
    (x + ·)) = _
  simp only [under, atop, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, ← add_assoc]
  rfl

theorem near_under (r : Row) : ∀ (l : List (ℕ × ℕ)) (s : ℕ) (xs) (e e' : ℕ × ℕ) (p : PMF ℕ), Chain (circleQ r) s l xs e e' →
    Near (ratio r) (2 ^ s) p (e.1 / 2 ^ 80) (e.2 / 2 ^ 80) →
    Near (ratio r) (2 ^ (s + (l.map (·.1)).sum)) (under r p s l) (e'.1 / 2 ^ 80) (e'.2 / 2 ^ 80)
  | [], s, _, e, e', p, c, h => by
    obtain rfl : e = e' := c
    have : under r p s [] = p := by
      change p.bind (fun x => (PMF.pure 0).map (x + ·)) = p
      simp only [PMF.pure_map, add_zero, PMF.bind_pure]
    simpa only [this, List.map_nil, List.sum_nil, add_zero] using h
  | _ :: _, _, [], _, _, _, c, _ => c.elim
  | d :: l, s, x :: xs, e, e', p, ⟨listed, step, rest⟩, h => by
    have hr : ratio r ^ 2 ^ s = Real.exp (-((2 ^ s * circleQ r / 2 ^ 22 : ℚ) : ℝ)) := by rw [ratio_pow]; push_cast; rw [circle_cast]
    obtain ⟨hl, hh⟩ := encl step.1 step.2.1
    rw [← hr] at hl hh
    have l0 : (0 : ℝ) < lo (2 ^ s * circleQ r / 2 ^ 22) := by exact_mod_cast step.2.2.1
    have masses : r.digitMasses s d.1 d.2 = fun j => x.1.getD j.val 0 := by
      have e (j : Fin (2 ^ d.1 - 1 + 1)) : Real.exp (-(2 ^ s * j.val * r.circle / 2 ^ 22)) = (ratio r ^ 2 ^ s) ^ j.val := by
        rw [← pow_mul, ratio_pow]; push_cast; rfl
      simp only [Row.digitMasses, e]
      refine listed.eq fun j => ?_
      rw [Fin.sum_univ_eq_sum_range fun i => (ratio r ^ 2 ^ s) ^ i]
      push_cast
      generalize ratio r ^ 2 ^ s = R at hl hh
      generalize ((lo (2 ^ s * circleQ r / 2 ^ 22) : ℚ) : ℝ) = a at hl l0
      generalize ((hi (2 ^ s * circleQ r / 2 ^ 22) : ℚ) : ℝ) = b at hh
      have R0 := l0.trans_le hl
      have pos (y : ℝ) (hy : 0 < y) : 0 < ∑ i ∈ range (2 ^ d.1 - 1 + 1), y ^ i := sum_pos (fun _ _ => pow_pos hy _) (by simp)
      have := pos R R0; have := pos a l0; have := (R0.trans_le hh).le
      constructor <;> gcongr
    have next := step.near h (ratio_pos r) (ratio_lt r) (by positivity) hr (d := byMass (r.digitMasses s d.1 d.2)) fun j => by
      rw [masses, byMass_toReal _ listed.sum (by positivity)]; push_cast; rfl
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_add] at next
    rw [under_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact near_under r l _ xs _ _ _ rest next

/-- `E_lo`. -/
def low (r : Row) : PMF ℕ := under r (atop (PMF.pure 0) 1 (unif (Fin 2))) 1 r.digits
theorem near_low (r : Row) : Near (ratio r) (2 ^ 22 / r.cells) (low r) ((lowErr r).1 / 2 ^ 80) ((lowErr r).2 / 2 ^ 80) := by
  obtain ⟨bit, chain, -, -, size, -⟩ := rowOk r
  have first := bit.near (p := PMF.pure 0) (M := 1) (by simpa using near_zero (ratio_lt r)) (ratio_pos r) (ratio_lt r) one_pos
    (by rw [pow_one, ratio]; push_cast; rw [circle_cast]) (d := unif (Fin 2)) fun j => by fin_cases j <;> simp [unif]
  exact size ▸ near_under r _ 1 _ _ _ _ chain first
theorem coin_eq (r : Row) : r.coin = (low r).bind fun x => (byMass r.highMasses).map fun j => (x, j.val) := by
  change (unif (Fin 2)).bind (fun b => (r.above 1 r.digits).bind fun y => (byMass r.highMasses).bind fun j => PMF.pure (b.val + y, j.val)) = _
  simp only [low, under, atop, PMF.pure_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def, zero_add, one_mul]
  rfl

theorem cell_mem (r : Row) : (lo8 (circleQ r / (8 * r.cells)) : ℝ) ≤ Real.exp (-(r.circle / r.cells)) ∧
    Real.exp (-(r.circle / r.cells)) ≤ hi8 (circleQ r / (8 * r.cells)) := by
  obtain ⟨-, -, ⟨a0, a1, l0, -⟩, -⟩ := rowOk r
  have := encl8 a0 a1 l0
  push_cast at this
  rwa [circle_cast, show 8 * (r.circle / (8 * r.cells)) = r.circle / r.cells by ring] at this
theorem highMasses_eq (r : Row) : r.highMasses = fun j => (highData r).getD j.val 0 := by
  obtain ⟨-, -, ⟨-, -, -, h1⟩, -, -, -, listed, l0, -⟩ := rowOk r
  obtain ⟨hl, hh⟩ := cell_mem r
  have l0 : (0 : ℝ) < lo8 (circleQ r / (8 * r.cells)) := by exact_mod_cast l0
  have h1 : (hi8 (circleQ r / (8 * r.cells)) : ℝ) ≤ 1 := by exact_mod_cast h1
  refine listed.eq fun j => ?_
  have := (l0.trans_le (hl.trans hh)).le
  have := Real.exp_pos (-(r.circle / r.cells))
  split_ifs <;> push_cast <;> constructor <;> gcongr <;> linarith
theorem ratio_cell (r : Row) : ratio r ^ (2 ^ 22 / r.cells) = Real.exp (-(r.circle / r.cells)) := by
  rw [ratio_pow]; congr 2
  cases r <;> norm_num [Row.cells] <;> ring

theorem errQ_le (r : Row) : (errQ r : ℝ) ≤ bits r.tailBits := by
  have h : (131 / 100 : ℝ) ≤ 2 ^ (2 / 5 : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) (by positivity) (show 5 ≠ 0 by norm_num), ← Real.rpow_natCast (2 ^ (2 / 5 : ℝ)),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have step (n : ℕ) : (131 / 100 / 2 ^ n : ℝ) ≤ bits (n - 2 / 5) := by
    rw [bits, neg_sub, Real.rpow_sub (by norm_num), Real.rpow_natCast]; gcongr
  cases r
  · convert step 44 using 1 <;> norm_num [errQ, Row.tailBits]
  · convert step 42 using 1 <;> norm_num [errQ, Row.tailBits]
  · convert step 42 using 1 <;> norm_num [errQ, Row.tailBits]
  · have := MoulinCores.Threshold.bits_nat 43
    simp only [errQ, Row.tailBits]; push_cast at this ⊢; rw [this]

/-- The magnitudes above 0 of a discrete Gaussian, rounded down, leave a rest. -/
theorem floors_le {s : ℝ} (hs : s ≠ 0) (B n : ℕ) : ∑ m : Fin (n + 1) with m ≠ 0, ⌊2 ^ B * (2 * (gauss s 0 (m.val : ℤ)).toReal)⌋₊ ≤ 2 ^ B := by
  set S := univ.filter fun m : Fin (n + 1) => m ≠ 0
  have sym (x : ℤ) : gauss s 0 (-x) = gauss s 0 x := by
    rw [Gauss.gauss_apply hs, Gauss.gauss_apply hs]; simp [Gauss.rho]
  have dis : Disjoint (S.image fun m => (m.val : ℤ)) (S.image fun m => -(m.val : ℤ)) := disjoint_left.2 fun x a b => by
    obtain ⟨m, hm, rfl⟩ := mem_image.1 a
    obtain ⟨m', -, e⟩ := mem_image.1 b
    exact (mem_filter.1 hm).2 (Fin.ext (show m.val = 0 by omega))
  have le := (ENNReal.sum_le_tsum (f := gauss s 0) ((S.image fun m => (m.val : ℤ)) ∪ S.image fun m => -(m.val : ℤ))).trans_eq (gauss s 0).tsum_coe
  rw [sum_union dis, sum_image fun _ _ _ _ e => Fin.ext (by exact_mod_cast e), sum_image fun _ _ _ _ e => Fin.ext (by simpa using e)] at le
  simp only [sym] at le
  have le := ENNReal.toReal_mono ENNReal.one_ne_top le
  have fin : ∑ m ∈ S, gauss s 0 (m.val : ℤ) ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _
  rw [ENNReal.toReal_add fin fin, ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at le
  rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
  refine (sum_le_sum fun m _ => Nat.floor_le (by positivity)).trans ?_
  rw [← mul_sum, ← mul_sum]; push_cast
  exact mul_le_of_le_one_right (by positivity) (by linarith)

end Coin
open Coin

theorem totals : Totals := fun r => by
  have v2 : 0 < r.v₂ := by cases r <;> norm_num [Row.v₂]
  have v1 : 0 < r.v₁ := div_pos v2 (by norm_num)
  obtain ⟨-, -, -, size, -, -, listed, -⟩ := rowOk r
  refine ⟨sum_restAtZero _ _ (floors_le (Real.sqrt_pos.2 v1).ne' _ 15), sum_restAtZero _ _ (le_trans (sum_le_sum fun m _ => ?_)
    (floors_le (Real.sqrt_pos.2 v2).ne' 63 31)), by rw [highMasses_eq, listed.sum, size]⟩
  cases r <;> first | exact Nat.sub_le _ _ | exact le_rfl

theorem coinTail : CoinTail := fun r => by
  obtain ⟨-, -, -, -, -, whole, listed, tails⟩ := rowOk r
  have M0 : 0 < 2 ^ 22 / r.cells := Nat.pos_of_ne_zero fun e => by rw [e] at whole; omega
  refine ⟨fun E hE => ?_, fun y hy => ?_⟩
  · simp only [coin_eq, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hE
    obtain ⟨x, hx, j, -, rfl⟩ := hE
    exact ⟨(near_low r).1 x hx, Nat.lt_succ_iff.1 j.2⟩
  have e : r.coin.map r.total = atop (low r) (2 ^ 22 / r.cells) (byMass r.highMasses) := by
    simp only [coin_eq, atop, PMF.map_bind, PMF.map_comp]; rfl
  have e' : (r.coin.toOuterMeasure {E | y ≤ r.total E}).toReal = tail (r.coin.map r.total) y := by
    rw [tail, PMF.toOuterMeasure_map_apply]; rfl
  obtain ⟨hl, hh⟩ := cell_mem r
  rw [← ratio_cell] at hl hh
  have := (near_low r).top (c := (1 - lo8 (circleQ r / (8 * r.cells)) : ℚ)) (ratio_pos r) (ratio_lt r) M0
    ⟨by positivity, by positivity, Rat.cast_nonneg.2 tails.2.2.1, Rat.cast_nonneg.2 tails.2.2.2.1⟩ (by push_cast; linarith) (byMass r.highMasses)
    (fun a ha => by
      simpa only [Rat.cast_zero] using tails.fits (z := 0) (d := byMass r.highMasses) (fun j => by
        rw [highMasses_eq, byMass_toReal _ listed.sum (by positivity)]; push_cast; rfl) hl hh (by simp) (by simp) ha
        (pow_pos (pow_pos (ratio_pos r) _) _).le) hy
  rw [e', e, ← ratio_pow]
  refine le_trans (abs_le.2 ?_) (errQ_le r)
  push_cast at this
  constructor <;> linarith [this.1, this.2]

end MoulinTables
