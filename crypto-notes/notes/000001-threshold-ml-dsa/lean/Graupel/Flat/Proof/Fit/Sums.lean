import Graupel.Flat.Proof.Fit.Gate
import Graupel.Flat.Proof.Fit.Total
/-! # Flat Graupel: the shifts on w, on the gate key, on v and on z -/
noncomputable section
namespace Graupel.Flat.Shift
open Classical Finset Function Common
open Graupel.Proof Graupel.Proof.Actual Graupel.Proof.Two.Actual
open Graupel.Proof.Flood (two_le le_two two_small)
variable {E : Evaluator} {d : Dealt} {α : Streams} {j : Party} (k : Fin 7)
set_option maxRecDepth 100000

/-- The error of an entry of the gate key over P. -/
def slip : ℝ := P ^ 3 * (2 ^ (-120.5 : ℝ) + 2 ^ (-127.3 : ℝ) / 16)
theorem slip_le : 0 ≤ slip ∧ slip ≤ 2.3976 / 2 ^ 93 := by
  have a := two_le (x := -120.5) (-121) 1 2 1.41422 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := two_small (k := 127.3) 127 (by norm_num)
  refine ⟨by unfold slip; positivity, ?_⟩
  norm_num [slip] at a b ⊢; linarith
theorem over_P (z : ℤ) : (P ^ 3 : ℕ) * ((z : ℝ) / P4) = z / P := by push_cast; ring
variable (h : Sound E d.κ) (ok : E.passes (E.eval j d.κ.table α))
include h ok
theorem key_close (n : Fin 42) :
    Close (keyOf E (E.eval j d.κ.table α) k (whole d.κ) n) (gateEntry (d.clear α).1 k n / P) slip := by
  have := (holds_read (h.right.gate j α k ⟨n / 14, by omega⟩ ok) (by positivity) (by positivity) ⟨n % 14, by omega⟩).times
    (P ^ 3 : ℕ) (c := P ^ 3) (by norm_num)
  rw [show entryOf ⟨n / 14, by omega⟩ ⟨n % 14, by omega⟩ = n from Fin.ext (by simp only [entryOf]; omega),
    Int.cast_natCast, Int.cast_natCast, over_P, Nat.cast_pow] at this
  exact this
theorem near_key : Near .key (keyOf E (E.eval j d.κ.table α) k (whole d.κ)) (d.plainKey α k) := by
  refine near_each (c := slip) (b := 2 ^ (-74 : ℝ)) (fun n => ?_) ?_ (by norm_num [Masked.cap])
  · obtain ⟨w, hw⟩ := val_div P (gateEntry (d.clear α).1 k n)
    exact (key_close k h ok n).shift w hw
  · have a := le_two (x := -74) (-74) 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have b := slip_le.2
    norm_num [Masked.modulus] at a b ⊢; linarith
theorem near_w : Near .w (nonceOf E d.table (E.eval j d.κ.table α) k (whole d.κ)) (d.plainW α k) := by
  have one := (h.right.base j α.2).nonce α.1 k ok
  have two := within_append (n := 5 * 256) (within_shift (r' := fun i => ((wProduct d.table.wMatrix (gateKey (d.clear α).1 k) i).val : ℝ) / P)
    (within_matrix (a := 384) (s := 254) (fun i n => (d.table.wMatrix i n).valMinAbs)
      (within_of_each (s := 6.481) (key_close k h ok) (by norm_num)) (fun i n => ?_) (by norm_num)) fun i => ?_)
  · refine near_norm (b := 2 ^ (-49.3 : ℝ)) (Two.Up.Sums.within_add one two (by positivity) (by have := slip_le.1; positivity))
      (by have := slip_le.1; positivity) ?_ le_rfl
    have a := le_two (x := -49.3) (-50) 7 10 1.6245 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have b := two_small (k := 121.5) 121 (by norm_num)
    have c := slip_le.2
    norm_num [Masked.modulus, q] at a b c ⊢; linarith
  · rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast (d.table.wMatrix i n).natAbs_valMinAbs_le
  · obtain ⟨w, hw⟩ := val_div P (∑ n, (d.table.wMatrix i n).valMinAbs * gateEntry (d.clear α).1 k n)
    refine ⟨w, Eq.trans ?_ (hw.trans ?_)⟩
    · simp only [wProduct, gateKey, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]
    · simp only [Int.cast_sum, Int.cast_mul, sum_div, mul_div_assoc]
theorem near_value {c} (hc : GoodChallenge c) :
    Near .value (valueOf (whole d.κ) (E.value j d.κ.table (E.eval j d.κ.table α) k c)) (d.plainValue α k c) := by
  obtain ⟨v, J, e, sum, near, size⟩ := ((h.right.base j α.2).test α.1 k c 0 ok hc).1
  have room : 0 ≤ (2 : ℝ) ^ (-101.49 : ℝ) - 1 / Q := q6 ▸ Two.Up.Sums.room
  have small := within_each (within_red (u := e) (b := 2 ^ (-118.55 : ℝ) / 16)
    (by linarith [Two.Rows.le_wide e, wide_of (by positivity) size])) (by positivity) 0
  have all := (close_one near room).add small
  have zero := junk_misses (D := Bind.ones) (fun k h => if_neg (by omega)) J 0 (by decide)
  rw [ringElement, Bind.elt_ones, map_one, one_mul] at zero
  refine near_each (c := 2 ^ (-101.49 : ℝ) + 2 ^ (-122.55 : ℝ)) (b := 2 ^ (-55.14 : ℝ)) (fun _ => ?_)
    (Two.Flood.noises.2.2.1.trans_eq' (by norm_num [Masked.modulus])) (by norm_num [Masked.cap])
  have less : (2 : ℝ) ^ (-118.55 : ℝ) / 16 = 2 ^ (-122.55 : ℝ) := by
    rw [show (-122.55 : ℝ) = -118.55 - 4 by norm_num, Real.rpow_sub two_pos]; norm_num
  rw [Pi.zero_apply, add_zero, less] at all
  have value : valueOf (whole d.κ) (E.value j d.κ.table (E.eval j d.κ.table α) k c) 0 = v + coefficients (ringElement e) 0 := by
    refine (congrArg (coefficients · 0) sum).trans ?_
    simp only [map_add, Pi.add_apply, zero, add_zero, Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, coef_one,
      smul_eq_mul, mul_one]
  exact (value ▸ all).mono (by have : (0 : ℝ) ≤ 1 / Q := by positivity
                               linarith)
theorem near_z (same : d.table.toTable = d.κ.table) {c} (hc : GoodChallenge c) :
    Near .response (responseOf E d.table (E.eval j d.κ.table α) k (whole d.κ) c) (d.plainZ α k c) := by
  have one : Within (fun i : Fin (5 * 256) => coefficients (phase d.κ.ok (d.κ.table.ctResponse c)) (i.castLE (by decide)))
      (fun i => (scale c d.κ.s.1 i : ℤ) / q) ((49 * 42200 + 49 * 15 * √1280 / 2) / realQ) := (h.exact j α.2).row c hc
  have two := within_shift (r' := fun i => ((zProduct d.table.zMatrix (unlockKey (d.clear α).2 k) i).val : ℝ) / P4)
    (within_matrix (n := 5 * 256) (a := (P4 / 2 : ℕ)) (s := 1899)
      (fun i => signed (fun m e => (d.table.zMatrix i.divNat m e).valMinAbs) i.modNat) (h.right.unlock j α k ok)
      (fun i n => signed_le ..) (by norm_num)) fun i => ?_
  · have all := Two.Up.Sums.within_add one two (by unfold realQ; positivity) (by positivity)
    have e : responseOf E d.table (E.eval j d.κ.table α) k (whole d.κ) c = _ + _ := funext fun i => by
      simp only [responseOf, same, sum_ringMul]; rfl
    refine near_norm (b := 2 ^ (-42.1 : ℝ)) (e ▸ all) (by unfold realQ; positivity) ?_ le_rfl
    have a := le_two (x := -42.1) (-43) 9 10 1.866 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have b := two_le (x := -121.5) (-122) 1 2 1.41422 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c := Two.Flood.noises.2.2.2.1.trans (two_small (k := 114.8) 114 (by norm_num))
    rw [mul_div_assoc] at c
    generalize (49 * 42200 + 49 * 15 * √1280 / 2) / realQ = t at c ⊢
    norm_num [Masked.modulus, q] at a b c ⊢; linarith
  · obtain ⟨w, hw⟩ := val_div P4 (∑ n, signed (fun m e => (d.table.zMatrix i.divNat m e).valMinAbs) i.modNat n *
      unlockKey (d.clear α).2 k n)
    refine ⟨w, Eq.trans ?_ (hw.trans ?_)⟩
    · simp only [Int.cast_sum, Int.cast_mul, ← sum_ringMul, ZMod.coe_valMinAbs, zProduct]
    · simp only [Int.cast_sum, Int.cast_mul, sum_div, mul_div_assoc]; rfl
end Graupel.Flat.Shift
