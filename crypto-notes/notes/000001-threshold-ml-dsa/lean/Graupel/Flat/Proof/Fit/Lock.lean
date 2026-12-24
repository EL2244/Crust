import Graupel.Flat.Proof.Fit.Core
import Graupel.Flat.Proof.Fit.Gate
import Graupel.Flat.Proof.Fit.Total
/-! # Flat Graupel: the shift on the lock -/
noncomputable section
namespace Graupel.Flat.Shift
open Classical Finset Function Common
open Graupel.Proof Graupel.Proof.Actual Graupel.Proof.Two.Actual
open Graupel.Proof.Flood (two_le le_two two_small)
variable {E : Evaluator} {d : Dealt} {α : Streams} {j : Party} (k : Fin 7)
set_option maxRecDepth 100000

/-- The product of a line of the last stream with a secret, over the integers. -/
def dot (a : LockRow ZP) (g : LockSecret) (i : Fin 256) : ℤ := ∑ n, signed (fun c e => (a c e).valMinAbs) i n * g n
theorem dot_cast (a g i) : (dot a g i : ZP) = lockDot a (fun n => (g n : ZP)) i := by
  simp only [dot, Int.cast_sum, Int.cast_mul, ← sum_ringMul, ZMod.coe_valMinAbs, lockDot]
def dotMap (v : Vec 4 ZP) (i : Fin 256) : LockRow ZP →ₗ[ZP] ZP where
  toFun a := lockDot a v i
  map_add' a b := by
    simp only [lockDot, ringMul, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => sum_congr rfl fun e _ => by split_ifs <;> ring
  map_smul' t a := by
    simp only [lockDot, ringMul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun c _ => sum_congr rfl fun e _ => by split_ifs <;> ring
/-- The entry n of the last stream on the line of the place π, against the secret g. -/
def line (X : LastStream) (g : LockSecret) (π : Fin 1408) (n : Fin 43) : ℤ := dot (X ⟨π / 256, by omega⟩ n) g ⟨π % 256, by omega⟩
theorem lastTerm_eq (X : LastStream) (g : LockSecret) (r : ℤ) {gk : GateKey} (z : Fin 42 → ℤ) (hz : ∀ n, gk n = z n) (π : Fin 1408) :
    ∃ w : ℤ, lastTerm X g r gk (π.castLE (by decide)) = (r * line X g π 0 + ∑ n, z n * line X g π n.succ : ℤ) / P + w := by
  obtain ⟨w, hw⟩ := val_div P (r * line X g π 0 + ∑ n, z n * line X g π n.succ)
  refine ⟨w, Eq.trans ?_ hw⟩
  rw [lastTerm, dif_pos (by have := π.2; simp only [Fin.val_castLE]; omega)]
  refine congrArg (fun y : ZP => (y.val : ℝ) / P) ?_
  refine (show _ = dotMap (fun n => (g n : ZP)) _ _ from rfl).trans ?_
  simp only [map_add, map_sum, map_smul, smul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_mul, line, dot_cast, hz]
  rfl
theorem lastOf_close (X : LastStream) (π n) {v : Vec 4 ZQ} {g : LockSecret} {t δ : ℝ} (h : ∀ i, Close (v i) (g i * t) δ) :
    Close (lastOf X π n v) (line X g π n * t) (1024 * (384 * δ)) := by
  have := Close.sum univ fun i _ => (h i).times _ (signed_le (X ⟨π / 256, by omega⟩ n) ⟨π % 256, by omega⟩ i)
  convert this using 1
  · exact sum_ringMul ..
  · simp only [line, dot, Int.cast_sum, Int.cast_mul, sum_mul, mul_assoc]
  · norm_num
theorem sum_entries (f : Fin 42 → ℝ) : ∑ c, ∑ l, f (entryOf c l) = ∑ n, f n :=
  (Fintype.sum_prod_type' fun c l => f (entryOf c l)).symm.trans (Fintype.sum_equiv (finProdFinEquiv (m := 3) (n := 14)) _ _
    fun x => congrArg f (Fin.ext (by simp only [entryOf, finProdFinEquiv_apply_val]; omega)))
theorem inv_le : 1 / realQ ≤ 1 / 2 ^ 166 := by norm_num [realQ]

theorem switch_below (H) (κ : Keys) (k ct) : (setup H 0 0 ∅).switch κ.below.table k ct = κ.table.timesLockSecret k ct := rfl
theorem phase_below (H) (κ : Keys) (ct) : Up.Setup.phase (setup H 0 0 ∅) κ.below ct = phase κ.ok ct := rfl
theorem switched_near {κ : Keys} (h : Sound E κ) (j x) (ct : (setup (E.build j x) 0 0 ∅).Ct) :
    Within (coefficients (phase κ.ok (κ.table.timesLockSecret 4 ct) - ringElement (lockInRows (κ.g 4)) * phase κ.ok ct)) 0
      (2 ^ (-110.09 : ℝ)) := by
  have two := (h.exact j x).switch 4 ct
  rw [inRows_eq, phase_below, phase_below, switch_below] at two
  exact two

variable (h : Sound E d.κ) (ok : E.passes (E.eval j d.κ.table α))
include h ok
theorem window_close {r : Report} (formed : r.Formed) (c l i) :
    Close (windowColumns l (coefficients (phase d.κ.ok (E.switch j d.κ.table 4
      (minusKey (E.ctGate (E.eval j d.κ.table α) k c) r c)))) i)
      (d.κ.g 4 i * ((gateEntry (d.clear α).1 k (entryOf c l) - (r (entryOf c l)).val : ℤ) / P)) (1 / 2 ^ 90) := by
  have lanes := (h.exact j α.2).lanes 4
  have one := h.right.product j α k c r ok formed
  have two := switched_near h j α.2 (minusKey (E.ctGate (E.eval j d.κ.table α) k c) r c)
  have both := Two.Up.Sums.within_add one two (by positivity) (by positivity)
  have sub (x y z : RQ) : coefficients (x - y) + coefficients (y - z) = coefficients (x - z) := by
    rw [← map_add, sub_add_sub_cancel]
  have less (ct : Ciphertext) : phase d.κ.ok (minusKey ct r c) = (P ^ 3 : ℕ) * phase d.κ.ok ct -
      ∑ l, ((2 * Q * (r (entryOf c l)).val + P) / (2 * P) : ℕ) * window l := by
    simp only [phase, minusKey, Nat.cast_pow]; ring
  have near : Within (coefficients (phase d.κ.ok (E.switch j d.κ.table 4 (minusKey (E.ctGate (E.eval j d.κ.table α) k c) r c)) -
      ringElement (lockInRows (d.κ.g 4)) * phase d.κ.ok (minusKey (E.ctGate (E.eval j d.κ.table α) k c) r c))) 0
      (2 ^ (-107 : ℝ) + 2 ^ (-110.09 : ℝ)) := by
    rw [← sub _ (phase d.κ.ok (d.κ.table.timesLockSecret 4 (minusKey (E.ctGate (E.eval j d.κ.table α) k c) r c))), ← add_zero 0]
    exact both
  rw [less (E.ctGate ..)] at near
  have all := holds_window (h.right.gate j α k c ok) (by positivity) (by positivity) lanes.1 lanes.2.1 lanes.2.2 (P ^ 3) _
    (fun l => rounded P (r (entryOf c l)).val (by decide)) (by unfold realQ; positivity) (by positivity) near l i
  refine (all.shift 0 ?_).mono ?_
  · rw [Int.cast_zero, add_zero]
    refine congrArg₂ HMul.hMul rfl ?_
    unfold Dealt.clear
    push_cast; ring
  · have a := two_small (k := 120.5) 120 (by norm_num)
    have b := two_small (k := 127.3) 127 (by norm_num)
    have c := two_small (k := 107) 107 (by norm_num)
    have e := two_small (k := 110.09) 110 (by norm_num)
    have f := inv_le
    generalize 1 / realQ = t at f ⊢
    norm_num at a b c e f ⊢; linarith
theorem signs_close (size π : ℕ) : Close (∑ m ∈ range (lockBits size), signWeight size m *
    signOf E (E.eval j d.κ.table α) k (whole d.κ) (lockBits size * π + m)) (signCode size (unlockKey (d.clear α).2 k) π)
    (4 * (P4 * (1 / 2 ^ 121))) := by
  have one (n : ℕ) : Close (signOf E (E.eval j d.κ.table α) k (whole d.κ) n)
      ((if h : n < 11 * 256 then unlockKey (d.clear α).2 k ⟨n, h⟩ else 1 : ℤ) / P4) (1 / 2 ^ 121) := by
    unfold signOf; split_ifs with hn
    · exact (within_each (h.right.unlock j α k ok) (by positivity) _).mono (two_small (k := 121.5) 121 (by norm_num))
    · have := (rounded P4 1 (by norm_num)).mono (inv_le.trans (show _ ≤ 1 / 2 ^ 121 by norm_num))
      rw [mul_one, Nat.cast_one] at this
      rw [Int.cast_one]
      exact this
  have := Close.sum (range (lockBits size)) fun m _ => (one (lockBits size * π + m)).times (signWeight size m) (c := P4)
    (by rw [Int.cast_natCast, Nat.abs_cast, Nat.cast_le]; exact Nat.div_le_self ..)
  simp only [Int.cast_natCast, ← mul_div_assoc] at this
  refine Close.mono this ?_
  rw [card_range, ← mul_div_assoc, ← mul_div_assoc]
  have : (lockBits size : ℝ) ≤ 4 := by unfold lockBits; split_ifs <;> norm_num
  gcongr
theorem base_close {c} (hc : GoodChallenge c) (B : Fin 4 → LockMatrix) (X : LastStream) (v') (π : Fin 1408) :
    let b := E.eval j d.κ.table α
    Close (∑ m : Fin 4, P ^ m.val * lockProduct (B m) (lockColumns (coefficients (phase d.κ.ok
        (E.switch j d.κ.table m.castSucc (minusValue (E.value j d.κ.table b k c) v'))))) (π.castLE (by decide)) +
      lastOf X π 0 (lockColumns (coefficients (phase d.κ.ok (E.switch j d.κ.table 4 (E.reject j d.κ.table b k (rangeOf v')))))))
      (Lock.mask (Fin.snoc B 0) d.κ.g ((d.armed α k c).delta v') 0 (π.castLE (by decide)) +
        (d.armed α k c).rejected v' * line X (d.κ.g 4) π 0 / P) (2 ^ (-43.63 : ℝ) / 2 ^ 11) := by
  intro b
  have x := h.exact j α.2
  obtain ⟨cl, cb⟩ := x.const α.1 k c j ok hc
  have cd := Two.Up.Sums.const_gap cl Two.Up.Sums.room v'
  have base := lock_core x (u := (d.armed α k c).delta v') (w := (d.armed α k c).rejected v')
    (by rw [Lock.Picked.delta, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; exact cd)
    (by rw [Lock.Picked.rejected, Int.cast_ite, Int.cast_zero, Int.cast_one]; exact cb (rangeOf v')) j
    (fun i => x.near α.1 k c v' j i ok hc) (Fin.snoc B fun _ => X ⟨π / 256, by omega⟩ 0) (π.castLE (by decide))
  have last (Y : LockMatrix) : (Fin.snoc B Y : Fin 5 → LockMatrix) 4 = Y := rfl
  have tie : Lock.product (fun _ => X ⟨π / 256, by omega⟩ 0) (d.κ.g 4) (π.castLE (by decide)) = line X (d.κ.g 4) π 0 :=
    sum_ringMul (S := ℤ) ..
  simp only [Fin.snoc_castSucc, last] at base
  refine base.shift 0 ?_
  simp only [Lock.mask, Fin.snoc_castSucc, last, ← tie, Int.cast_zero, zero_mul, zero_div, add_zero]
  rfl
theorem near_lock (same : d.table.toTable = d.κ.table) (size : ℕ) {c} (hc : GoodChallenge c) (B : (Fin 4 → LockMatrix) × LastStream)
    {r : Report} (formed : r.Formed) (v') : Near .lock (lockOf E (E.eval j d.κ.table α) k (whole d.κ) size B.1 B.2
      (E.products d.table (E.eval j d.κ.table α) k j c r v')) (d.plainLock α k size B c r v') := by
  refine near_each (c := 2 ^ (-43.63 : ℝ) / 2 ^ 11 + 3 * (14 * (1024 * (384 * (1 / 2 ^ 90)))) + 4 * (P4 * (1 / 2 ^ 121)))
    (b := 2 ^ (-43.62 : ℝ)) (fun π : Fin 1408 => ?_) ?_ (by norm_num [Masked.cap])
  swap
  · have a := two_le (x := -43.63) (-44) 37 100 1.2924 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have b := le_two (x := -43.62) (-44) 19 50 1.3013 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [Masked.modulus] at a b ⊢; linarith
  have tests := Close.sum univ fun c _ => Close.sum univ fun l _ =>
    lastOf_close B.2 π (entryOf c l).succ (window_close k h ok formed c l)
  rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, Nat.cast_ofNat (n := 3), Nat.cast_ofNat (n := 14), sum_entries fun n =>
    line B.2 (d.κ.g 4) π n.succ * ((gateEntry (d.clear α).1 k n - (r n).val : ℤ) / P)] at tests
  obtain ⟨w, hw⟩ := lastTerm_eq B.2 (d.κ.g 4) ((d.armed α k c).rejected v') (gk := gateKey (d.clear α).1 k - r.key)
    (fun n => gateEntry (d.clear α).1 k n - (r n).val) (fun n => by simp [gateKey, Report.key]) π
  have all := ((base_close k h ok hc B.1 B.2 v' π).add tests).add (signs_close k h ok size π)
  generalize E.eval j d.κ.table α = b at all ⊢
  have low (m : Fin 4) : E.products d.table b k j c r v' (m.castLE (by decide)) =
      E.switch j d.κ.table m.castSucc (minusValue (E.value j d.κ.table b k c) v') := by rw [← same]; fin_cases m <;> rfl
  have mid : E.products d.table b k j c r v' 4 = E.switch j d.κ.table 4 (E.reject j d.κ.table b k (rangeOf v')) := by
    rw [← same]; rfl
  have high (g : Fin 3) : E.products d.table b k j c r v' (g.natAdd 5) =
      E.switch j d.κ.table 4 (minusKey (E.ctGate b k g) r g) := by rw [← same]; fin_cases g <;> rfl
  unfold lockOf
  simp only [low, mid, high]
  refine all.shift w ?_
  rw [Dealt.plainLock, hw]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, add_div, sum_div, mul_comm (line B.2 (d.κ.g 4) π _ : ℝ)]
  ring_nf
end Graupel.Flat.Shift
