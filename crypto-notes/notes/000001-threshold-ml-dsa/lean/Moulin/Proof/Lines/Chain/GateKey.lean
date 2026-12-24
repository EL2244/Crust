import Common.Tools.Challenge
import Moulin.Proof.Lines.Chain.GateInst
import Moulin.Proof.Window.GateNumRI
open Common
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Test
open Classical Finset Shared.Games
open Shared.Gauss (Chal times conj)
open Moulin.Proof.Window

theorem auto_zero (c : Chal) : times c (conj c) 0 = ∑ k, c k ^ 2 := by
  have h := sq_times c (fun k => if k = 0 then 1 else 0)
  have e : times c (fun k => if k = 0 then 1 else 0) = c := by
    funext k
    simp [times]
  have e' : times (fun k : Fin 256 => if k = 0 then (1 : ℤ) else 0) (conj fun k => if k = 0 then 1 else 0) =
      fun k => if k = 0 then 1 else 0 := by
    have : (conj fun k : Fin 256 => if k = 0 then (1 : ℤ) else 0) = fun k => if k = 0 then 1 else 0 := by
      funext k
      by_cases hk : k = 0 <;> simp [conj, hk]
    rw [this]
    funext k
    simp [times]
  rw [e, e'] at h
  simpa using h.symm

theorem auto_ball (o : Out) : times (sampleInBall o) (conj (sampleInBall o)) 0 ≤ 49 := by
  rw [auto_zero]
  refine le_trans (sum_le_sum fun k _ => ?_) (sampleInBall_sum o)
  rcases sampleInBall_trit o k with h | h | h <;> simp [h]

theorem gram_eq (r : Row) (m : ℕ) (h0 : r.sc1 ≠ 0) (h : r.sc2 = m * r.sc1) (s : Pair) (k : Fin 256) :
    gram r s k = r.sc1 ^ 2 * gram' r s k := by
  have e : gram r s k = r.sc1 ^ 2 * (∑ j, times (part s.1 j) (conj (part s.1 j)) k +
      m ^ 2 * ∑ j, times (part s.2 j) (conj (part s.2 j)) k) := by
    simp only [gram, paired, h]
    push_cast
    ring
  rw [gram', e, Int.mul_ediv_cancel_left _ (by positivity)]

theorem shift_le (r : Row) (m : ℕ) (h0 : r.sc1 ≠ 0) (h : r.sc2 = m * r.sc1) {s : Pair} (hs : Passes r s) {c : Chal}
    (hc : Chain.Picked c) : ((∑ k, (kappa r k * cs c s k) ^ 2 : ℤ) : ℝ) ≤
      4 * (49 * ((r.sc1 : ℝ) ^ 2 * r.cap0) + 2 * √(1250 * ((r.sc1 : ℝ) ^ 4 * r.cap1))) := by
  have z0 : 0 ≤ times c (conj c) 0 := by
    rw [auto_zero]
    exact sum_nonneg fun k _ => sq_nonneg _
  have z49 : times c (conj c) 0 ≤ 49 := by
    obtain ⟨o, e⟩ := hc.1
    rw [e]
    exact auto_ball o
  have hf : sides (times c (conj c) · ^ 2) ≤ 1250 := hc.2
  rw [energy]
  generalize times c (conj c) = a at z0 z49 hf ⊢
  have a0 : (0 : ℝ) ≤ a 0 := by exact_mod_cast z0
  have a49 : (a 0 : ℝ) ≤ 49 := by exact_mod_cast z49
  have g0 : (gram r s 0 : ℝ) ≤ (r.sc1 : ℝ) ^ 2 * r.cap0 := by
    rw [gram_eq r m h0 h]
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs.1) (by positivity)
  have cs' := Real.sum_mul_le_sqrt_mul_sqrt (univ.filter fun k : Fin 256 => 1 ≤ k.val ∧ k.val ≤ 127)
    (fun k => (a k : ℝ)) fun k => (gram r s k : ℝ)
  have sa : ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, (a k : ℝ) ^ 2 ≤ 1250 := by
    unfold sides at hf
    exact_mod_cast hf
  have sg : ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, (gram r s k : ℝ) ^ 2 ≤ (r.sc1 : ℝ) ^ 4 * r.cap1 := by
    have : sides (gram' r s · ^ 2) ≤ r.cap1 := hs.2
    unfold sides at this
    have this' : ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, (gram' r s k : ℝ) ^ 2 ≤ r.cap1 := by exact_mod_cast this
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this' (by positivity))
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [gram_eq r m h0 h]
    push_cast
    ring
  have side : ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, (a k : ℝ) * gram r s k ≤
      √(1250 * ((r.sc1 : ℝ) ^ 4 * r.cap1)) := by
    rw [Real.sqrt_mul (by norm_num)]
    exact cs'.trans (mul_le_mul (Real.sqrt_le_sqrt sa) (Real.sqrt_le_sqrt sg) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have first : (a 0 : ℝ) * gram r s 0 ≤ 49 * ((r.sc1 : ℝ) ^ 2 * r.cap0) :=
    (mul_le_mul_of_nonneg_left g0 a0).trans (mul_le_mul_of_nonneg_right a49 (by positivity))
  rw [sides]
  push_cast
  linarith

theorem keyB (r : Row) (m : ℕ) (h0 : r.sc1 ≠ 0) (h : r.sc2 = m * r.sc1) {s : Pair} (hs : Passes r s) (c : Chal) {b cb r0 : ℝ}
    (hb : 4 * (49 * ((r.sc1 : ℝ) ^ 2 * r.cap0) + 2 * √(1250 * ((r.sc1 : ℝ) ^ 4 * r.cap1))) ≤ b ^ 2 * Kit.src.variance) :
    KeyB (par r c s) (cst b cb r0) := by
  intro key hk _ u hu
  obtain rfl : key = shifted c s := (PMF.mem_support_pure_iff _ _).1 hk
  have := (shift_le r m h0 h hs hu).trans hb
  rw [cs_eq]
  push_cast at this ⊢
  exact this

theorem bound32 : 4 * (49 * (((5 : ℕ) : ℝ) ^ 2 * (181888 : ℕ)) + 2 * √(1250 * (((5 : ℕ) : ℝ) ^ 4 * (3184000000 : ℕ)))) ≤
    NumA.bS64 ^ 2 * 472433829120 := by
  have hs : √(1250 * (((5 : ℕ) : ℝ) ^ 4 * (3184000000 : ℕ))) ≤ 49874843358150009 / 10 ^ 9 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine le_trans (by gcongr) (?_ : 4 * (49 * (((5 : ℕ) : ℝ) ^ 2 * (181888 : ℕ)) + 2 * (49874843358150009 / 10 ^ 9)) ≤ _)
  unfold NumA.bS64; norm_num

theorem bound128 : 4 * (49 * (((6 : ℕ) : ℝ) ^ 2 * (181888 : ℕ)) + 2 * √(1250 * (((6 : ℕ) : ℝ) ^ 4 * (3184000000 : ℕ)))) ≤
    NumA.bS128 ^ 2 * 472433829120 := by
  have hs : √(1250 * (((6 : ℕ) : ℝ) ^ 4 * (3184000000 : ℕ))) ≤ 71819774435736012 / 10 ^ 9 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine le_trans (by gcongr) (?_ : 4 * (49 * (((6 : ℕ) : ℝ) ^ 2 * (181888 : ℕ)) + 2 * (71819774435736012 / 10 ^ 9)) ≤ _)
  unfold NumA.bS128; norm_num

theorem scale_coord (o : Out) {n : ℕ} (v : Vec n ℤ) (hv : ∀ i, |v i| ≤ 4) (i : Fin (n * 256)) :
    |scale (sampleInBall o) v i| ≤ 196 := by
  have hc (m : Fin 256) : |sampleInBall o m| ≤ 1 := by
    rcases sampleInBall_trit o m with h | h | h <;> simp [h]
  unfold scale ringMul
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have step (e : Fin 256) : |(if e ≤ i.modNat then sampleInBall o (i.modNat - e) else -sampleInBall o (i.modNat - e)) *
      v (finProdFinEquiv (i.divNat, e))| ≤ 4 * |sampleInBall o (i.modNat - e)| := by
    rw [abs_mul, mul_comm]
    refine mul_le_mul (hv _) ?_ (abs_nonneg _) (by norm_num)
    split_ifs <;> simp
  refine (sum_le_sum fun e _ => step e).trans ?_
  rw [← mul_sum, show (196 : ℤ) = 4 * 49 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [show ∑ e : Fin 256, |sampleInBall o (i.modNat - e)| = ∑ m : Fin 256, |sampleInBall o m| from
    Equiv.sum_comp (Equiv.subLeft i.modNat) fun m => |sampleInBall o m|]
  exact sampleInBall_sum o

theorem range_coord {n : ℕ} {v : Vec n ℤ} (h : size v ≤ 4) (i : Fin (n * 256)) : |v i| ≤ 4 := by
  have : (v i).natAbs ≤ size v := Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ i)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this.trans h

end Moulin.Proof.Lines.Test
