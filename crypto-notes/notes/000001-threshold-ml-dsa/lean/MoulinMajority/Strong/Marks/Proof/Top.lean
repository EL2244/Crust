import Common.Hops.Proof.ToolsHold
import MoulinMajority.Strong.Marks.Proof.Wrap
import MoulinMajority.Strong.Marks.Proof.Split
import MoulinMajority.Strong.Proof.Top
import MoulinMajority.Strong.Proof.Hidden
import MoulinMajority.Strong.Proof.Ends
/-! # The bound at the ideal signer -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Marks
open Classical Finset Shared.Games MoulinMajority.Reduction Real
open Moulin.Proof.Box (Caps)
open Moulin.Proof.Chain (one eTable eTable_le psibar psibar_nonneg eCell steps_below)
open Common.Hop (tools)
open Common.Hop (chance_nonneg)
open MoulinMajority.Clean (psi_le outer_le)
set_option exponentiation.threshold 6000
variable (C : Caps)

theorem key_le {r a b x y Y : ℝ} (r0 : 0 ≤ r) (hr : r ≤ 1.001) (hY : 0 ≤ Y) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (h : x ≤ 1.04 * (2.5449 * ((1 + 1 / 2 ^ 180) * Y) + 1 / 2 ^ 290 + 1 / 2 ^ 246 + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134)
    (ha : a ≤ eTable + psibar 4096 ^ ((1 + (0 : ℕ)) / 4096 : ℝ) * x ^ (1 - 1 / 4096 : ℝ))
    (hb : b ≤ eTable + psibar 4096 ^ ((1 + (0 : ℕ)) / 4096 : ℝ) * y ^ (1 - 1 / 4096 : ℝ)) : r * (a + b) ≤ keyLoss Y y := by
  have Y0 : 0 ≤ (2.55 * Y) ^ (511 / 512 : ℝ) := rpow_nonneg (by positivity) _
  have z0 : 0 ≤ y ^ (4095 / 4096 : ℝ) := rpow_nonneg y0 _
  have k : (2.5449 * ((1 + 1 / 2 ^ 180) * Y) + 1 / 2 ^ 290 + 1 / 2 ^ 246 + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) ≤ (2.55 * Y) ^ (511 / 512 : ℝ) + 1 / 2 ^ 144 := by
    have : 2.5449 * ((1 + 1 / 2 ^ 180) * Y) + 1 / 2 ^ 290 + 1 / 2 ^ 246 + 1 / 2 ^ 4900 ≤ 2.55 * Y + 1 / 2 ^ 240 := by
      have t : (2.5449 * (1 + 1 / 2 ^ 180) : ℝ) ≤ 2.55 := by norm_num
      have t' : (1 / 2 ^ 290 + 1 / 2 ^ 246 + 1 / 2 ^ 4900 : ℝ) ≤ 1 / 2 ^ 240 := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right t hY]
    refine (rpow_le_rpow (by positivity) this (by norm_num)).trans
      ((rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)).trans (add_le_add le_rfl ?_))
    refine (rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (show (3 : ℕ) * ((5 : ℕ) : ℝ)⁻¹ ≤ 511 / 512 by norm_num)).trans_eq ?_
    rw [mul_comm, rpow_mul (by positivity), show (1 / 2 ^ 240 : ℝ) = (1 / 2 ^ 48) ^ 5 by norm_num, pow_rpow_inv_natCast (by positivity) (by norm_num),
      rpow_natCast]
    norm_num
  have a' := outer_le x0 (h.trans (add_le_add (mul_le_mul_of_nonneg_left k (by norm_num)) le_rfl)) (le_add_of_nonneg_left (by positivity))
  have a'' := ha.trans (add_le_add eTable_le (mul_le_mul psi_le a' (rpow_nonneg x0 _) (by norm_num)))
  rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num] at hb
  have b'' := hb.trans (add_le_add eTable_le (mul_le_mul_of_nonneg_right psi_le z0))
  refine (mul_le_mul_of_nonneg_left (add_le_add a'' b'') r0).trans ((mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_)
  have t : (1.001 : ℝ) * (2 * (1 / 2 ^ 1000) + 1.0001 * (1.024 * (1.04 * (1 / 2 ^ 144) + 1 / 2 ^ 134))) ≤ 1 / 2 ^ 133 := by norm_num
  unfold keyLoss
  generalize (1 / 2 ^ 1000 : ℝ) = u at *; generalize (1 / 2 ^ 144 : ℝ) = u' at *; generalize (1 / 2 ^ 134 : ℝ) = u'' at *
  generalize (1 / 2 ^ 133 : ℝ) = w at *
  nlinarith
/-- The bound for a caller with gains v and M messages, times a factor r for the steps above. -/
theorem ideal_le (hh : C.resharings = 0) (hb : C.blocks ≤ 2 ^ 67) (ho : C.opens ≤ 2 ^ 64)
    (B : Caller) (v : Gains) (M : ℕ) (hv : v.Bounds IdealSigner.Call.isOra B) (hM : Common.Sends IdealSigner.Call.isOra B M) {r e : ℝ}
    (r0 : 0 ≤ r) (hr : r ≤ 1.001) (he : ∀ j ≤ 9 * 2 ^ 64 * (M + 8), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 9 * 2 ^ 64 * (M + 12), ∀ ε ∈ [eCell, 2 * eCell], let E := v.freshE 1 j C.opens ε
      0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j C.opens ε ≤ √E) :
    r * (idealGame C).chance B ≤ ∑ κ ∈ range C.keys, keyLoss (KeyOnly.nma (forger C ((oneKey C κ).run B)) + e)
      (World.rom.msis65 (twin C ((oneKey C κ).run B))) := by
  refine (mul_le_mul_of_nonneg_left (splits C B) r0).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun κ _ => ?_
  obtain ⟨v1, s1⟩ := pass_one C κ hv hM
  generalize (oneKey C κ).run B = B at *
  have enter := enters C B; have left := leaves C B; have right := leaves_twice C B; have keep := wrap_keeps C Apart B
  obtain ⟨v2, s2⟩ := pass_free C (fun o : ℕ × Many => if o.1 = 0 then o.2 else ([], [])) v1 s1
  obtain ⟨v3, s3⟩ := keep _ _ v1 s1
  obtain ⟨v4, -⟩ := pass_free C OneKey.claim v3 s3
  have P (k n : ℕ) : 8 * (C.opens + k) * n ≤ 8 * (2 ^ 64 + k) * n := by gcongr
  have e0 : 0 ≤ e := (le_max_left ..).trans (he 0 (Nat.zero_le _))
  have n0 := KeyOnly.nma_nonneg (forger C B)
  have a := Spare.spares seeks Spare.rate C _ _ _ ho v2 s2 fun j hj => by
    obtain ⟨x, y, z⟩ := small (j + 1 * 0 + max 1 1 * (34 * (M + 2))) (by have := hj.trans (P ..); simp only [max_self]; omega) (2 * eCell) (by simp)
    exact ⟨x, y.trans (by norm_num), z⟩
  have b := (Spare.ends C B _ _ v2 s2).trans (add_le_add le_rfl (he (8 * (C.opens + 600) * (M + 2 + 2 + 2) + 1 * 0 + max 1 1 * (34 * (M + 2)))
    ((Nat.add_le_add_right (Nat.add_le_add_right (P ..) _) _).trans (by simp only [max_self]; omega))))
  have c : (1 + 1 / 2 ^ 180) * KeyOnly.nma (forger C B) + e ≤ (1 + 1 / 2 ^ 180) * (KeyOnly.nma (forger C B) + e) := by
    have k : (0 : ℝ) ≤ 1 / 2 ^ 180 := by positivity
    generalize (1 / 2 ^ 180 : ℝ) = u at *
    nlinarith [mul_nonneg k e0]
  have d := KeyOnly.core_num C hb ho _ _ v4 (left.trans (add_le_add (a.trans (add_le_add (mul_le_mul_of_nonneg_left (b.trans c) (by norm_num)) le_rfl))
    (clashing_le C ho _)))
    (small (34 * C.opens + 6 + 1 * 0 + max 1 1 * (8 * (C.opens + 8) * (M + 2 + 2)) + max 1 1 * (34 * (M + 2)))
      ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (P ..)) _) _).trans (by simp only [max_self]; omega)) eCell (by simp))
  have down (B) : (IdealSigner.idealGame (one C)).chance B ≤ eTable + psibar 4096 ^ ((1 + (0 : ℕ)) / 4096 : ℝ) *
      (Reduction.core C .real false).chance ((Reduction.keyFree C).run B) ^ (1 - 1 / 4096 : ℝ) := by
    refine ((tests tools C B).trans (hh ▸ moves_step tools C B 4096 (by norm_num) (by norm_num))).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (chance_nonneg _ _) (plants tools C B) (by norm_num)) (rpow_nonneg (psibar_nonneg _) _)
  refine (mul_le_mul_of_nonneg_left enter r0).trans (key_le r0 hr (add_nonneg n0 e0) (chance_nonneg _ _) ((chance_nonneg _ _).trans right) d
    (down _) ((down _).trans (add_le_add le_rfl ?_)))
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (chance_nonneg _ _) right (by norm_num)) (rpow_nonneg (psibar_nonneg _) _)
end MoulinMajority.Strong.Marks
