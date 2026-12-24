import Moulin.Proof.Correct
/-! # The hypotheses of correctness can be met, and two of its bounds cannot be raised -/
noncomputable section
namespace Moulin.Correct.Witness
open Common Finset

/-- The four scales of the two parameter rows meet the form of `P`. -/
def Scales : Prop := ∀ x ∈ [(5, 196608), (20, 49152), (6, 163840), (24, 40960)], P = 2 * x.1 * q * x.2 + 1
/-- For each hash, matrix and message, the key 0 with the response 0 meets the three bounds, and the signature verifies.
This run is degenerate. It shows only that the hypotheses agree with each other. -/
def Zero : Prop := ∀ H a msg, Accepted H (.of a (image a.2 0)) msg (signature H (.of a (image a.2 0)) msg 0 0)
/-- The same run as an honest attempt of two parties, with one row, any MAC keys and any split of the MAC shares: the
summed digits give the high bits 0, and the covers cancel. -/
def Pair : Prop := ∀ (a : Rho × Mat) c (K : Keys Unit) (C : Shares fun _ : Unit => Unit),
  let S : Fin 2 → Shares fun _ : Unit => Unit := ![total (0 : Unit → Unit → Fp) K - C, C]
  bucket (unpack (∑ _i : Fin 2, pack (phase (a.2.app 0 + 0)))) = 0 ∧
  reduce (∑ i, (embed (0 + scale c 0) + (S i).cover (∑ i, (S i).masked fun _ => ⟨1, 0⟩))) = 0
/-- Control: 129 packed vectors can carry into the next digit. -/
def Carry : Prop := ∃ v : Fin 129 → Digits, unpack (∑ i, pack (v i)) ≠ ∑ i, v i
/-- Control: at a distance of `2 γ₂ + 1` from the centre of the high bits 0, neither hint gives 0. -/
def TooFar : Prop := ∀ h, useHint h 523777 ≠ 0

theorem scales : Scales := by unfold Scales P q; decide
theorem tooFar : TooFar := fun h => by cases h <;> decide +kernel
theorem zero : Zero := fun H a msg => by
  have h0 : low (0 : Vec 6 Fq) = 0 := funext fun i => by simp [low_form, modpm]
  have hr (c) : recomputed (.of a (image a.2 0)) c 0 = 0 := by
    simp only [recomputed, PK.of, power2Round, image_zero, h0, modq_zero, app_zero, sub_zero, scale_zero]
  refine verifies' H _ msg 0 0 ?_ (fun k => ⟨0, by norm_num, by rw [hr]; simp⟩) ?_
  · rw [show centred (0 : Vec 5 Fq) = 0 from funext fun _ => ZMod.valMinAbs_zero _, size_zero]; norm_num
  · have : (signature H (.of a (image a.2 0)) msg 0 0).h = fun _ => false := by
      funext k
      have sh : (signature H (.of a (image a.2 0)) msg 0 0).h =
          hintsFor (.of a (image a.2 0)) (challenge H (.of a (image a.2 0)) msg 0) 0 0 := by simp only [signature]
      rw [sh, ← Bool.not_eq_true, hintsFor_iff, hr, not_not]
      show useHint false 0 = 0
      decide +kernel
    rw [this, weight]; simp
theorem pair : Pair := fun a c K C => by
  intro S
  constructor
  · have p : phase 0 = 0 := funext fun i => by simp [phase, q]
    rw [unpacks _ _ (by simp), app_zero, add_zero, p, sum_const_zero]
    funext k; show (((0 + 512 : ZMod (2 ^ 14)).val / 1024 : ℕ) : ZMod 16) = 0
    decide +kernel
  · have hS : ∑ i, S i = total (0 : Unit → Unit → Fp) K := by simp only [S, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel]
    have e (ρ : Unit) : (⟨1, 0⟩ : Claim Unit).error ((0 : Unit → Unit → Fp) ρ) = 0 := by simp [Claim.error]
    rw [sum_add_distrib, cover_sum, masked_sum, hS, Cover.cover_total, Cover.masked_total]
    simp only [e, mul_zero, sum_const_zero, zero_sub, add_neg_cancel, Cover.cover_zero, add_zero, scale_zero]
    rw [reduces _ _ (by simp), sum_const_zero]
theorem carry : Carry := by
  refine ⟨fun _ k => if k.val = 0 then 16383 else 0, fun h => ?_⟩
  have h1 := congrFun h ⟨1, by norm_num⟩
  have e : (∑ _i : Fin 129, pack fun k => if k.val = 0 then 16383 else 0) ⟨0, by norm_num⟩ = ((2113407 : ℕ) : Fp) := by
    have v : (16383 : ZMod (2 ^ 14)).val = 16383 := by decide +kernel
    simp only [Finset.sum_apply, pack, mul_zero, if_true, v, zero_add, one_ne_zero, if_false, ZMod.val_zero, Nat.cast_zero,
      add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  simp only [unpack, Nat.reduceDiv, Nat.reduceMod, one_ne_zero, if_false, e, Finset.sum_apply, sum_const_zero] at h1
  rw [ZMod.val_natCast_of_lt (by unfold P; norm_num)] at h1
  revert h1; decide +kernel
end Moulin.Correct.Witness
