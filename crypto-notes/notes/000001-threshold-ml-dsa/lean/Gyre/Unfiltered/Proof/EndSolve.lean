import Gyre.Unfiltered.Proof.Base1
open Common

noncomputable section
namespace Gyre.Unfiltered.Ending
open Classical Finset

theorem size_le_of_int {x : Fq} {e : ℤ} {B : ℕ} (hx : x = (e : Fq)) (he : e.natAbs ≤ B) : x.valMinAbs.natAbs ≤ B :=
  (ZMod.natAbs_min_of_le_div_two q _ _ (by simp [hx]) (ZMod.natAbs_valMinAbs_le x)).trans he

theorem size_add_le (x y : Fq) : (x + y).valMinAbs.natAbs ≤ x.valMinAbs.natAbs + y.valMinAbs.natAbs :=
  (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)

theorem infNorm_le_iff {n : ℕ} {v : Fin n → Fq} {B : ℕ} : infNorm v ≤ B ↔ ∀ i, (v i).valMinAbs.natAbs ≤ B := by
  simp [infNorm]

theorem near_of_int (r : Fq) (j : ℤ) (e : ℤ) (B : ℕ) (he : e.natAbs ≤ B)
    (h : 523776 * (j % 16) - r.val = e ∨ 523776 * (j % 16) - r.val = e - 8380417 ∨
      523776 * (j % 16) - r.val = e + 8380417) :
    ((523776 * ((j : ZMod 16)).val : Fq) - r).valMinAbs.natAbs ≤ B := by
  refine size_le_of_int (e := e) ?_ he
  have hj : (((j : ZMod 16).val : ℤ)) = j % 16 := ZMod.val_intCast j
  have hq : ((8380417 : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have h1 : (523776 * ((j : ZMod 16)).val : Fq) - r = ((523776 * (j % 16) - r.val : ℤ) : Fq) := by
    rw [← hj]; push_cast; simp
  rw [h1]
  rcases h with h | h | h <;> rw [h]
  · rw [Int.cast_sub, hq, sub_zero]
  · rw [Int.cast_add, hq, add_zero]

theorem useHint_near (h : Bool) (r : Fq) : ((523776 * (useHint h r).val : Fq) - r).valMinAbs.natAbs ≤ 523777 := by
  have hr : (r.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt r
  have hr0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
  have key : ∀ j : ℤ, (523776 * (j % 16) - r.val).natAbs ≤ 523777 ∨
      (523776 * (j % 16) - r.val + 8380417).natAbs ≤ 523777 ∨
      (523776 * (j % 16) - r.val - 8380417).natAbs ≤ 523777 →
      ((523776 * ((j : ZMod 16)).val : Fq) - r).valMinAbs.natAbs ≤ 523777 := by
    intro j hj
    rcases hj with hj | hj | hj
    · exact near_of_int r j _ _ hj (.inl rfl)
    · exact near_of_int r j _ _ hj (.inr (.inl (by ring)))
    · exact near_of_int r j _ _ hj (.inr (.inr (by ring)))
  have plus : ∀ j : ℤ, (j : ZMod 16) + 1 = ((j + 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
  have minus : ∀ j : ℤ, (j : ZMod 16) - 1 = ((j - 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
  (rewrite [useHint_fun]; beta_reduce; unfold modpm)
  simp only [plus, minus, q]
  split_ifs <;> apply key <;> simp only [Nat.cast_ofNat] at * <;> omega

theorem low_short (t : Fq) : (t - (high t * 2 ^ 13 : Fq)).valMinAbs.natAbs ≤ 4096 := by
  have hr0 : (0 : ℤ) ≤ t.val := Int.natCast_nonneg _
  have hh : (high t : ℤ) * 8192 = t.val - modpm t.val 8192 := by
    rewrite [high_form]; unfold modpm; split_ifs <;> omega
  refine size_le_of_int (e := modpm t.val 8192) ?_ (by unfold modpm; split_ifs <;> omega)
  have h2 : ((high t : ℤ) * 8192 : ℤ) = ((t.val - modpm t.val 8192 : ℤ) : Fq) := by rw [hh]
  push_cast at h2
  rw [ZMod.natCast_zmod_val] at h2
  rw [show (2 : Fq) ^ 13 = 8192 by norm_num, h2]; ring

theorem scale_sub {n : ℕ} (c : Fin 256 → Fq) (u v : Vec n Fq) : scale c (u - v) = scale c u - scale c v := by
  funext i
  simp only [scale, ringMul, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

end Gyre.Unfiltered.Ending

namespace Gyre.Unfiltered
open Gyre.Unfiltered.Ending

theorem solves : ScaleShort → Solves := by
  intro hs A t z h o c w1
  set t1 : Vec 6 Fq := fun i => (high (t i) * 2 ^ 13 : Fq) with ht1
  have h0 : infNorm (scale c (t - t1)) ≤ 49 * 4096 := hs 6 o (t - t1) 4096 (infNorm_le_iff.2 fun i => low_short (t i))
  refine infNorm_le_iff.2 fun k => ?_
  have e : ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t)) k =
      (523776 * (w1 k).val - (A.app z - scale c t1) k) + scale c (t - t1) k := by
    rw [scale_sub]; simp only [Pi.sub_apply]; ring
  rw [e]
  exact (size_add_le _ _).trans (add_le_add (useHint_near _ _) (infNorm_le_iff.1 h0 k))

end Gyre.Unfiltered
