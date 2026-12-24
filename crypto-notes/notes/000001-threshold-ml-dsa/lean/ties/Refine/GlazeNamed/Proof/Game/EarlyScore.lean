import Refine.GlazeNamed.Proof.Game.EarlyReveal
/-! # A lemma for Score: cells of a difference -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

open Function
variable {G : Game} {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {i : Party G.ρ}

theorem val_sub_sum {ι : Type} (ten) (S : Finset ι) (a : Pad 11) (f : ι → Pad 11) (t) :
    (((cellVal ten (a t) : ℤ) - ∑ j ∈ S, (cellVal ten (f j t) : ℤ)) % 2 ^ width ten).toNat =
      cellVal ten ((JointTest.trim ten a - ∑ j ∈ S, JointTest.trim ten (f j)) t) := by
  have v (z : ℤ) : (((z : ZMod (2 ^ 11)).val : ℕ) : ℤ) = z % 2048 := ZMod.val_intCast z
  rw [Pi.sub_apply, Finset.sum_apply]
  cases ten <;> simp only [cellVal, width, JointTest.trim, if_true, Bool.false_eq_true, if_false]
  · have := v ((a t).val - ∑ j ∈ S, ((f j t).val : ℤ))
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val] at this
    omega
  · have := v (2 * ((((a t).val / 2 : ℕ) : ℤ) - ∑ j ∈ S, (((f j t).val / 2 : ℕ) : ℤ)))
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_sum, Int.cast_natCast, Int.cast_ofNat] at this
    simp only [Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum, ← mul_sub]
    omega

end Refine.Glaze.Play
