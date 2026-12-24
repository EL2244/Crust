import Moulin.Proof.Chain.SetCell
import MoulinMajority.Proof.Reduction.Plan
open Common
noncomputable section
namespace MoulinMajority.Reduction.Cell
open Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Chain.Cell
open Classical Finset Shared.Games
open Shared.Gauss.Numbers (chance)

theorem pairOf_zero (x y : ZMod (2 ^ 14)) : pairOf 0 x y = (x, y) := by
  have hx := x.val_lt
  have hy := y.val_lt
  have lt : x.val + 2 ^ 21 * y.val < Moulin.P := by
    show _ < 16476570255361
    norm_num at hx hy ⊢
    omega
  simp only [pairOf, add_zero, ZMod.val_natCast_of_lt lt]
  refine Prod.ext ?_ ?_
  · show ((x.val + 2 ^ 21 * y.val : ℕ) : ZMod (2 ^ 14)) = x
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
    have : ((2 : ℕ) : ZMod (2 ^ 14)) ^ 21 = 0 := by decide
    rw [this, zero_mul, add_zero]
  · show (((x.val + 2 ^ 21 * y.val) / 2 ^ 21 : ℕ) : ZMod (2 ^ 14)) = y
    rw [show (x.val + 2 ^ 21 * y.val) / 2 ^ 21 = y.val by norm_num at hx ⊢; omega]
    exact ZMod.natCast_zmod_val y
theorem digits_zero (w : Vec 6 Fq) : digits w 0 0 = enc' 14 w := by
  refine pairs_injective (funext fun i => ?_)
  show pairs (unpack (pack (enc' 14 w) + 0) + 0) i = pairs (enc' 14 w) i
  rw [add_zero (unpack _), pairs_unpack, Pi.zero_apply]
  simp only [pairAt, pairOf_zero, pairs, enc_apply]
theorem chance_shift (E : Vec 6 Fq → Prop) (v : Vec 6 Fq) :
    chance (unif (Vec 6 Fq)) (fun w => E (w + v)) = chance (unif (Vec 6 Fq)) E := by
  rw [chance_share, chance_share]
  have h : #{w | E (w + v)} = #{w | E w} := Finset.card_equiv (Equiv.addRight v) (by simp)
  rw [h]
theorem cells : Cells := by
  intro r A mu W y
  refine (chance_shift (fun w => ∃ j, points r A mu (enc' 14 w) j = y) W).trans_le ?_
  simpa only [digits_zero] using Chain.Cell.cells r A mu 0 0 y
end MoulinMajority.Reduction.Cell
