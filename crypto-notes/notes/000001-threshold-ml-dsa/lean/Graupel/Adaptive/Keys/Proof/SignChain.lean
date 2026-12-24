import Graupel.Adaptive.Keys.Proof.SignCount
import Graupel.Adaptive.Keys.Proof.SignLabel
import Graupel.Adaptive.Whole.Proof.SignChain
open Common.Hop
/-! # After influenced keys: the hops below the ideal signer, joined -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Real Common Graupel.Falls Graupel.Proof
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (eCell eTau eName eSmooth eApart)

set_option exponentiation.threshold 6000 in
/-- The small terms of the four hops and of the rows add up. -/
theorem summed {n : ℕ} {a b c d e f g t x y r : ℝ} (h : a ≤ splitFactor * (b + (t + proved.eK)))
    (h12 : b ≤ c + ((n + Sign.own caps) * caps.blocks * (2 * eTau + eName) + x))
    (h8 : c ≤ d + (eSmooth + eApart + (n + Sign.own caps) * caps.tries * eCell))
    (h9 : d ≤ e + (2 * ((128 * n + 6 + caps.tries) * caps.tries * Lock.mass) + y)) (h10 : e ≤ f + (n / 2 ^ 256 + n / 2 ^ 960)) (h13 : f ≤ r)
    (hg : g = x) : a ≤ splitFactor * (t + g + y + 1.25 * (n + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 + r) := by
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have k : proved.eK ≤ 1 / 2 ^ 1480 := Flood.two_small (k := 1480) 1480 (by norm_num)
  have small : ((n : ℝ) + Sign.own caps) * caps.blocks * (2 * eTau + eName) + (eSmooth + eApart + (n + Sign.own caps) * caps.tries * eCell) +
      2 * ((128 * n + 6 + caps.tries) * caps.tries * Lock.mass) + (n / 2 ^ 256 + n / 2 ^ 960) + 1 / 2 ^ 1480 ≤
      1.25 * (n + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 := by
    simp only [Sign.own, caps, eCell, eTau, eName, eSmooth, eApart, Lock.mass]
    push_cast; linarith
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 6000 in
theorem centre_eq (X) : ∑ m, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) m).run X ()) =
    Centre.advantages (Sign.setup caps engine) X := sum_congr rfl fun m _ => lock_eq (Signer.asks_centre _ m X)
attribute [local irreducible] Law.Calls Leaves in
set_option exponentiation.threshold 6000 in
theorem chained : Chained := fun h12 h8 h9 h10 S D table rows ends rel B n b few top => by
  have b1 : ∀ i, Asks (tableless D B i) n := calls_tableless b
  have b2 : ∀ i, Asks (freshBlocks D B i) n := calls_toInner b1
  have a12 := h12 S D rel _ n fun i => calls_fewer (fun _ _ => rfl) (b1 i)
  have a8 := h8 S D rel _ n fun i => calls_fewer (fun _ _ => rfl) (b2 i)
  have a9 := h9 S D rel _ n b2
  have a10 := h10 S D rel _ n b2
  have a13 := ends rel ((toStatic D).run (freshBlocks D B)) n (calls_toStatic b2) (hinted_toStatic few) top
  have c := generator_eq (asks_blocks rel D (tableless D B))
  rw [← freshBlocks] at a12
  rw [advLock, centre_eq, advGenerator, advForgery]
  exact summed (rows rel B) a12 a8 a9 a10 a13 c
end Graupel.Adaptive.After
