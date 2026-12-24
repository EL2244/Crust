import Freshet.Proof.Views.Abs
import Common.Tools.Ring
/-! # Two locks: the packed shares are linear over the ring

A party's share of a lot is a fixed linear map of the lot's ring elements and the corrupt parties' shares, with scalar
coefficients. So it commutes with sums and with the product by any ring element (`shareOf_scale`), and a party's share of
the response `X^g y + c X^r s` is the response of its shares (`shareOf_response`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function

variable {St : Setting}

theorem shareOf_add (v v' : Vec 5 Fq) (co co' : St.C → Share St) (i : Fin St.N) :
    shareOf (v + v') (fun j => co j + co' j) i = shareOf v co i + shareOf v' co' i := by
  funext idx
  have hs : ∀ u : Fin St.ν, slotVal (St := St) (v + v') idx.divNat u idx.modNat =
      slotVal (St := St) v idx.divNat u idx.modNat + slotVal (St := St) v' idx.divNat u idx.modNat := fun u => by
    simp only [slotVal]; split <;> simp
  simp only [shareOf, Pi.add_apply, hs, mul_add, Finset.sum_add_distrib]
  ring

/-- Slot values of a product by a ring element. -/
theorem slotVal_scale (c : Fin 256 → ℤ) (v : Vec 5 Fq) (m : ℕ) (u : Fin St.ν) (k : Fin 256) :
    slotVal (St := St) (scale c v) m u k =
      ∑ e : Fin 256, (if e ≤ k then ((c (k - e) : ℤ) : Fq) else -((c (k - e) : ℤ) : Fq)) * slotVal (St := St) v m u e := by
  simp only [slotVal]
  split
  · simp only [scale, Negacyclic.divNat_pair, Negacyclic.modNat_pair, ringMul]
  · simp

theorem shareOf_scale (c : Fin 256 → ℤ) (v : Vec 5 Fq) (co : St.C → Share St) (i : Fin St.N) :
    shareOf (scale c v) (fun j => scale c (co j)) i = scale c (shareOf v co i) := by
  funext idx
  simp only [shareOf, slotVal_scale]
  conv_rhs => rw [scale, ringMul]
  simp only [shareOf, Negacyclic.divNat_pair, Negacyclic.modNat_pair, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => by ring
  · simp only [scale, ringMul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun e _ => by ring

/-- **A party's share of the response.** -/
theorem shareOf_response (y s : Vec 5 ℤ) (cY cS : St.C → Share St) (g r : ZMod 512) (c : Fin 256 → ℤ) (i : Fin St.N) :
    shareOf (modq (rot g y + scale c (rot r s))) (fun j => rot g (cY j) + scale c (rot r (cS j))) i =
      rot g (shareOf (modq y) cY i) + scale c (rot r (shareOf (modq s) cS i)) := by
  rw [modq_add, modq_scale, show modq (rot g y) = rot g (modq y) from modq_scale _ _,
    show modq (rot r s) = rot r (modq s) from modq_scale _ _, shareOf_add]
  simp only [rot]
  rw [shareOf_scale, shareOf_scale, shareOf_scale]
end Freshet.Views
