import Refine.MoulinMajorityFull.Proof.Game.Field
import Moulin.Proof.Signer.Whole.AlgRingMul
import MoulinMajority.Model.Online
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Finset Shared.Games Moulin.Proof Moulin.Proof.Up.Alg

def polyOf (v : Vec 5 Fp) (e : Fin 5) : Fin 256 → Fp := fun i => v (finProdFinEquiv (e, i))

theorem ringMul_eq (a : Fin 256 → Fp) (v : Vec 5 Fp) (e : Fin 5) :
    (fun k => ringMul a v e k) = fun m => ∑ x, (if x ≤ m then a (m - x) else -a (m - x)) * polyOf v e x := rfl

theorem intt_sum_mul (a : Fin 5 → Fin 256 → Fp) (v : Vec 5 Fp) (k : Fin 256) :
    intt (fun m => ∑ e, ntt (a e) m * ntt (polyOf v e) m) k = ∑ e, ringMul (a e) v e k := by
  have h : (fun m => ∑ e, ntt (a e) m * ntt (polyOf v e) m) = ntt (∑ e, fun k => ringMul (a e) v e k) := by
    rw [ntt_sum]
    funext m
    rw [Finset.sum_apply]
    refine sum_congr rfl fun e _ => ?_
    rw [ringMul_eq, ntt_mul]
  rw [h, intt_ntt, Finset.sum_apply]

theorem tz_slotwise (A : Mat) (s1 : Vec 5 Fp) (s2 qm : Vec 6 Fp) (c : Fin (6 * 256)) :
    intt (fun m => ∑ e, ntt (fun i => ((A c.divNat e i).valMinAbs : Fp)) m * ntt (polyOf s1 e) m) c.modNat + s2 c +
        (q : Fp) * qm c =
      ∑ e, ringMul (fun k => ((A c.divNat e k).valMinAbs : Fp)) s1 e c.modNat + s2 c + (q : Fp) * qm c := by
  rw [intt_sum_mul (fun e i => ((A c.divNat e i).valMinAbs : Fp)) s1 c.modNat]

theorem tzPoints_slotwise (A : Mat) (o : OutputShares) (c : Fin (6 * 256)) :
    (publicVectorShares A o c).1 = intt (fun m => ∑ e, ntt (fun i => ((A c.divNat e i).valMinAbs : Fp)) m *
        ntt (polyOf (fun k => (o .key k).1) e) m) c.modNat + (o .key (1280 + c)).1 + (q : Fp) * (o .quotient c).1 := by
  have h := tz_slotwise A (fun k => (o .key k).1) (fun c => (o .key (1280 + c.val)).1) (fun c => (o .quotient c.val).1) c
  rw [h]
  simp only [publicVectorShares, ofP, Engine.nth, dif_pos c.isLt, both]

end Refine.MoulinMajorityFull
