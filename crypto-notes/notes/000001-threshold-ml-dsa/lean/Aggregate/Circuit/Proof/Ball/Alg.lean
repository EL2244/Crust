import Aggregate.Circuit.Proof.Ball.Sem
import Aggregate.Circuit.Proof.BallBase.Alg
open Aggregate.Circuit.Ball

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ

theorem lanes_byte33 (f : ℕ → W) (p : ℕ) (hp : p < 264) :
    ((lanesBytes f 33).getD p 0).val = bval (fun i => (f (p / 8)).getLsbD (8 * (p % 8) + i)) 8 := by
  rw [lanesBytes_getD _ _ _ (by omega), wordBytes_getD _ _ (Nat.mod_lt _ (by norm_num))]
  simp only [bval, Finset.sum_range_succ, Finset.sum_range_zero, ite_pow_toNat]
  ring_nf

theorem lanes_bit33 (f : ℕ → W) (t : ℕ) (ht : t < 64) :
    Ball.bytesToBits ((lanesBytes f 33).take 8) t = (f 0).getLsbD t := by
  unfold Ball.bytesToBits
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega), ← List.getD_eq_getElem?_getD,
    lanes_byte33 f _ (by omega), testBit_bval]
  simp only [show t % 8 < 8 from Nat.mod_lt _ (by norm_num), decide_true, Bool.true_and]
  rw [show t / 8 / 8 = 0 by omega, show 8 * (t / 8 % 8) + t % 8 = t by omega]

theorem sampleInBall_acc8 (L : SibLayout8) (z : ℕ → W) (hn : nacc (sbyte8 L z) 256 = 49) :
    sampleInBall (lanesBytes (xofLanes8 L z) 33) =
      some (sibFold (signBit L.proj z) (accList8 (sbyte8 L z))) := by
  have hlen : (lanesBytes (xofLanes8 L z) 33).length = 264 := by rw [lanesBytes_length]
  unfold sampleInBall
  rw [if_pos (by omega)]
  rw [show 256 - τ = 207 from rfl, show τ = 49 from rfl]
  set r := (lanesBytes (xofLanes8 L z) 33).drop 8 with hr
  have hrl : r.length = 256 := by rw [hr, List.length_drop, hlen]
  have hs : ∀ k < r.length, sbyte8 L z k = (r.getD k 0).val := by
    intro k hk
    rw [hrl] at hk
    rw [hr, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      lanes_byte33 _ _ (by omega), sbyte8]
    have e1 : (8 + k) / 8 = 1 + k / 8 := by omega
    have e2 : (8 + k) % 8 = k % 8 := by omega
    rw [e1, e2]
    simp only [xofLanes8, show 1 + k / 8 < 33 by omega, if_true]
  have := loop_inv (Ball.bytesToBits ((lanesBytes (xofLanes8 L z) 33).take 8)) r (sbyte8 L z) hs 256
    (by rw [hrl])
  have hd : r.drop 256 = [] := by rw [List.drop_eq_nil_iff, hrl]
  rw [this, hn, hd]
  have hst : steps (207 + 49) (49 - 49) = [] := rfl
  rw [hst, sibLoop]
  have hacc : accK (sbyte8 L z) 256 = accList8 (sbyte8 L z) := by unfold accK accList8; rfl
  rw [hacc, Option.some.injEq]
  refine sibFold_congr _ fun t ht => ?_
  rw [← hacc, accK_length, hn] at ht
  rw [lanes_bit33 _ _ (by omega)]
  simp [xofLanes8, signBit, SibLayout.xofW, SibLayout8.xofW, SibLayout8.proj]

end Aggregate.Circuit.Rounds.Circ.Ball8
