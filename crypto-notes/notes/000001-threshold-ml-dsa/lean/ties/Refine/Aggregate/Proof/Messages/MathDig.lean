import Aggregate.Circuit.Proof.Fidelity.ShownRead
import Aggregate.Circuit.Proof.Fidelity.TranscriptAll
import Aggregate.Circuit.Statement.Fidelity.Value
import Refine.Aggregate.Proof.Messages.MathDigest
import Refine.Aggregate.Proof.Messages.MathPerm
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fields
namespace Refine.Aggregate.Math.Sponge
open Refine.Aggregate.Math.Keccak Aggregate.Iop Aggregate.Iop.Fidelity

theorem kw_zero : kw 0 = 0 := Shown.word_zero
theorem getD_kw (l : List Lane) (i : ℕ) : (l.map kw).getD i 0 = kw (l.getD i 0) := by
  rw [← kw_zero, List.getD_map]

theorem call_eq (code : List Lane) (t : ℕ) (A : State) (m : List K) (cap : ℕ → K)
    (hm : ∀ i < 16, m.getD i 0 = kw (blockM code t i)) (hc : ∀ l < 8, cap l = kw (lane A (17 + l)))
    (c : ℕ) (h : 49 ≤ c ∧ c < 64) :
    Fidelity.call limbs m cap c = kw (lane (keccakP 12 (fillM code t A)) (if c < 56 then c - 49 else c - 39)) := by
  have u : limbs.U = perm := rfl
  rw [Fidelity.call, u]
  refine perm_keccakP _ _ (fun l hl => ?_) ?_ (fun l a b => ?_) c h
  · rw [lane_fillM _ _ _ _ (by omega), if_pos hl, if_pos hl, hm l hl]
  · rw [lane_fillM _ _ _ _ (by omega)]; rfl
  · rw [lane_fillM _ _ _ _ b, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      hc _ (by omega), show 17 + (l - 1 - 16) = l by omega]

theorem chain_eq (salt code : List Lane) (i : ℕ) (hi : i < 7) : ∀ (n t : ℕ) (cap : ℕ → K),
    (∀ l < 8, cap l = kw (lane (stateM salt code t) (17 + l))) →
    chain limbs n (((msgM code).map kw).drop (16 * t)) cap (49 + i) = kw (lane (stateM salt code (t + n + 1)) i)
  | 0, t, cap, hc => by
    rw [chain, call_eq code t _ _ cap (fun j _ => ?_) hc _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · rfl
    · rw [blockM, ← getD_kw]; simp [List.getD_eq_getElem?_getD]
  | n + 1, t, cap, hc => by
    rw [chain, List.drop_drop, show 16 * t + 16 = 16 * (t + 1) by omega, chain_eq salt code i hi n (t + 1),
      show t + 1 + n + 1 = t + (n + 1) + 1 by omega]
    intro l hl
    rw [call_eq code t _ _ cap (fun j hj => ?_) hc _ (by omega), if_neg (by omega), show 56 + l - 39 = 17 + l by omega]
    · rfl
    · rw [blockM, ← getD_kw]; simp [List.getD_eq_getElem?_getD, hj]

theorem hashT_eq (salt code : List Lane) (s : ℕ → K) (hs : ∀ l < 7, s l = kw (salt.getD l 0))
    (i : ℕ) (hi : i < 7) :
    hashT limbs s 0x29 (word 1) (code.map kw) i = kw ((digestM salt code).getD i 0) := by
  have hm : limbs.wd (code.map kw).length :: code.map kw = (msgM code).map kw := by
    rw [msgM, List.map_cons, List.length_map, kw, BitVec.toNat_ofNat, word_mod]
    rfl
  rw [digestM_getD _ _ _ hi, hashT, if_pos rfl, if_pos rfl, hm]
  have := chain_eq salt code i hi (code.length / 16) 0
  rw [Nat.mul_zero, List.drop_zero, Nat.zero_add] at this
  rw [show (((msgM code).map kw).length - 1) / 16 = code.length / 16 by simp [msgM]]
  refine this _ fun l hl => ?_
  rw [stateM, lane_ivM _ _ (by omega)]
  by_cases a : l < 6
  · rw [if_pos a, if_pos (by omega), hs l (by omega), Nat.add_sub_cancel_left]
  by_cases b : l = 6
  · rw [if_neg a, if_pos b, if_neg (by omega), if_pos (by omega), kw, BitVec.toNat_ofNat, word_mod,
      Nat.zero_mul, Nat.add_zero, ← words_read.2.1 1 _ (by norm_num)]
    rfl
  · rw [if_neg a, if_neg b, if_neg (by omega), if_neg (by omega), if_pos (by omega), hs 6 (by omega)]

end Refine.Aggregate.Math.Sponge
