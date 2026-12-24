import Aggregate.Circuit.Proof.BallBase.Count
open Aggregate.Circuit.Ball

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

def accK (s : ℕ → ℕ) (k : ℕ) : List ℕ :=
  ((List.range k).filter fun k => decide (nacc s k < 49 ∧ s k ≤ 207 + nacc s k)).map s

theorem accK_succ (s : ℕ → ℕ) (k : ℕ) :
    accK s (k + 1) = accK s k ++ (if nacc s k < 49 ∧ s k ≤ 207 + nacc s k then [s k] else []) := by
  unfold accK
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : nacc s k < 49 ∧ s k ≤ 207 + nacc s k <;> simp [h]

theorem accK_length (s : ℕ → ℕ) : ∀ k, (accK s k).length = nacc s k
  | 0 => by simp [accK, nacc]
  | k + 1 => by
      rw [accK_succ, List.length_append, accK_length s k, nacc_succ]
      split_ifs <;> simp

theorem sibFold_append (h : ℕ → Bool) (l : List ℕ) (j : ℕ) :
    sibFold h (l ++ [j]) =
      swapIn (idx (207 + l.length)) (Fin.ofNat 256 j) (h l.length) (sibFold h l) := by
  unfold sibFold
  rw [List.zipIdx_append, List.foldl_append]
  simp

theorem sibFold_congr {h h' : ℕ → Bool} (l : List ℕ) (e : ∀ t < l.length, h t = h' t) :
    sibFold h l = sibFold h' l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l j ih =>
    rw [sibFold_append, sibFold_append, ih fun t ht => e t (by simp; omega), e l.length (by simp)]

theorem loop_inv (h : ℕ → Bool) (r : List Ball.Octet) (s : ℕ → ℕ)
    (hs : ∀ k < r.length, s k = (r.getD k 0).val) :
    ∀ k ≤ r.length, sibLoop h (steps 207 49) 0 r =
      sibLoop h (steps (207 + nacc s k) (49 - nacc s k)) (sibFold h (accK s k)) (r.drop k) := by
  intro k hk
  induction k with
  | zero => simp [nacc, accK, sibFold]
  | succ k ih =>
    rw [ih (by omega), List.drop_eq_getElem_cons (by omega)]
    have hsk : s k = (r[k]'(by omega)).val := by rw [hs k (by omega), List.getD_eq_getElem]
    have hn := nacc_le s k
    rw [nacc_succ, accK_succ]
    by_cases h49 : nacc s k < 49
    · rw [show 49 - nacc s k = (48 - nacc s k) + 1 by omega, steps_succ,
        sibLoop_cons_stream]
      have hi : ((idx (207 + nacc s k)) : ℕ) = 207 + nacc s k := idx_val (by omega)
      have hle : (r[k]'(by omega) ≤ idx (207 + nacc s k)) ↔ s k ≤ 207 + nacc s k := by
        rw [Fin.le_def, hi, hsk]
      by_cases hacc : s k ≤ 207 + nacc s k
      · rw [if_pos (hle.2 hacc), if_pos ⟨h49, hacc⟩, if_pos ⟨h49, hacc⟩, sibFold_append, accK_length]
        have e1 : Fin.ofNat 256 (s k) = r[k]'(by omega) := by
          rw [hsk]; exact Fin.ext (Nat.mod_eq_of_lt (r[k]'(by omega)).isLt)
        have e2 : ((idx (207 + nacc s k)) : ℕ) + τ - 256 = nacc s k := by
          rw [hi]; simp only [τ]; omega
        rw [e1, e2, show 207 + nacc s k + 1 = 207 + (nacc s k + 1) by omega,
          show 48 - nacc s k = 49 - (nacc s k + 1) by omega]
      · rw [if_neg (fun h' => hacc (hle.1 h')), if_neg (fun h' => hacc h'.2), if_neg (fun h' => hacc h'.2)]
        simp only [Nat.add_zero, List.append_nil]
        rw [show 49 - nacc s k = (48 - nacc s k) + 1 by omega, steps_succ]
    · have h49' : nacc s k = 49 := by omega
      rw [if_neg (fun h' => h49 h'.1), if_neg (fun h' => h49 h'.1), h49']
      simp [steps, sibLoop]

theorem ite_pow_toNat (b : Bool) (i : ℕ) : (if b then 2 ^ i else 0) = 2 ^ i * b.toNat := by
  cases b <;> simp

theorem lanes_byte (f : ℕ → W) (p : ℕ) (hp : p < 136) :
    ((lanesBytes f 17).getD p 0).val = bval (fun i => (f (p / 8)).getLsbD (8 * (p % 8) + i)) 8 := by
  rw [lanesBytes_getD _ _ _ (by omega), wordBytes_getD _ _ (Nat.mod_lt _ (by norm_num))]
  simp only [bval, Finset.sum_range_succ, Finset.sum_range_zero, ite_pow_toNat]
  ring_nf

theorem lanes_bit (f : ℕ → W) (t : ℕ) (ht : t < 64) :
    Ball.bytesToBits ((lanesBytes f 17).take 8) t = (f 0).getLsbD t := by
  unfold Ball.bytesToBits
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega), ← List.getD_eq_getElem?_getD,
    lanes_byte f _ (by omega), testBit_bval]
  simp only [show t % 8 < 8 from Nat.mod_lt _ (by norm_num), decide_true, Bool.true_and]
  rw [show t / 8 / 8 = 0 by omega, show 8 * (t / 8 % 8) + t % 8 = t by omega]

theorem sampleInBall_acc (L : SibLayout) (z : ℕ → W) (hn : nacc (sbyte L z) 128 = 49) :
    sampleInBall (lanesBytes (xofLanes L z) 17) = some (sibFold (signBit L z) (accList (sbyte L z))) := by
  have hlen : (lanesBytes (xofLanes L z) 17).length = 136 := by rw [lanesBytes_length]
  unfold sampleInBall
  rw [if_pos (by omega)]
  rw [show 256 - τ = 207 from rfl, show τ = 49 from rfl]
  set r := (lanesBytes (xofLanes L z) 17).drop 8 with hr
  have hrl : r.length = 128 := by rw [hr, List.length_drop, hlen]
  have hs : ∀ k < r.length, sbyte L z k = (r.getD k 0).val := by
    intro k hk
    rw [hrl] at hk
    rw [hr, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      lanes_byte _ _ (by omega), sbyte]
    have e1 : (8 + k) / 8 = 1 + k / 8 := by omega
    have e2 : (8 + k) % 8 = k % 8 := by omega
    rw [e1, e2]
    simp only [xofLanes, show 1 + k / 8 < 17 by omega, if_true]
  have := loop_inv (Ball.bytesToBits ((lanesBytes (xofLanes L z) 17).take 8)) r (sbyte L z) hs 128
    (by rw [hrl])
  have hd : r.drop 128 = [] := by rw [List.drop_eq_nil_iff, hrl]
  rw [this, hn, hd]
  have hst : steps (207 + 49) (49 - 49) = [] := rfl
  rw [hst, sibLoop]
  have hacc : accK (sbyte L z) 128 = accList (sbyte L z) := by unfold accK accList; rfl
  rw [hacc, Option.some.injEq]
  refine sibFold_congr _ fun t ht => ?_
  rw [← hacc, accK_length, hn] at ht
  rw [lanes_bit _ _ (by omega)]
  simp [xofLanes, signBit]

end Aggregate.Circuit.Rounds.Circ
