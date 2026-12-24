import Aggregate.Circuit.Proof.Ball.Alg
import Aggregate.Unregistered.Proof.Key.SigFullIx
open Aggregate.Circuit.Ball

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.SigFull

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

section
variable (L : SibLayout8) (z : ℕ → W)

def BitB (v q i : ℕ) : Prop :=
  ((if i < 6 then bwb8 L z v q i else !(z (L.cwW v)).getLsbD (8 * q + 7)) && !dpb8 L z v q i) =
    (if i < 6 then bwb8 L z v q (i + 1) else bwb8 L z v q 0)

theorem rowB_at {v : ℕ} (hv : v < 32) {q i : ℕ} (hq : q < 8) (hi : i < 7) :
    (((rowB8 L v).1.eval z).getLsbD (8 * q + i) && ((rowB8 L v).2.1.eval z).getLsbD (8 * q + i)) =
      ((rowB8 L v).2.2.1.eval z).getLsbD (8 * q + i) ↔ BitB L z v q i := by
  have hp : 8 * q + i < 64 := by omega
  have hm : (0x7f#64 * B0).getLsbD (8 * q + i) = true := by rw [c7f_bit hp]; simp; omega
  have hb := fun p' (hp' : p' < 64) => bw_bit8 L z hv hp'
  have hd := fun p' (hp' : p' < 64) => dp_bit8' L z hv hp'
  have lit (n p' : ℕ) (hp' : p' < 64) : (BitVec.ofNat 64 n)[p'] = decide (n / 2 ^ p' % 2 = 1) := by
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, decide_eq_true hp', Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  simp only [rowB8]
  rw [gb_mask, gb_mask, gb_mask, hm, Bool.and_true, Bool.and_true, Bool.and_true]
  unfold BitB bwb8
  constructor <;> intro this <;> interval_cases q <;> interval_cases i <;>
    simp [B0, Circ.ones, hb, hd, ↓lit] at this ⊢ <;> exact this

theorem rowB_of {v : ℕ} (hv : v < 32) (h : ∀ q < 8, ∀ i < 7, BitB L z v q i) : (rowB8 L v).Ok z := by
  refine (ok_iff _ z).2 fun p hp => ?_
  by_cases h7 : p % 8 < 7
  · have := (rowB_at L z hv (show p / 8 < 8 by omega) h7).2 (h _ (by omega) _ h7)
    rwa [show 8 * (p / 8) + p % 8 = p by omega] at this
  · have hm : (0x7f#64 * B0).getLsbD p = false := by rw [c7f_bit hp]; simp [h7]
    simp only [rowB8]
    rw [gb_mask, gb_mask, gb_mask, hm]
    simp only [Bool.and_false]

theorem carry_top {v q : ℕ} (hv : v < 32) (hq : q < 8) (hA : (rowA8 L v).Ok z) :
    (z (L.cwW v)).getLsbD (8 * q + 7) =
      decide (256 ≤ bval (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) 8 + bval (dpb8 L z v q) 7 % 64) := by
  have hcar := carry_of_rows (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i))
    (fun i => decide (i < 6) && dpb8 L z v q i) (fun i => (z (L.cwW v)).getLsbD (8 * q + i)) (fun i hi => by
      have := rowA8_bit L z hv hA (show 8 * q + i < 64 by omega)
      have e2 : (8 * q + i) % 8 = i := by omega
      have e3 : cinb8 L z v (8 * q + i) = (if i = 0 then false else (z (L.cwW v)).getLsbD (8 * q + (i - 1))) := by
        unfold cinb8; rw [e2]; split_ifs with h0
        · rfl
        · congr 1; omega
      rwa [show (8 * q + i) / 8 = q by omega, e2, e3] at this) 7 (by omega)
  rw [bval_mod64 _ (dpb8_seven L z v q)] at hcar
  have hS : bval (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) 8 < 256 := bval_lt _ 8
  refine hcar.trans ?_
  generalize bval (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) 8 = S at hS ⊢
  generalize bval (dpb8 L z v q) 7 = D
  exact Arith.carry7 ⟨S, hS⟩ ⟨D % 64, Nat.mod_lt _ (by norm_num)⟩

theorem byte_step {v q : ℕ} (hv : v < 32) (hq : q < 8) (hA : (rowA8 L v).Ok z) (hB : ∀ i < 7, BitB L z v q i) :
    bval (db8 L z v q) 7 =
      stepF (bval (dpb8 L z v q) 7) (bval (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) 8) := by
  have hc7 := carry_top L z hv hq hA
  unfold stepF
  generalize bval (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) 8 = S at hc7 ⊢
  set Dp := bval (dpb8 L z v q) 7 with hDp
  have hD7 : Dp < 128 := bval_lt _ 7
  set acc := (!(z (L.cwW v)).getLsbD (8 * q + 7) && !dpb8 L z v q 6) with hacc
  have hdpb : ∀ i < 7, Dp.testBit i = dpb8 L z v q i := fun i hi => by rw [hDp, testBit_bval]; simp [hi]
  have hbw : ∀ i < 7, bwb8 L z v q i = Arith.borrow Dp acc i := by
    intro i hi
    induction i with
    | zero =>
      have := hB 6 (by omega)
      simp only [BitB, show ¬ (6 < 6) by omega, if_false] at this
      rw [← this, Arith.borrow]
    | succ i ih =>
      have := hB i (by omega)
      simp only [BitB, show i < 6 by omega, if_true] at this
      rw [← this, ih (by omega), Arith.borrow, hdpb i (by omega)]
  have hsub := bval_subVal Dp acc (db8 L z v q) fun i hi => by
    rw [hdpb i hi, ← hbw i hi, bwb8]; cases dpb8 L z v q i <;> simp
  rw [hsub, Arith.subVal_eq ⟨Dp, hD7⟩ acc]
  have hd6 : dpb8 L z v q 6 = decide (64 ≤ Dp) := by
    rw [← hdpb 6 (by omega)]
    rcases Nat.lt_or_ge Dp 64 with h | h
    · rw [Nat.testBit_lt_two_pow (show Dp < 2 ^ 6 by omega)]; simp; omega
    · have : Dp.testBit 6 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
      rw [this]; simp [h]
  simp only [hacc, hc7, hd6]
  by_cases h1 : S + Dp % 64 < 256 <;> by_cases h2 : Dp < 64 <;> simp [h1, h2]

theorem counter_before (hA : ∀ v < 32, (rowA8 L v).Ok z) (hB : ∀ k < 255, ∀ i < 7, BitB L z (k / 8) (k % 8) i) :
    ∀ k ≤ 255, (if k = 0 then 48 else dAfter8 L z (k - 1)) = cnt (nacc (sbyte8 L z) k) := by
  intro k hk
  induction k with
  | zero => simp [cnt, nacc]
  | succ k ih =>
    have ih := ih (by omega)
    have hv : k / 8 < 32 := by omega
    have hq : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have := byte_step L z hv hq (hA _ hv) (hB k (by omega))
    rw [dpb8_val L z hv hq, show 8 * (k / 8) + k % 8 = k by omega, ih] at this
    rw [if_neg (by omega), Nat.add_sub_cancel]
    refine Eq.trans (b := stepF (cnt (nacc (sbyte8 L z) k)) (sbyte8 L z k)) this ?_
    have hb : sbyte8 L z k < 256 := bval_lt _ 8
    have hn := nacc_le (sbyte8 L z) k
    rw [nacc_succ]
    unfold stepF cnt
    split_ifs <;> omega

theorem last_byte (hA : ∀ v < 32, (rowA8 L v).Ok z) (hB : ∀ k < 255, ∀ i < 7, BitB L z (k / 8) (k % 8) i)
    (hn : nacc (sbyte8 L z) 256 = 49) : ∀ i < 7, BitB L z 31 7 i := by
  have h1 := counter_before L z hA hB 255 le_rfl
  have h2 := dpb8_val L z (show 31 < 32 by omega) (show 7 < 8 by omega)
  rw [if_neg (by omega)] at h1 h2
  have h3 : bval (dpb8 L z 31 7) 7 = cnt (nacc (sbyte8 L z) 255) := h2.trans h1
  have hc := carry_top L z (show 31 < 32 by omega) (show 7 < 8 by omega) (hA 31 (by omega))
  have hS : bval (fun i => (z (L.xofW (1 + 31))).getLsbD (8 * 7 + i)) 8 < 256 := bval_lt _ 8
  have hd : ∀ i < 7, dpb8 L z 31 7 i = (bval (dpb8 L z 31 7) 7).testBit i := fun i hi => by
    rw [testBit_bval]; simp [hi]
  have he : ∀ i < 7, db8 L z 31 7 i = true := fun i hi => by simp [db8, hi]
  have h4 : bval (dpb8 L z 31 7) 7 = 127 ∨ bval (dpb8 L z 31 7) 7 = 0 := by
    have := nacc_le (sbyte8 L z) 255
    rw [show 256 = 255 + 1 from rfl, nacc_succ] at hn
    rw [h3, cnt]
    split_ifs at hn ⊢ <;> omega
  intro i hi
  unfold BitB bwb8
  rcases h4 with h4 | h4 <;> rw [h4] at hd hc
  · have hd' : ∀ i < 7, dpb8 L z 31 7 i = true := fun i hi => by rw [hd i hi]; interval_cases i <;> rfl
    split_ifs
    · rw [hd' i hi, hd' (i + 1) (by omega), he i hi, he (i + 1) (by omega)]; rfl
    · rw [hd' i hi, hd' 0 (by omega), he 0 (by omega)]; simp
  · have hd' : ∀ i < 7, dpb8 L z 31 7 i = false := fun i hi => by rw [hd i hi, Nat.zero_testBit]
    split_ifs
    · rw [hd' i hi, hd' (i + 1) (by omega), he i hi, he (i + 1) (by omega)]; rfl
    · rw [hd' i hi, hd' 0 (by omega), he 0 (by omega), hc, decide_eq_false (by omega)]; rfl

theorem nacc_of_some {c : Fin 256 → ℤ} (h : sampleInBall (lanesBytes (xofLanes8 L z) 33) = some c) :
    nacc (sbyte8 L z) 256 = 49 := by
  have hlen : (lanesBytes (xofLanes8 L z) 33).length = 264 := by rw [lanesBytes_length]
  unfold sampleInBall at h
  rw [if_pos (by omega), show 256 - τ = 207 from rfl, show τ = 49 from rfl] at h
  set r := (lanesBytes (xofLanes8 L z) 33).drop 8 with hr
  have hrl : r.length = 256 := by rw [hr, List.length_drop, hlen]
  have hs : ∀ k < r.length, sbyte8 L z k = (r.getD k 0).val := by
    intro k hk
    rw [hrl] at hk
    rw [hr, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      lanes_byte33 _ _ (by omega), sbyte8, show (8 + k) / 8 = 1 + k / 8 by omega, show (8 + k) % 8 = k % 8 by omega]
    simp only [xofLanes8, show 1 + k / 8 < 33 by omega, if_true]
  have hd : r.drop 256 = [] := by rw [List.drop_eq_nil_iff, hrl]
  rw [loop_inv _ r (sbyte8 L z) hs 256 (by rw [hrl]), hd] at h
  have := nacc_le (sbyte8 L z) 256
  by_contra g
  rw [show 49 - nacc (sbyte8 L z) 256 = (48 - nacc (sbyte8 L z) 256) + 1 by omega, steps_succ] at h
  simp [sibLoop, squeezeLE] at h

end

theorem step1_of (z : ℕ → W) (h : ∀ x ∈ cntRows, x.Ok z) (hn : nacc (sbyte8 sLF z) 256 = 49) :
    ∀ x ∈ step1 sLF, x.Ok z := by
  have hm : ∀ v < 32, (rowA8 sLF v).Ok z ∧ (if v < 31 then rowB8 sLF v else on (rowB8 sLF 31) (low 56)).Ok z :=
    fun v hv => ⟨h _ (List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, by simp⟩),
      h _ (List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, by simp⟩)⟩
  have hB : ∀ k < 255, ∀ i < 7, BitB sLF z (k / 8) (k % 8) i := by
    intro k hk i hi
    refine (rowB_at sLF z (by omega) (by omega) hi).1 ?_
    have := (hm (k / 8) (by omega)).2
    split_ifs at this with g
    · exact (ok_iff _ z).1 this _ (by omega)
    · rw [show k / 8 = 31 by omega]
      exact (AndW.ok_push_iff _ _ _ _ z).1 this _ (by omega) (by rw [getLsbD_low _ _ (by omega)]; simp; omega)
  have hl := last_byte sLF z (fun v hv => (hm v hv).1) hB hn
  rw [step1_eq8]
  intro x hx
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨v, hv, rfl | rfl⟩ := hx
  · exact (hm v hv).1
  · refine rowB_of sLF z hv fun q hq i hi => ?_
    by_cases g : 8 * v + q < 255
    · have := hB _ g i hi
      rwa [show (8 * v + q) / 8 = v by omega, show (8 * v + q) % 8 = q by omega] at this
    · rw [show v = 31 by omega, show q = 7 by omega]; exact hl i hi

end Aggregate.Circuit.Unregistered.SigFull
