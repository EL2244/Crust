import Aggregate.Circuit.Proof.Ball.Alg
import Aggregate.Circuit.Proof.Ball.Count
import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Slot.Count
open Aggregate.Circuit.Ball

/-! # The two rows that test an end: the counter of SampleInBall and the count of hints -/

namespace Aggregate.Full
open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

/-- Position `i` of an AND word holds. -/
def At (x : AndW) (z : ℕ → W) (i : ℕ) : Prop := (x.1.eval z &&& x.2.1.eval z).getLsbD i = (x.2.2.1.eval z).getLsbD i

variable (L : SibLayout8) (z : ℕ → W)
theorem rowB_iff {v q i : ℕ} (hv : v < 32) (hq : q < 8) (hi : i < 7) : At (rowB8 L v) z (8 * q + i) ↔
    ((if i < 6 then bwb8 L z v q i else !(z (L.cwW v)).getLsbD (8 * q + 7)) && !dpb8 L z v q i) =
      (if i < 6 then bwb8 L z v q (i + 1) else bwb8 L z v q 0) := by
  have hb := fun p' (hp' : p' < 64) => bw_bit8 L z hv hp'
  have hd := fun p' (hp' : p' < 64) => dp_bit8' L z hv hp'
  have hp : 8 * q + i < 64 := by omega
  unfold At rowB8 bwb8
  simp only [BitVec.getLsbD_and, gb_mask, gb_xor, gb_rot _ _ _ _ hp]
  interval_cases q <;> interval_cases i <;> simp [B0, Rounds.Circ.ones, hb, hd]

theorem carry_top {v q : ℕ} (hv : v < 32) (hq : q < 8) (hA : (rowA8 L v).Ok z) : (z (L.cwW v)).getLsbD (8 * q + 7) =
    decide (256 ≤ bval (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) 8 + bval (dpb8 L z v q) 7 % 64) := by
  have h7 := carry_of_rows (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) (fun i => decide (i < 6) && dpb8 L z v q i)
    (fun i => (z (L.cwW v)).getLsbD (8 * q + i)) (fun i hi => by
      have := rowA8_bit L z hv hA (show 8 * q + i < 64 by omega)
      rw [show (8 * q + i) / 8 = q by omega, show (8 * q + i) % 8 = i by omega, cinb8, show (8 * q + i) % 8 = i by omega] at this
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact this
      · simpa only [if_neg h0.ne', show 8 * q + i - 1 = 8 * q + (i - 1) by omega] using this) 7 (by omega)
  rw [bval_mod64 _ (dpb8_seven L z v q)] at h7
  have hS : bval (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) 8 < 256 := bval_lt _ 8
  generalize bval (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) 8 = S at h7 hS ⊢
  generalize bval (dpb8 L z v q) 7 = D at h7 ⊢
  exact h7.trans (Arith.carry7 ⟨S, hS⟩ ⟨D % 64, Nat.mod_lt _ (by norm_num)⟩)

theorem byte_step {v q : ℕ} (hv : v < 32) (hq : q < 8) (hA : (rowA8 L v).Ok z) (hB : ∀ i < 7, At (rowB8 L v) z (8 * q + i)) :
    bval (db8 L z v q) 7 = stepF (bval (dpb8 L z v q) 7) (bval (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) 8) := by
  have hc7 := carry_top L z hv hq hA
  set S := bval (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) 8
  set Dp := bval (dpb8 L z v q) 7 with hDp
  have hD7 : Dp < 128 := bval_lt _ 7
  set acc := (!(z (L.cwW v)).getLsbD (8 * q + 7) && !dpb8 L z v q 6) with hacc
  have hdpb : ∀ i < 7, Dp.testBit i = dpb8 L z v q i := fun i hi => by rw [hDp, testBit_bval]; simp [hi]
  have hbw : ∀ i < 7, bwb8 L z v q i = Arith.borrow Dp acc i := fun i hi => by
    induction i with
    | zero => simpa [Arith.borrow] using ((rowB_iff L z hv hq (show 6 < 7 by omega)).1 (hB 6 (by omega))).symm
    | succ i ih =>
      have := (rowB_iff L z hv hq (show i < 7 by omega)).1 (hB i (by omega))
      simp only [show i < 6 by omega, if_true] at this
      rw [← this, ih (by omega), Arith.borrow, hdpb i (by omega)]
  rw [bval_subVal Dp acc (db8 L z v q) fun i hi => by rw [hdpb i hi, ← hbw i hi, bwb8]; cases dpb8 L z v q i <;> simp,
    Arith.subVal_eq ⟨Dp, hD7⟩ acc]
  have hd6 : dpb8 L z v q 6 = decide (64 ≤ Dp) := by
    rw [← hdpb 6 (by omega), Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_decide]; omega
  simp only [hacc, hc7, hd6, stepF]
  by_cases h1 : S + Dp % 64 < 256 <;> by_cases h2 : Dp < 64 <;> simp [h1, h2]

/-- If SampleInBall ends within `n` lanes of the stream, it has taken 49 bytes. -/
theorem taken {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 33)
    (hs : (sampleInBall (lanesBytes (xofLanes8 L z) n)).isSome) : nacc (sbyte8 L z) (8 * n - 8) = 49 := by
  by_contra ne
  have hlen : (lanesBytes (xofLanes8 L z) n).length = 8 * n := by rw [lanesBytes_length, Nat.mul_comm]
  have hrl : ((lanesBytes (xofLanes8 L z) n).drop 8).length = 8 * n - 8 := by rw [List.length_drop, hlen]
  have := nacc_le (sbyte8 L z) (8 * n - 8)
  rw [sampleInBall, if_pos (by omega), show 256 - τ = 207 from rfl, show τ = 49 from rfl,
    loop_inv _ _ (sbyte8 L z) (fun k hk => by
      rw [hrl] at hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, lanesBytes_getD _ _ _ (by omega),
        ← lanesBytes_getD _ 33 _ (by omega), lanes_byte33 _ _ (by omega), sbyte8, show (8 + k) / 8 = 1 + k / 8 by omega, show (8 + k) % 8 = k % 8 by omega]
      simp only [xofLanes8, show 1 + k / 8 < 33 by omega, if_true]) _ hrl.ge, List.drop_eq_nil_iff.2 hrl.le,
    show 49 - nacc (sbyte8 L z) (8 * n - 8) = 48 - nacc (sbyte8 L z) (8 * n - 8) + 1 by omega, steps_succ,
    sibLoop_nil_stream] at hs
  cases hs
theorem counter (hA : ∀ v < 32, (rowA8 L v).Ok z) (hB : ∀ k < 255, ∀ i < 7, At (rowB8 L (k / 8)) z (8 * (k % 8) + i)) :
    ∀ k ≤ 255, (if k = 0 then 48 else dAfter8 L z (k - 1)) = cnt (nacc (sbyte8 L z) k) := fun k hk => by
  induction k with
  | zero => simp [cnt, nacc]
  | succ k ih =>
    have := byte_step L z (show k / 8 < 32 by omega) (Nat.mod_lt k (by norm_num)) (hA _ (by omega)) (hB k (by omega))
    rw [dpb8_val L z (by omega) (Nat.mod_lt k (by norm_num)), show 8 * (k / 8) + k % 8 = k by omega, ih (by omega)] at this
    rw [if_neg (by omega), Nat.add_sub_cancel, show dAfter8 L z k = stepF _ (sbyte8 L z k) from this, nacc_succ]
    have hb : sbyte8 L z k < 256 := bval_lt _ 8
    have hn := nacc_le (sbyte8 L z) k
    unfold stepF cnt
    split_ifs <;> omega
/-- If SampleInBall ends within the stream, the counter's last byte meets its row. -/
theorem last_byte (hA : ∀ v < 32, (rowA8 L v).Ok z) (hB : ∀ k < 255, ∀ i < 7, At (rowB8 L (k / 8)) z (8 * (k % 8) + i))
    (hn : nacc (sbyte8 L z) 256 = 49) : ∀ i < 7, At (rowB8 L 31) z (8 * 7 + i) := by
  have ind := counter L z hA hB
  have dp := dpb8_val L z (v := 31) (q := 7) (by omega) (by omega)
  have c7 := carry_top L z (v := 31) (q := 7) (by omega) (by omega) (hA 31 (by omega))
  have hb : bval (fun i => (z (L.xofW (1 + 31))).getLsbD (8 * 7 + i)) 8 < 256 := bval_lt _ 8
  rw [show (if 8 * 31 + 7 = 0 then 48 else dAfter8 L z (8 * 31 + 7 - 1)) = _ from ind 255 le_rfl] at dp
  have bit : ∀ i < 7, dpb8 L z 31 7 i = (cnt (nacc (sbyte8 L z) 255)).testBit i := fun i hi => by
    rw [← dp, testBit_bval]; simp [hi]
  have two : cnt (nacc (sbyte8 L z) 255) = 0 ∨ cnt (nacc (sbyte8 L z) 255) = 127 := by
    rw [nacc_succ] at hn; unfold cnt; split_ifs at hn ⊢ <;> omega
  intro i hi
  rw [rowB_iff L z (by omega) (by omega) hi, c7, dp]
  generalize bval (fun i => (z (L.xofW (1 + 31))).getLsbD (8 * 7 + i)) 8 = S at hb ⊢
  have b0 := bit 0; have b1 := bit 1; have b2 := bit 2; have b3 := bit 3; have b4 := bit 4; have b5 := bit 5; have b6 := bit 6
  rcases two with e | e <;> rw [e] at b0 b1 b2 b3 b4 b5 b6 ⊢ <;> interval_cases i <;>
    simp only [bwb8, db8, b0, b1, b2, b3, b4, b5, b6, Nat.reduceAdd, Nat.reduceLT, forall_const] <;>
    first | decide | simpa using hb | (simp; decide) |
      simp [show Nat.testBit 127 6 = true by decide, show Nat.testBit 127 0 = true by decide]

theorem borrow_zero : ∀ (xs : List WordExpr) (c : Cx) (om : ℕ) (b : Option WordExpr),
    (∀ p ∈ (borrowP c xs om b).1, p.Ok z) → om < 2 ^ xs.length → val z 0 xs + bB z b ≤ om →
    (((borrowP c xs om b).2.getD (kc 0)).eval z).getLsbD 0 = false
  | [], _, _, none, _, _, _ => by simp [borrowP]
  | [], _, om, some e, _, ho, h => by
    simp only [val, bB, List.length_nil] at h ho
    simp only [borrowP, Option.getD_some]
    cases g : (e.eval z).getLsbD 0
    · rfl
    · rw [g] at h; simp at h; omega
  | x :: xs, c, om, none, hp, ho, h => by
    simp only [borrowP, val, bB, List.length_cons] at hp h ho ⊢
    refine borrow_zero xs c (om / 2) _ hp (by omega) ?_
    have hx := Bool.toNat_le ((x.eval z).getLsbD 0)
    split_ifs <;> simp only [bB] <;> omega
  | x :: xs, c, om, some e, hp, ho, h => by
    simp only [borrowP, List.length_cons] at hp ho ⊢
    refine borrow_zero xs _ (om / 2) _ (fun p hpm => hp p (List.mem_cons_of_mem _ hpm)) (by omega) ?_
    have h1 := hp _ (List.mem_cons_self ..) 0 (by unfold borrowOne; split_ifs <;> simp [mkP])
    simp only [val, bB] at h ⊢
    unfold borrowOne at h1 ⊢
    split_ifs at h1 ⊢ with hb <;> simp only [mkP] at h1 ⊢ <;> rw [h1] <;>
      simp only [bit_xor, bit_kc, zero_bit, show (1 : W).getLsbD 0 = true by decide] <;>
      generalize (x.eval z).getLsbD 0 = p at h ⊢ <;> generalize (e.eval z).getLsbD 0 = q at h ⊢ <;>
      cases p <;> cases q <;> simp at h ⊢ <;> omega

/-- At most 55 hints leave no borrow. -/
theorem last_borrow (h : ∀ x ∈ countList.dropLast, x.Ok z) (hw : hintCount z ≤ 55) : ∀ x ∈ countList, x.Ok z := by
  have hG : Slot.Good z countList.dropLast := h
  rw [countList, List.dropLast_concat, good_append] at hG
  obtain ⟨hcsa, hpk⟩ := hG
  have hp := pack_sem z _ hpk
  obtain ⟨-, hs⟩ := csaAll_sem z 0 _ _ hcsa
  have hhv := halve_sem z 6 (le_refl _) csaRun.1 num0 fun p hpm => hp p (List.mem_append_left _ hpm)
  have e1 : ∑ p ∈ Finset.range 64, F z p hintLanes = ∑ p ∈ Finset.range 64, val z p num0 :=
    Finset.sum_congr rfl fun p hp => by
      rw [← show wsum z p csaRun.2 = val z p num0 from wsum_heads z p _ csa_heads]
      unfold csaRun
      rw [hs p (Finset.mem_range.1 hp)]
      simp [wsum]
  rw [← hint_total, e1, show (64 : ℕ) = 2 ^ 6 by norm_num, ← hhv] at hw
  have hb := borrow_zero z halved.2.2 halved.1 55 none (fun p hpm => hp p (List.mem_append_right _ hpm))
    (by rw [halved_len.1]; norm_num) (by rw [bB, add_zero]; unfold halved; exact hw)
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact (List.mem_append.1 hx).elim (hcsa x) (hpk x)
  · rw [List.mem_singleton.1 hx, pushW_ok]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [chain]
      generalize (borrowP halved.1 halved.2.2 55 none).2.getD (kc 0) = e at hb ⊢
      simpa using hb
    · generalize chain.2.getD (kc 0) = e
      simp [BitVec.getLsbD_one, h0.ne']

end Aggregate.Full
