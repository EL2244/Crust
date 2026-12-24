import Aggregate.Circuit.Proof.Ball.Sem
import Aggregate.Circuit.Proof.BallBase.Bits
import Aggregate.Circuit.Proof.BallBase.Count

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ

variable (L : SibLayout8) (z : ℕ → W)

def dpExpr8 (v : ℕ) : WordExpr :=
  ((dn L v).mask (ones >>> 8)).rot 8 ^^^ (if v = 0 then kc 48 else ((dn L (v - 1)).mask (0xff#64 <<< 56)).rot 8)

def cinExpr8 (v : ℕ) : WordExpr := ((wd (L.cwW v)).mask (0x7f#64 * B0)).rot 1

def bwExpr8 (v : ℕ) : WordExpr := dpExpr8 L v ^^^ dn L v

def rowA8 (v : ℕ) : AndW :=
  ((wd (L.xofW (1 + v)) ^^^ cinExpr8 L v).mask ones, ((dpExpr8 L v).mask (0x3f#64 * B0) ^^^ cinExpr8 L v).mask ones,
    (wd (L.cwW v) ^^^ cinExpr8 L v).mask ones, ones)

def rowB8 (v : ℕ) : AndW :=
  (((bwExpr8 L v).mask (0x3f#64 * B0) ^^^ ((wd (L.cwW v)).mask (0x80#64 * B0)).rot (-1) ^^^ kc (0x40#64 * B0)).mask
      (0x7f#64 * B0),
    (dpExpr8 L v ^^^ kc ones).mask (0x7f#64 * B0),
    (((bwExpr8 L v).mask (0x7e#64 * B0)).rot (-1) ^^^ ((bwExpr8 L v).mask B0).rot 6).mask (0x7f#64 * B0),
    0x7f#64 * B0)

theorem step1Word_eq8 (acc : List AndW) (v : ℕ) : step1Word L acc v = acc ++ [rowA8 L v, rowB8 L v] := by
  simp only [step1Word, push, rowA8, rowB8, dpExpr8, cinExpr8, bwExpr8, List.append_assoc, List.cons_append,
    List.nil_append]

theorem step1_eq8 : step1 L = (List.range 32).flatMap fun v => [rowA8 L v, rowB8 L v] := by
  unfold step1
  rw [show step1Word L = fun acc v => acc ++ [rowA8 L v, rowB8 L v] from funext fun acc => funext fun v =>
    step1Word_eq8 L acc v, foldl_append_flatMap]
  simp

theorem rowA8_mem {v : ℕ} (hv : v < 32) : rowA8 L v ∈ step1 L := by
  rw [step1_eq8]; exact List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, by simp⟩

theorem rowB8_mem {v : ℕ} (hv : v < 32) : rowB8 L v ∈ step1 L := by
  rw [step1_eq8]; exact List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, by simp⟩

def dpb8 (v q i : ℕ) : Bool :=
  if q = 0 then (if v = 0 then (48#64).getLsbD i else db8 L z (v - 1) 7 i) else db8 L z v (q - 1) i

theorem dn_bit8 {v : ℕ} (hv : v < 32) {p : ℕ} (hp : p < 64) :
    ((dn L v).eval z).getLsbD p = db8 L z v (p / 8) (p % 8) := by
  unfold dn db8
  by_cases h31 : v < 31
  · rw [if_pos h31]
    have : v ≠ 31 := by omega
    interval_cases p <;> simp [B0, this]
  · rw [if_neg h31]
    obtain rfl : v = 31 := by omega
    interval_cases p <;> simp [B0]

theorem dp_bit8 {v : ℕ} (hv : v < 32) {p : ℕ} (hp : p < 64) :
    ((dpExpr8 L v).eval z).getLsbD p = dpb8 L z v (p / 8) (p % 8) := by
  have h1 : ∀ p' (hp' : p' < 64), ((dn L v).eval z)[p'] = db8 L z v (p' / 8) (p' % 8) :=
    fun p' hp' => by rw [← BitVec.getLsbD_eq_getElem]; exact dn_bit8 L z hv hp'
  unfold dpExpr8 dpb8
  by_cases h0 : v = 0
  · subst h0
    rw [gb_xor, gb_rot _ _ _ _ hp]
    interval_cases p <;> simp [h1, ones]
  · have h2 : ∀ p' (hp' : p' < 64), ((dn L (v - 1)).eval z)[p'] = db8 L z (v - 1) (p' / 8) (p' % 8) :=
      fun p' hp' => by rw [← BitVec.getLsbD_eq_getElem]; exact dn_bit8 L z (by omega) hp'
    rw [if_neg h0, gb_xor, gb_rot _ _ _ _ hp, gb_rot _ _ _ _ hp]
    interval_cases p <;> simp [h1, h2, h0, ones]

theorem cin_bit8 (v : ℕ) {p : ℕ} (hp : p < 64) :
    ((cinExpr8 L v).eval z).getLsbD p = (if p % 8 = 0 then false else (z (L.cwW v)).getLsbD (p - 1)) := by
  rw [cinExpr8, gb_rot _ _ _ _ hp]
  interval_cases p <;> simp [B0]

def cinb8 (v p : ℕ) : Bool := if p % 8 = 0 then false else (z (L.cwW v)).getLsbD (p - 1)

theorem rowA8_bit {v : ℕ} (hv : v < 32) (h : (rowA8 L v).Ok z) {p : ℕ} (hp : p < 64) :
    (((z (L.xofW (1 + v))).getLsbD p ^^ cinb8 L z v p) &&
      ((decide (p % 8 < 6) && dpb8 L z v (p / 8) (p % 8)) ^^ cinb8 L z v p)) =
      ((z (L.cwW v)).getLsbD p ^^ cinb8 L z v p) := by
  have := (AndW.ok_push_iff (wd (L.xofW (1 + v)) ^^^ cinExpr8 L v)
    ((dpExpr8 L v).mask (0x3f#64 * B0) ^^^ cinExpr8 L v) (wd (L.cwW v) ^^^ cinExpr8 L v) ones z).1 h p hp
    (by rw [ones, BitVec.getLsbD_allOnes]; simp [hp])
  rw [gb_xor, gb_xor, gb_xor, gb_mask, gb_wd, gb_wd, cin_bit8 L z v hp, dp_bit8 L z hv hp, c3f_bit hp] at this
  rw [cinb8, ← this, Bool.and_comm (decide _)]

theorem bw_bit8 {v : ℕ} (hv : v < 32) {p : ℕ} (hp : p < 64) :
    ((bwExpr8 L v).eval z)[p] = (dpb8 L z v (p / 8) (p % 8) ^^ db8 L z v (p / 8) (p % 8)) := by
  rw [← BitVec.getLsbD_eq_getElem, bwExpr8, gb_xor, dp_bit8 L z hv hp, dn_bit8 L z hv hp]

theorem dp_bit8' {v : ℕ} (hv : v < 32) {p : ℕ} (hp : p < 64) :
    ((dpExpr8 L v).eval z)[p] = dpb8 L z v (p / 8) (p % 8) := by
  rw [← BitVec.getLsbD_eq_getElem, dp_bit8 L z hv hp]

def bwb8 (v q i : ℕ) : Bool := dpb8 L z v q i ^^ db8 L z v q i

theorem rowB8_bit {v : ℕ} (hv : v < 32) (h : (rowB8 L v).Ok z) {q i : ℕ} (hq : q < 8) (hi : i < 7) :
    ((if i < 6 then bwb8 L z v q i else !(z (L.cwW v)).getLsbD (8 * q + 7)) && !dpb8 L z v q i) =
      (if i < 6 then bwb8 L z v q (i + 1) else bwb8 L z v q 0) := by
  have hp : 8 * q + i < 64 := by omega
  have := (AndW.ok_push_iff
    ((bwExpr8 L v).mask (0x3f#64 * B0) ^^^ ((wd (L.cwW v)).mask (0x80#64 * B0)).rot (-1) ^^^ kc (0x40#64 * B0))
    (dpExpr8 L v ^^^ kc ones)
    (((bwExpr8 L v).mask (0x7e#64 * B0)).rot (-1) ^^^ ((bwExpr8 L v).mask B0).rot 6) (0x7f#64 * B0) z).1 h
    (8 * q + i) hp (by rw [c7f_bit hp]; simp; omega)
  have hb := fun p' (hp' : p' < 64) => bw_bit8 L z hv hp'
  have hd := fun p' (hp' : p' < 64) => dp_bit8' L z hv hp'
  simp only [gb_xor, gb_rot _ _ _ _ hp] at this
  unfold bwb8
  interval_cases q <;> interval_cases i <;> simp [B0, ones, hb, hd] at this ⊢ <;> exact this

theorem dpb8_seven (v q : ℕ) : dpb8 L z v q 7 = false := by
  unfold dpb8 db8; split_ifs <;> simp

theorem byte_step8 {v q : ℕ} (hv : v < 32) (hq : q < 8) (hA : (rowA8 L v).Ok z) (hB : (rowB8 L v).Ok z) :
    bval (db8 L z v q) 7 =
      if bval (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) 8 + bval (dpb8 L z v q) 7 % 64 < 256 ∧
          bval (dpb8 L z v q) 7 < 64
      then (bval (dpb8 L z v q) 7 + 127) % 128 else bval (dpb8 L z v q) 7 := by
  set S := bval (fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) 8 with hS
  set Dp := bval (dpb8 L z v q) 7 with hDp
  set c : ℕ → Bool := fun i => (z (L.cwW v)).getLsbD (8 * q + i) with hc
  have hrow : ∀ i < 8, (((fun i => (z (L.xofW (1 + v))).getLsbD (8 * q + i)) i ^^ (if i = 0 then false else c (i - 1))) &&
      ((fun i => decide (i < 6) && dpb8 L z v q i) i ^^ (if i = 0 then false else c (i - 1)))) =
      (c i ^^ (if i = 0 then false else c (i - 1))) := by
    intro i hi
    have hp : 8 * q + i < 64 := by omega
    have := rowA8_bit L z hv hA hp
    have e1 : (8 * q + i) / 8 = q := by omega
    have e2 : (8 * q + i) % 8 = i := by omega
    rw [e1, e2] at this
    have e3 : cinb8 L z v (8 * q + i) = (if i = 0 then false else c (i - 1)) := by
      unfold cinb8; rw [e2]; split_ifs with h0
      · rfl
      · simp only [hc]; congr 1; omega
    rw [e3] at this
    exact this
  have hcar := carry_of_rows _ _ c hrow
  have h7 := hcar 7 (by omega)
  rw [bval_mod64 _ (dpb8_seven L z v q)] at h7
  have hS8 : S < 256 := bval_lt _ 8
  have hD7 : Dp < 128 := bval_lt _ 7
  have hc7 : c 7 = decide (256 ≤ S + Dp % 64) := by
    rw [h7]
    exact Arith.carry7 ⟨S, hS8⟩ ⟨Dp % 64, Nat.mod_lt _ (by norm_num)⟩
  set acc := (!c 7 && !dpb8 L z v q 6) with hacc
  have hdpb : ∀ i < 7, Dp.testBit i = dpb8 L z v q i := fun i hi => by rw [hDp, testBit_bval]; simp [hi]
  have hbw : ∀ i < 7, bwb8 L z v q i = Arith.borrow Dp acc i := by
    intro i hi
    induction i with
    | zero =>
      have := rowB8_bit L z hv hB hq (show 6 < 7 by omega)
      simp only [show ¬ (6 < 6) by omega, if_false] at this
      rw [← this, Arith.borrow]
    | succ i ih =>
      have := rowB8_bit L z hv hB hq (show i < 7 by omega)
      simp only [show i < 6 by omega, if_true] at this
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

theorem dpb8_val {v q : ℕ} (hv : v < 32) (hq : q < 8) :
    bval (dpb8 L z v q) 7 = if 8 * v + q = 0 then 48 else dAfter8 L z (8 * v + q - 1) := by
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hv0 : v = 0
    · subst hv0
      have : dpb8 L z 0 0 = fun i => (48#64).getLsbD i := funext fun i => by simp [dpb8]
      rw [this, bval48]; rfl
    · have : dpb8 L z v 0 = db8 L z (v - 1) 7 := funext fun i => by simp [dpb8, hv0]
      rw [this, if_neg (by omega), dAfter8]
      have e1 : (8 * v + 0 - 1) / 8 = v - 1 := by omega
      have e2 : (8 * v + 0 - 1) % 8 = 7 := by omega
      rw [e1, e2]
  · have : dpb8 L z v q = db8 L z v (q - 1) := funext fun i => by simp [dpb8, hq0]
    rw [this, if_neg (by omega), dAfter8]
    have e1 : (8 * v + q - 1) / 8 = v := by omega
    have e2 : (8 * v + q - 1) % 8 = q - 1 := by omega
    rw [e1, e2]

theorem dAfter8_step (h1 : ∀ x ∈ step1 L, x.Ok z) {k : ℕ} (hk : k < 256) :
    dAfter8 L z k = stepF (if k = 0 then 48 else dAfter8 L z (k - 1)) (sbyte8 L z k) := by
  have hv : k / 8 < 32 := by omega
  have hq : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have := byte_step8 L z hv hq (h1 _ (rowA8_mem L hv)) (h1 _ (rowB8_mem L hv))
  have ek : 8 * (k / 8) + k % 8 = k := by omega
  rw [dpb8_val L z hv hq, ek] at this
  unfold dAfter8 sbyte8 stepF
  exact this

theorem counter_ind8 (h1 : ∀ x ∈ step1 L, x.Ok z) :
    ∀ k ≤ 256, (if k = 0 then 48 else dAfter8 L z (k - 1)) = cnt (nacc (sbyte8 L z) k) := by
  intro k hk
  induction k with
  | zero => simp [cnt, nacc]
  | succ k ih =>
    have ih := ih (by omega)
    rw [if_neg (by omega), Nat.add_sub_cancel, dAfter8_step L z h1 (by omega), ih]
    have hb : sbyte8 L z k < 256 := bval_lt _ 8
    have hn := nacc_le (sbyte8 L z) k
    rw [nacc_succ]
    unfold stepF cnt
    split_ifs <;> omega

theorem dAfter8_last : dAfter8 L z 255 = 127 := by
  simp [dAfter8, db8, bval, Finset.sum_range_succ]

theorem counter_sound8 : CounterSound8 := by
  intro L z h1
  have hind := counter_ind8 L z h1
  refine ⟨fun k hk => ?_, ?_⟩
  · have := hind (k + 1) (by omega)
    rw [if_neg (by omega), Nat.add_sub_cancel] at this
    rw [this, cnt]
  · have := hind 256 le_rfl
    rw [if_neg (by omega), show 256 - 1 = 255 from rfl, dAfter8_last, cnt] at this
    have hn := nacc_le (sbyte8 L z) 256
    split_ifs at this with h <;> omega

end Aggregate.Circuit.Rounds.Circ.Ball8
