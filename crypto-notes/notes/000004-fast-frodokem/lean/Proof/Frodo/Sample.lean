import Proof.Frodo.Sums

/-!
# The sampler on words of 16 bits

`sample16 T r` is `sample_word` of `Spec/Frodo.lean` on words, and `samples_of` gives the
contract from it. The other lemmas give its two parts without a branch: the comparison of
`r >>> 1` with an entry of the table, `above`, and the sign, `signed`.
-/

namespace FrodoAsm.Frodo

/-- 1 where `t` is above `c`, and else 0. -/
def above (c t : BitVec 16) : BitVec 16 := if c.toNat < t.toNat then 1#16 else 0#16

/-- The number of the twelve entries `T i` that `r >>> 1` is above. -/
def count16 (T : Nat → BitVec 16) (r : BitVec 16) : BitVec 16 :=
  bsum 12 fun i => above (T i) (r >>> 1)

/-- `e`, negated where bit 0 of `r` is set. -/
def signed (r e : BitVec 16) : BitVec 16 := if r.getLsbD 0 then -e else e

/-- The sample of `r` under the table `T`. -/
def sample16 (T : Nat → BitVec 16) (r : BitVec 16) : BitVec 16 := signed r (count16 T r)

theorem getLsbD_zero_eq (r : BitVec 16) : r.getLsbD 0 = decide (r.toNat % 2 = 1) :=
  Nat.testBit_zero r.toNat

theorem toNat_half (r : BitVec 16) : (r >>> 1).toNat = r.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem ofInt_sample_word (table : List (BitVec 8)) (r : BitVec 16) :
    BitVec.ofInt 16 (sample_word table (r.toNat : Int)) = sample16 (w16 table) r := by
  have hc : BitVec.ofInt 16 (sum 12 fun i => if (r.toNat : Int) / 2 > word table i then 1 else 0) =
      count16 (w16 table) r := by
    rw [ofInt_sum]
    refine bsum_congr fun i _ => ?_
    rw [above, word_eq, toNat_half]
    by_cases h : (w16 table i).toNat < r.toNat / 2
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      rfl
  rw [sample_word, sample16, signed, getLsbD_zero_eq]
  by_cases h : r.toNat % 2 = 1
  · rw [ite_eq_right (by omega), decide_eq_true h, ite_eq_left rfl, BitVec.ofInt_neg, hc]
  · rw [ite_eq_left (by omega), decide_eq_false h, ite_eq_right Bool.false_ne_true, hc]

/-- `samples` from its equation of words. -/
theorem samples_of {table before after : List (BitVec 8)} (hlen : after.length = before.length)
    (h : ∀ i, i < before.length / 2 → w16 after i = sample16 (w16 table) (w16 before i)) :
    samples table before after := by
  refine ⟨hlen, fun i hi => ?_⟩
  apply word_eq_emod
  rw [h i hi, word_eq, ofInt_sample_word]

/-- An entry of a table of the contract is below `2 ^ 15`. -/
theorem toNat_w16_lt {table : List (BitVec 8)} {i : Nat} (h : word table i ≤ 32767) :
    (w16 table i).toNat < 32768 := by
  rw [word_eq] at h
  omega

/-! ## The comparison -/

def mask16 (b : Bool) : BitVec 16 := if b then BitVec.allOnes 16 else 0#16

/-- The mask of the comparison without a sign is `-above`. -/
theorem mask16_ult (c t : BitVec 16) : mask16 (decide (c.toNat < t.toNat)) = -above c t := by
  rw [mask16, above]
  by_cases h : c.toNat < t.toNat
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
    rfl
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h]
    rfl

/-- The signed comparison of an entry and `r >>> 1` is the comparison without a sign. -/
theorem toInt_lt_half {c : BitVec 16} (hc : c.toNat < 32768) (r : BitVec 16) :
    c.toInt < (r >>> 1).toInt ↔ c.toNat < (r >>> 1).toNat := by
  have hr := r.isLt
  have ht := toNat_half r
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  omega

/-- The mask of the signed comparison, of `VPCMPGTW`, is `-above`. -/
theorem mask16_slt {c : BitVec 16} (hc : c.toNat < 32768) (r : BitVec 16) :
    mask16 (decide (c.toInt < (r >>> 1).toInt)) = -above c (r >>> 1) := by
  rw [← mask16_ult, decide_eq_decide.mpr (toInt_lt_half hc r)]

/-- `r` is above `2 * c + 1` where `r >>> 1` is above `c`, so a comparison without a sign needs
no shift of `r`. -/
theorem above_double {c : BitVec 16} (hc : c.toNat < 32768) (r : BitVec 16) :
    above (c + c + 1#16) r = above c (r >>> 1) := by
  have h : (c + c + 1#16).toNat < r.toNat ↔ c.toNat < (r >>> 1).toNat := by
    rw [toNat_half, BitVec.toNat_add, BitVec.toNat_add]
    show ((c.toNat + c.toNat) % 65536 + 1) % 65536 < r.toNat ↔ _
    omega
  simp only [above, h]

/-- A word shifted right by 15 bits with its sign is the mask of its top bit. -/
theorem sshiftRight_15 (x : BitVec 16) : x.sshiftRight 15 = mask16 (x.getLsbD 15) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (mask16 (x.getLsbD 15)).getLsbD i = x.getLsbD 15 := by
    cases x.getLsbD 15
    · exact BitVec.getLsbD_zero
    · exact BitVec.getLsbD_allOnes.trans (decide_eq_true hi)
  rw [hm, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h : i = 0
  · subst h
    simp
  · have h1 : ¬ 15 + i < 16 := by omega
    have h2 : ¬ 16 ≤ i := by omega
    simp [h1, h2]

theorem count16_eq (T : Nat → BitVec 16) (r : BitVec 16) :
    count16 T r =
      above (T 0) (r >>> 1) + above (T 1) (r >>> 1) + above (T 2) (r >>> 1) +
        above (T 3) (r >>> 1) + above (T 4) (r >>> 1) + above (T 5) (r >>> 1) +
        above (T 6) (r >>> 1) + above (T 7) (r >>> 1) + above (T 8) (r >>> 1) +
        above (T 9) (r >>> 1) + above (T 10) (r >>> 1) + above (T 11) (r >>> 1) := by
  rw [count16, bsum_succ, bsum_succ, bsum_succ, bsum_succ, bsum_eight]

/-- The masks added up are the count negated. -/
theorem neg_count16 (T : Nat → BitVec 16) (r : BitVec 16) :
    -count16 T r = bsum 12 fun i => -above (T i) (r >>> 1) :=
  neg_bsum _ _

/-! ## The sign -/

/-- The mask of bit 0, by two shifts. -/
theorem sign_shifts (r : BitVec 16) : (r <<< 15).sshiftRight 15 = mask16 (r.getLsbD 0) := by
  rw [sshiftRight_15]
  simp

theorem and_one (r : BitVec 16) : r &&& 1#16 = if r.getLsbD 0 then 1#16 else 0#16 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases r.getLsbD 0 <;> rfl

/-- The mask of bit 0, by a negation. -/
theorem sign_neg (r : BitVec 16) : -(r &&& 1#16) = mask16 (r.getLsbD 0) := by
  rw [and_one]
  cases r.getLsbD 0 <;> rfl

theorem xor_ones (e : BitVec 16) : e ^^^ BitVec.allOnes 16 = -e - 1#16 := by
  rw [BitVec.xor_allOnes, BitVec.not_eq_neg_add]

/-- The sign by an addition and an exclusive or of the mask, so that the count can start from the
mask. -/
theorem signed_add_xor (r e : BitVec 16) :
    (mask16 (r.getLsbD 0) + e) ^^^ mask16 (r.getLsbD 0) = signed r e := by
  rw [signed, mask16]
  cases r.getLsbD 0
  · simp
  · rw [ite_eq_left rfl, ite_eq_left rfl, xor_ones, ← BitVec.neg_one_eq_allOnes]
    bv_omega

/-! ## A lane of each sampler -/

/-- A lane of `VPCMPGTW`. -/
abbrev gt_mask (a b : BitVec 16) : BitVec 16 := if a.toInt > b.toInt then 0xffff else 0

/-- A lane of `CMHI`. -/
abbrev hi_mask (a b : BitVec 16) : BitVec 16 :=
  -BitVec.ofNat 16 (decide (a.toNat > b.toNat)).toNat

/-- `VPCMPGTW` of `r >>> 1` and an entry. -/
theorem gt_mask_half {c : BitVec 16} (hc : c.toNat < 32768) (r : BitVec 16) :
    gt_mask (r >>> 1) c = -above c (r >>> 1) := by
  rw [← mask16_slt hc, mask16]
  simp only [gt_mask, decide_eq_true_eq, gt_iff_lt]
  rfl

/-- `CMHI` of `r` and `2 c + 1`. -/
theorem hi_mask_double {c : BitVec 16} (hc : c.toNat < 32768) (r : BitVec 16) :
    hi_mask r (c + c + 1#16) = -above c (r >>> 1) := by
  rw [← above_double hc, hi_mask, above]
  by_cases h : (c + c + 1#16).toNat < r.toNat
  · rw [decide_eq_true h, ite_eq_left h]
    rfl
  · rw [decide_eq_false h, ite_eq_right h]
    rfl

/-- The sample from the sum of twelve signed masks: the mask of the sign less the sum, and the
mask again by an exclusive or. -/
theorem sample16_gt_masks {T : Nat → BitVec 16} (hT : ∀ i, i < 12 → (T i).toNat < 32768)
    (r : BitVec 16) :
    ((r <<< 15).sshiftRight 15 - bsum 12 fun i => gt_mask (r >>> 1) (T i)) ^^^
      (r <<< 15).sshiftRight 15 = sample16 T r := by
  rw [bsum_congr fun i hi => gt_mask_half (hT i hi) r, ← neg_count16, sign_shifts, BitVec.sub_neg,
    signed_add_xor, sample16]

/-- The same with the sum written out. -/
theorem sample16_gt_masks' {T : Nat → BitVec 16} (hT : ∀ i, i < 12 → (T i).toNat < 32768)
    (r : BitVec 16) :
    ((r <<< 15).sshiftRight 15 -
      (gt_mask (r >>> 1) (T 0) + gt_mask (r >>> 1) (T 1) + gt_mask (r >>> 1) (T 2) +
        gt_mask (r >>> 1) (T 3) + gt_mask (r >>> 1) (T 4) + gt_mask (r >>> 1) (T 5) +
        gt_mask (r >>> 1) (T 6) + gt_mask (r >>> 1) (T 7) + gt_mask (r >>> 1) (T 8) +
        gt_mask (r >>> 1) (T 9) + gt_mask (r >>> 1) (T 10) + gt_mask (r >>> 1) (T 11))) ^^^
      (r <<< 15).sshiftRight 15 = sample16 T r := by
  rw [← sample16_gt_masks hT, bsum_succ, bsum_succ, bsum_succ, bsum_succ, bsum_eight]

/-- The sample from twelve masks without a sign, each taken from the mask of the sign in turn,
and the mask again by an exclusive or. `c i` is twice entry `i`, plus one. -/
theorem sample16_hi_masks {T c : Nat → BitVec 16} (hT : ∀ i, i < 12 → (T i).toNat < 32768)
    (hc : ∀ i, i < 12 → c i = T i + T i + 1#16) (r : BitVec 16) :
    (0#16 - (r &&& 1#16) - hi_mask r (c 0) - hi_mask r (c 1) - hi_mask r (c 2) - hi_mask r (c 3) -
        hi_mask r (c 4) - hi_mask r (c 5) - hi_mask r (c 6) - hi_mask r (c 7) -
        hi_mask r (c 8) - hi_mask r (c 9) - hi_mask r (c 10) - hi_mask r (c 11)) ^^^
      (0#16 - (r &&& 1#16)) = sample16 T r := by
  have h : ∀ i, i < 12 → hi_mask r (c i) = -above (T i) (r >>> 1) := fun i hi => by
    rw [hc i hi, hi_mask_double (hT i hi)]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide),
    h 10 (by decide), h 11 (by decide), BitVec.zero_sub, sign_neg, sample16, ← signed_add_xor,
    count16_eq]
  simp only [BitVec.sub_neg, BitVec.add_assoc]

end FrodoAsm.Frodo
