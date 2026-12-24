import NistP.Scalar.TableScan
import NistP.Scalar.RecodeThm

/-!
# Masks, selections and table lookups do what they are meant to do
-/
namespace NistP

variable {w : ℕ}

theorem getLsbD_maskOf (s : Bool) (i : ℕ) : (maskOf w s).getLsbD i = (s && decide (i < w)) := by
  cases s
  · simp [maskOf]
  · rw [maskOf, ite_eq_left rfl, BitVec.getLsbD_allOnes]; simp

theorem ushift63 (y : BitVec 64) : y >>> 63 = if y.msb then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have := y.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  by_cases h : 2 ^ (64 - 1) ≤ y.toNat
  · simp only [h, decide_true, ite_true]; simp; omega
  · simp only [h, decide_false]; simp; omega

theorem msb_or_neg (x : BitVec 64) : (x ||| -x).msb = decide (x ≠ 0) := by
  have := x.isLt
  rw [BitVec.msb_or, BitVec.msb_eq_decide, BitVec.msb_eq_decide, BitVec.toNat_neg]
  by_cases h : x = 0
  · subst h; decide
  · have h' : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    simp only [ne_eq, h, not_false_eq_true, decide_true, Bool.or_eq_true, decide_eq_true_eq]
    omega

/-- STATUS: `((x | -x) >> 63) ^ 1` is 1 for `x = 0` and 0 otherwise. -/
theorem isZeroBit_eq (x : BitVec 64) : isZeroBit x = if x = 0 then 1#64 else 0#64 := by
  rw [isZeroBit, ushift63, msb_or_neg]
  by_cases h : x = 0#64 <;> simp [h]

theorem neg_bit (b : Bool) : -(if b then 1#64 else 0#64) = maskOf 64 b := by
  cases b <;> decide

/-- STATUS: `((x | -x) >> 63) - 1` is the mask of `x = 0`. -/
theorem isZeroMask_eq (x : BitVec 64) : isZeroMask x = maskOf 64 (decide (x = 0)) := by
  rw [isZeroMask, ushift63, msb_or_neg]
  by_cases h : x = 0#64 <;> simp [h, maskOf]

theorem sshift63 (y : BitVec 64) : y.sshiftRight 63 = maskOf 64 y.msb := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, getLsbD_maskOf]
  have h0 : ¬ 64 ≤ i := by omega
  by_cases h : 63 + i < 64
  · have : i = 0 := by omega
    subst this
    rw [BitVec.msb_eq_getLsbD_last]
    simp
  · simp [h, h0, hi]

/-- STATUS: `((a ^ b) - 1) >> 63` (arithmetic shift) is the mask of `a = b` if `a ^ b < 2 ^ 63`. -/
theorem eqMask_eq (a b : BitVec 64) (h : (a ^^^ b).toNat < 2 ^ 63) :
    eqMask a b = maskOf 64 (decide (a = b)) := by
  rw [eqMask, sshift63]
  congr 1
  rw [BitVec.msb_eq_decide, BitVec.toNat_sub]
  by_cases e : a = b
  · subst e; simp
  · have : (a ^^^ b).toNat ≠ 0 := fun h0 =>
      e (BitVec.xor_eq_zero_iff.1 (BitVec.eq_of_toNat_eq h0))
    simp only [e, decide_false, decide_eq_false_iff_not]
    have : (1#64).toNat = 1 := rfl
    omega

theorem eqMask_ofNat {i j : ℕ} (hi : i < 2 ^ 63) (hj : j < 2 ^ 63) :
    eqMask (BitVec.ofNat 64 j) (BitVec.ofNat 64 i) = maskOf 64 (decide (j = i)) := by
  have e1 : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  rw [eqMask_eq _ _ (by rw [BitVec.toNat_xor, e1, e2]; exact Nat.xor_lt_two_pow hj hi)]
  congr 1
  simp only [decide_eq_decide]
  exact ⟨fun h => by rw [← e1, ← e2, h], fun h => by rw [h]⟩

/-- STATUS: `a ^ (m & (a ^ b))` selects `b` under the mask of all ones and `a` under zero. -/
theorem selectXor_mask (a b : BitVec w) (s : Bool) :
    selectXor a b (maskOf w s) = if s then b else a := by
  cases s <;> simp [selectXor, maskOf, ← BitVec.xor_assoc]

/-- STATUS: `(a & ~m) | (b & m)` selects in the same way. -/
theorem selectOr_mask (a b : BitVec w) (s : Bool) :
    selectOr a b (maskOf w s) = if s then b else a := by
  cases s <;> simp [selectOr, maskOf]

/-- STATUS: `(x ^ m) - m` negates under the mask of all ones. -/
theorem condNeg_mask (x : BitVec w) (s : Bool) :
    condNeg x (maskOf w s) = if s then -x else x := by
  cases s
  · simp [condNeg, maskOf]
  · simp only [condNeg, maskOf, ite_true, BitVec.xor_allOnes, BitVec.neg_eq_not_add,
      BitVec.sub_eq_add_neg]
    simp

theorem or_and_mask (a x : BitVec w) (s : Bool) :
    a ||| (maskOf w s &&& x) = if s then a ||| x else a := by
  cases s <;> simp [maskOf]

section Scan
variable {mask : ℕ → BitVec w} {i : ℕ}

theorem scanOr_past : ∀ (ts : List (BitVec w)) (j : ℕ) (acc : BitVec w), i < j →
    (∀ l, j ≤ l → l < j + ts.length → mask l = maskOf w (decide (l = i))) →
    scanOr mask j acc ts = acc
  | [], _, _, _, _ => rfl
  | t :: ts, j, acc, hj, hm => by
    rw [scanOr, hm j le_rfl (by simp), or_and_mask, ite_eq_right (by simp; omega)]
    exact scanOr_past ts (j + 1) acc (by omega) fun l h1 h2 => hm l (by omega) (by simp; omega)

theorem scanOr_from : ∀ (ts : List (BitVec w)) (j : ℕ) (acc : BitVec w) (_ : j ≤ i)
    (h : i - j < ts.length),
    (∀ l, j ≤ l → l < j + ts.length → mask l = maskOf w (decide (l = i))) →
    scanOr mask j acc ts = acc ||| ts[i - j]
  | [], _, _, _, h, _ => by simp at h
  | t :: ts, j, acc, hj, h, hm => by
    have hm' : ∀ l, j + 1 ≤ l → l < j + 1 + ts.length → mask l = maskOf w (decide (l = i)) :=
      fun l h1 h2 => hm l (by omega) (by simp; omega)
    rw [scanOr, hm j le_rfl (by simp), or_and_mask]
    by_cases e : j = i
    · subst e
      rw [ite_eq_left (by simp), scanOr_past ts (j + 1) _ (by omega) hm']; simp
    · rw [ite_eq_right (by simpa using e),
        scanOr_from ts (j + 1) acc (by omega) (by simp at h; omega) hm']
      have : i - j = (i - (j + 1)) + 1 := by omega
      simp [this]

/-- STATUS: The scan that ORs all entries, each ANDed with the mask "this is entry `i`", gives entry
`i`. -/
theorem scanOr_eq (ts : List (BitVec w)) (h : i < ts.length)
    (hm : ∀ l < ts.length, mask l = maskOf w (decide (l = i))) :
    scanOr mask 0 0#w ts = ts[i] := by
  rw [scanOr_from ts 0 _ (Nat.zero_le _) h fun l _ h2 => hm l (by omega)]; simp

/-- If no mask is set (a zero digit), the scan gives zero. -/
theorem scanOr_none : ∀ (ts : List (BitVec w)) (j : ℕ) (acc : BitVec w),
    (∀ l, j ≤ l → l < j + ts.length → mask l = 0#w) → scanOr mask j acc ts = acc
  | [], _, _, _ => rfl
  | t :: ts, j, acc, hm => by
    rw [scanOr, hm j le_rfl (by simp)]
    simpa using scanOr_none ts (j + 1) acc fun l h1 h2 => hm l (by omega) (by simp; omega)

theorem scanSel_from : ∀ (ts : List (BitVec w)) (j : ℕ) (acc : BitVec w),
    (∀ l, j ≤ l → l < j + ts.length → mask l = maskOf w (decide (l = i))) →
    scanSel mask j acc ts = if j ≤ i then ts.getD (i - j) acc else acc
  | [], _, _, _ => by simp [scanSel]
  | t :: ts, j, acc, hm => by
    rw [scanSel, hm j le_rfl (by simp), selectXor_mask,
      scanSel_from ts (j + 1) _ fun l h1 h2 => hm l (by omega) (by simp; omega)]
    rcases lt_trichotomy j i with h | h | h
    · have : i - j = (i - (j + 1)) + 1 := by omega
      simp [h.ne, h.le, Nat.succ_le_of_lt h, this]
    · subst h; simp
    · simp [h.ne', not_le.2 h, not_le.2 (Nat.lt_succ_of_lt h)]

/-- STATUS: The scan that selects entry after entry under the mask "this is entry `i`" gives entry
`i`, whatever it starts from. -/
theorem scanSel_eq (ts : List (BitVec w)) (acc : BitVec w) (h : i < ts.length)
    (hm : ∀ l < ts.length, mask l = maskOf w (decide (l = i))) :
    scanSel mask 0 acc ts = ts[i] := by
  rw [scanSel_from ts 0 _ fun l _ h2 => hm l (by omega)]; simp [h]

theorem zipWith_left {α : Type*} : ∀ {a t : List α}, a.length = t.length →
    List.zipWith (fun x _ => x) a t = a
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | x :: a, _ :: t, h => by simp [zipWith_left (a := a) (t := t) (by simpa using h)]

theorem zipWith_right {α : Type*} : ∀ {a t : List α}, a.length = t.length →
    List.zipWith (fun _ y => y) a t = t
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, _ :: t, h => by simp [zipWith_right (a := a) (t := t) (by simpa using h)]

theorem scanSelWords_from {len : ℕ} : ∀ (ts : List (List (BitVec w))) (j : ℕ)
    (acc : List (BitVec w)), acc.length = len → (∀ t ∈ ts, t.length = len) →
    (∀ l, j ≤ l → l < j + ts.length → mask l = maskOf w (decide (l = i))) →
    scanSelWords mask j acc ts = if j ≤ i then ts.getD (i - j) acc else acc
  | [], _, _, _, _, _ => by simp [scanSelWords]
  | t :: ts, j, acc, ha, hl, hm => by
    have ht : acc.length = t.length := by rw [ha, hl t (by simp)]
    rw [scanSelWords, hm j le_rfl (by simp),
      scanSelWords_from ts (j + 1) _ (by simp [← ht, ha]) (fun t h => hl t (by simp [h]))
        fun l h1 h2 => hm l (by omega) (by simp; omega)]
    simp only [selectXor_mask]
    rcases lt_trichotomy j i with h | h | h
    · have : i - j = (i - (j + 1)) + 1 := by omega
      simp [h.ne, h.le, Nat.succ_le_of_lt h, this, zipWith_left ht]
    · subst h; simp [zipWith_right ht]
    · simp [h.ne', not_le.2 h, not_le.2 (Nat.lt_succ_of_lt h), zipWith_left ht]

/-- STATUS: The selecting scan over entries of several words gives entry `i`. -/
theorem scanSelWords_eq {len : ℕ} (ts : List (List (BitVec w))) (acc : List (BitVec w))
    (ha : acc.length = len) (hl : ∀ t ∈ ts, t.length = len) (h : i < ts.length)
    (hm : ∀ l < ts.length, mask l = maskOf w (decide (l = i))) :
    scanSelWords mask 0 acc ts = ts[i] := by
  rw [scanSelWords_from ts 0 _ ha hl fun l _ h2 => hm l (by omega)]; simp [h]

theorem zipWith_zero_or : ∀ (t : List (BitVec w)),
    List.zipWith (fun a x => a ||| x) (List.replicate t.length 0#w) t = t
  | [] => rfl
  | x :: t => by simp [List.replicate_succ, zipWith_zero_or t]

theorem scanOrWords_from {len : ℕ} : ∀ (ts : List (List (BitVec w))) (j : ℕ)
    (acc : List (BitVec w)), acc.length = len → (∀ t ∈ ts, t.length = len) →
    (j ≤ i → acc = List.replicate len 0#w) →
    (∀ l, j ≤ l → l < j + ts.length → mask l = maskOf w (decide (l = i))) →
    scanOrWords mask j acc ts = if j ≤ i then ts.getD (i - j) acc else acc
  | [], _, _, _, _, _, _ => by simp [scanOrWords]
  | t :: ts, j, acc, ha, hl, hz, hm => by
    have ht' : t.length = len := hl t (by simp)
    have ht : acc.length = t.length := by rw [ha, ht']
    rw [scanOrWords, hm j le_rfl (by simp)]
    simp only [or_and_mask]
    have hrec := fun a h1 h2 => scanOrWords_from ts (j + 1) a h1 (fun t h => hl t (by simp [h])) h2
      fun l h1 h2 => hm l (by omega) (by simp; omega)
    rcases lt_trichotomy j i with h | h | h
    · have : i - j = (i - (j + 1)) + 1 := by omega
      simp only [h.ne, decide_false, Bool.false_eq_true, ite_false, zipWith_left ht]
      rw [hrec acc ha fun _ => hz h.le]
      simp [h.le, Nat.succ_le_of_lt h, this]
    · subst h
      simp only [decide_true, ite_true]
      rw [hz le_rfl, ← ht', zipWith_zero_or, hrec t ht' (by omega)]
      simp
    · simp only [h.ne', decide_false, Bool.false_eq_true, ite_false, zipWith_left ht]
      rw [hrec acc ha (by omega)]
      simp [not_le.2 h, not_le.2 (Nat.lt_succ_of_lt h)]

/-- STATUS: The OR scan over entries of several words gives entry `i`. -/
theorem scanOrWords_eq {len : ℕ} (ts : List (List (BitVec w)))
    (hl : ∀ t ∈ ts, t.length = len) (h : i < ts.length)
    (hm : ∀ l < ts.length, mask l = maskOf w (decide (l = i))) :
    scanOrWords mask 0 (List.replicate len 0#w) ts = ts[i] := by
  rw [scanOrWords_from ts 0 _ (by simp) hl (fun _ => rfl) fun l _ h2 => hm l (by omega)]
  simp [h]

end Scan

/-- STATUS: The table lookup by masks over the whole table returns entry `i`, for a table of at most `2 ^ 63`
entries of `len` words each. -/
theorem lookup_eq {len i : ℕ} (table : List (List (BitVec 64))) (hl : ∀ t ∈ table, t.length = len)
    (hsz : table.length ≤ 2 ^ 63) (h : i < table.length) :
    lookup len table (BitVec.ofNat 64 i) = table[i] :=
  scanOrWords_eq table hl h fun _ hj => eqMask_ofNat (by omega) (by omega)

example : lookup 2 [[1, 2], [3, 4], [5, 6]] 1 = [3, 4] := by decide

theorem shuffleCtl_spec : ∀ i < 128, ∀ g < 8, (shuffleCtl i g).msb = decide (g ≠ i / 16) ∧
    (g = i / 16 → (shuffleCtl i g).toNat % 16 = i % 16) := by decide +kernel

/-- STATUS: The table lookup by byte shuffles over `G ≤ 8` groups of sixteen entries, with the choice bytes
`(i ^ 16 g) + 0x70`, returns the byte of entry `i` for `i < 16 G`, and
zero for `16 G ≤ i < 128`. -/
theorem shuffleLookup_eq (tab : ℕ → BitVec 8) {i : ℕ} (hi : i < 128) :
    ∀ G ≤ 8, shuffleLookup tab i G = if i < 16 * G then tab i else 0#8
  | 0, _ => by simp [shuffleLookup]
  | G + 1, hG => by
    obtain ⟨h1, h2⟩ := shuffleCtl_spec i hi G (by omega)
    rw [shuffleLookup, shuffleLookup_eq tab hi G (by omega), shuffleByte, h1]
    by_cases e : G = i / 16
    · have a : ¬ i < 16 * G := by omega
      have b : i < 16 * (G + 1) := by omega
      have c : 16 * G + i % 16 = i := by omega
      rw [h2 e, c]; simp [a, b, ← e]
    · have : (i < 16 * (G + 1)) ↔ i < 16 * G := by omega
      simp [e, this]

section Permute
variable {α : Type*} {L i : ℕ}

/-- STATUS: The base case, which only unfolds the model: `permute` reads lane `i % L`, which for `i < L` is entry `i`. -/
theorem permute_eq (tab : ℕ → α) (h : i < L) : permute L (tableReg L tab 0) i = tab i := by
  simp [permute, tableReg, Nat.mod_eq_of_lt h]

theorem permute2_tableReg (tab : ℕ → α) (g : ℕ) :
    permute2 L (tableReg L tab (2 * g)) (tableReg L tab (2 * g + 1)) i
      = tab (2 * L * g + i % (2 * L)) := by
  have e : i % (2 * L) = i % L + L * (i / L % 2) := by rw [mul_comm 2 L, Nat.mod_mul]
  rw [permute2, e]
  rcases Nat.mod_two_eq_zero_or_one (i / L) with h | h <;> simp only [h, tableReg] <;>
    simp <;> congr 1 <;> ring

/-- STATUS: A permutation of two registers returns entry `i` of a table of `2 L` entries. -/
theorem permute2_eq (tab : ℕ → α) (h : i < 2 * L) :
    permute2 L (tableReg L tab 0) (tableReg L tab 1) i = tab i := by
  simpa [Nat.mod_eq_of_lt h] using permute2_tableReg (L := L) (i := i) tab 0

/-- STATUS: Two permutations of one register and a blend return entry `i` of a table of `2 L` entries. -/
theorem permuteBlend_eq (tab : ℕ → BitVec w) (h : i < 2 * L) :
    permuteBlend L (tableReg L tab 0) (tableReg L tab 1) i = tab i := by
  rw [← permute2_eq tab h, permuteBlend, selectOr_mask, permute2]
  simp [permute]

/-- STATUS: Two permutations of two registers and a blend return entry `i` of a table of `4 L` entries. -/
theorem permute4_eq (tab : ℕ → BitVec w) (h : i < 4 * L) :
    permute4 L (tableReg L tab 0) (tableReg L tab 1) (tableReg L tab 2) (tableReg L tab 3) i
      = tab i := by
  have h0 := permute2_tableReg (L := L) (i := i) tab 0
  have h1 := permute2_tableReg (L := L) (i := i) tab 1
  have hd := Nat.div_add_mod i (2 * L)
  have hq : i / (2 * L) < 2 := Nat.div_lt_of_lt_mul (by omega)
  rw [permute4, selectOr_mask]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at h0 h1
  rw [h0, h1]
  have : i / (2 * L) = 0 ∨ i / (2 * L) = 1 := by
    generalize i / (2 * L) = q at hq
    omega
  rcases this with e | e <;> rw [e] at hd <;> simp only [e] <;> simp <;> congr 1 <;> omega

end Permute

/-- STATUS: For `1 ≤ w ≤ 64`: from the `w` bits above bit `p`, the 64-bit operations of `oddWord` give the
index of the digit in the table of odd multiples and the mask of its sign. -/
theorem oddWord_eq (K p : ℕ) {w : ℕ} (hw : 1 ≤ w) (hw' : w ≤ 64) :
    oddWord w (BitVec.ofNat 64 (bitsAt K (p + 1) w)) =
      (BitVec.ofNat 64 (oddIndex K p w), maskOf 64 (oddNeg K p w)) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have hbit : ∀ u i, (bitsAt K (p + 1) u).testBit i = (decide (i < u) && K.testBit (p + 1 + i)) := by
    intro u i
    rw [bitsAt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hneg : -((BitVec.ofNat 64 (bitsAt K (p + 1) (v + 1)) >>> v) ^^^ 1#64)
      = maskOf 64 (oddNeg K p (v + 1)) := by
    rw [← neg_bit]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hbit, oddNeg,
      show p + (v + 1) = p + 1 + v by omega]
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · have : v < 64 := by omega
      cases hb : K.testBit (p + 1 + v) <;> simp [this]
    · have h1 : ¬ v + i < v + 1 := by omega
      have h2 : i ≠ 0 := by omega
      cases hb : K.testBit (p + 1 + v) <;> simp [h1, h2, BitVec.getLsbD_one]
  have hhalf : (1#64 <<< v) - 1#64 = BitVec.ofNat 64 (2 ^ v - 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : 2 ^ v < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    have h3 : (1#64).toNat = 1 := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat (2 ^ v - 1), h3,
      Nat.shiftLeft_eq, Nat.one_mul]
    omega
  simp only [oddWord, Nat.add_sub_cancel, hneg, hhalf]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ofNat, oddIndex, Nat.add_sub_cancel, Nat.testBit_xor, hbit, hbit,
    Nat.testBit_two_pow_sub_one, getLsbD_maskOf]
  by_cases hv : i < v
  · have : i < v + 1 := by omega
    cases oddNeg K p (v + 1) <;> simp [hi, hv, this]
  · cases oddNeg K p (v + 1) <;> simp [hi, hv]

/-- STATUS: Looking up the index of the digit in the table of odd multiples of `P` and negating under the
sign mask gives the digit times `P`. -/
theorem entry_of_digit {G E : Type*} [AddCommGroup G] {RepE : E → G → Prop} {neg : E → E} {P : G}
    (hneg : ∀ {e A}, RepE e A → RepE (neg e) (-A)) {tab : ℕ → E} {w : ℕ} (hw : 1 ≤ w)
    (htab : ∀ i < 2 ^ (w - 1), RepE (tab i) ((2 * (i : ℤ) + 1) • P)) (K p : ℕ) :
    RepE (if oddNeg K p w then neg (tab (oddIndex K p w)) else tab (oddIndex K p w))
      (oddDigit K p w • P) := by
  obtain ⟨h1, h2⟩ := oddDigit_index K p hw
  rw [h1]
  cases oddNeg K p w
  · simpa [sgn] using htab _ h2
  · have := hneg (htab _ h2)
    rw [← neg_smul] at this
    simpa [sgn] using this

/-- STATUS: The same for a table in another order: if the multiple `2 i + 1` stands at `place i`, looking
up the place of the index and negating under the sign mask gives the digit times `P`. -/
theorem entry_of_digit_placed {G E : Type*} [AddCommGroup G] {RepE : E → G → Prop} {neg : E → E} {P : G}
    (hneg : ∀ {e A}, RepE e A → RepE (neg e) (-A)) {tab : ℕ → E} (place : ℕ → ℕ) {w : ℕ} (hw : 1 ≤ w)
    (htab : ∀ i < 2 ^ (w - 1), RepE (tab (place i)) ((2 * (i : ℤ) + 1) • P)) (K p : ℕ) :
    RepE (if oddNeg K p w then neg (tab (place (oddIndex K p w))) else tab (place (oddIndex K p w)))
      (oddDigit K p w • P) :=
  entry_of_digit (tab := fun i => tab (place i)) hneg hw htab K p

end NistP
