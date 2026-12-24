import Aggregate.Honest.Proof.Packed.Lanes
import Aggregate.Honest.Statement.RegistrationTest

/-! # The hash on lanes is the hash of each lane -/

namespace Aggregate.Honest.Packed
open Aggregate.Honest.Reg

/-- The word in lane i. -/
def ln (i x : ℕ) : UInt64 := (dig 128 x i).toUInt64
@[inherit_doc ln] def lanes (i : ℕ) (s : StK) : St :=
  ⟨ln i s.a0, ln i s.a1, ln i s.a2, ln i s.a3, ln i s.a4, ln i s.a5, ln i s.a6, ln i s.a7, ln i s.a8, ln i s.a9,
    ln i s.a10, ln i s.a11, ln i s.a12, ln i s.a13, ln i s.a14, ln i s.a15, ln i s.a16, ln i s.a17, ln i s.a18, ln i s.a19,
    ln i s.a20, ln i s.a21, ln i s.a22, ln i s.a23, ln i s.a24⟩

variable {m u n i : ℕ}

theorem ln_bit (i x : ℕ) {z : ℕ} (hz : z < 64) : (ln i x).toBitVec.getLsbD z = x.testBit (128 * i + z) := by
  rw [ln, Nat.toUInt64, UInt64.toBitVec_ofNat', BitVec.getLsbD_ofNat, bit_dig]
  simp [hz, show z < 128 by omega]
theorem word_ext {a b : UInt64} (h : ∀ z < 64, a.toBitVec.getLsbD z = b.toBitVec.getLsbD z) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)
theorem ln_xor (x y : ℕ) : ln i (Nat.xor x y) = ln i x ^^^ ln i y := word_ext fun z hz => by
  rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor, ln_bit _ _ hz, ln_bit _ _ hz, ln_bit _ _ hz, Nat.xor_eq, Nat.testBit_xor]
theorem ln_and (x y : ℕ) : ln i (Nat.land x y) = ln i x &&& ln i y := word_ext fun z hz => by
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, ln_bit _ _ hz, ln_bit _ _ hz, ln_bit _ _ hz, Nat.land_eq, Nat.testBit_and]
theorem ln_zero : ln i 0 = 0 := by simp [ln, dig_eq]

/-- The numbers with ones in the low halves of n lanes, and with a one in each. -/
structure Masks (n m u : ℕ) : Prop where
  low : Has 128 m fun i => if i < n then 18446744073709551615 else 0
  one : Has 128 u fun i => if i < n then 1 else 0
theorem masks (n : ℕ) : Masks n (rep 128 18446744073709551615 n) (rep 128 1 n) := ⟨has_rep (by norm_num) n, has_rep (by norm_num) n⟩

theorem Masks.bit (h : Masks n m u) (p : ℕ) : m.testBit p = decide (p / 128 < n ∧ p % 128 < 64) := by
  have := bit_dig 128 m (p / 128) (p % 128)
  rw [h.low, Nat.div_add_mod, decide_eq_true (Nat.mod_lt p (by norm_num)), Bool.true_and] at this
  rw [← this]
  dsimp only
  split_ifs with a
  · rw [show 18446744073709551615 = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [a]
  · simp [a]
theorem Masks.ln_low (h : Masks n m u) (hi : i < n) : ln i m = ~~~0 := by rw [ln, h.low]; simp only [if_pos hi]; rfl
theorem Masks.not (h : Masks n m u) (hi : i < n) (x : ℕ) : ln i (Nat.xor m x) = ~~~ln i x := by
  rw [ln_xor, h.ln_low hi]; simp
theorem Masks.spread (h : Masks n m u) (hi : i < n) {v : ℕ} (hv : v < 2 ^ 64) : ln i (v * u) = v.toUInt64 := by
  rw [ln, h.one.mul v fun j => by split_ifs <;> omega]
  simp only [if_pos hi, mul_one]
theorem Masks.rot (h : Masks n m u) (hi : i < n) (x r : ℕ) (a b : UInt64) (hr : a.toNat = r ∧ b.toNat = 64 - r ∧ 0 < r ∧ r < 64) :
    ln i (rotK m x r) = rot (ln i x) a b := word_ext fun z hz => by
  obtain ⟨ha, hb, h0, h64⟩ := hr
  have ea : a.toBitVec.toNat % 64 = r := by rw [UInt64.toNat_toBitVec, ha, Nat.mod_eq_of_lt h64]
  have eb : b.toBitVec.toNat % 64 = 64 - r := by rw [UInt64.toNat_toBitVec, hb, Nat.mod_eq_of_lt (by omega)]
  rw [ln_bit _ _ hz, Reg.rot, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod, BitVec.toNat_umod]
  show ((((x &&& m) <<< r) ||| ((x &&& m) <<< r) >>> 64) &&& m).testBit _ = _
  simp only [show BitVec.toNat (64 : BitVec 64) = 64 from rfl, ea, eb, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, h.bit, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases c : z < r
  · rw [ln_bit _ _ (show 64 - r + z < 64 by omega), show 64 + (128 * i + z) - r = 128 * i + (64 - r + z) by omega]
    have a1 : ¬ (128 * i + z ≥ r ∧ (128 * i + z - r) % 128 < 64) := by omega
    have a2 : (128 * i + (64 - r + z)) / 128 < n ∧ (128 * i + (64 - r + z)) % 128 < 64 := by omega
    have a3 : (128 * i + z) / 128 < n ∧ (128 * i + z) % 128 < 64 := by omega
    have a4 : 64 + (128 * i + z) ≥ r := by omega
    rw [decide_eq_true a2, decide_eq_true a3, decide_eq_true a4, decide_eq_true c]
    by_cases a5 : 128 * i + z ≥ r
    · rw [decide_eq_false (fun a : _ ∧ _ => a1 ⟨a5, a.2⟩)]; simp
    · rw [decide_eq_false a5]; simp
  · rw [ln_bit _ _ (show z - r < 64 by omega), show 128 * i + z - r = 128 * i + (z - r) by omega,
      BitVec.getLsbD_of_ge _ _ (show 64 ≤ 64 - r + z by omega)]
    have a1 : ¬ (64 + (128 * i + z) - r) % 128 < 64 := by omega
    have a2 : (128 * i + (z - r)) / 128 < n ∧ (128 * i + (z - r)) % 128 < 64 := by omega
    have a3 : (128 * i + z) / 128 < n ∧ (128 * i + z) % 128 < 64 := by omega
    have a4 : 128 * i + z ≥ r := by omega
    rw [decide_eq_true a2, decide_eq_true a3, decide_eq_true a4, decide_eq_false c, decide_eq_false (fun a : _ ∧ _ => a1 a.2)]
    simp [hz]

theorem Masks.round (h : Masks n m u) (hi : i < n) {rc : ℕ} (hrc : rc < 2 ^ 64) (s : StK) :
    lanes i (roundK m (Nat.mul rc u) s) = round rc.toUInt64 (lanes i s) := by
  have r := h.rot hi
  simp only [lanes, roundK, Reg.round, ln_and, h.not hi, show ln i (Nat.mul rc u) = _ from h.spread hi hrc, ln_xor,
    r _ (nat_lit 1) 1 63 (by decide), r _ (nat_lit 44) 44 20 (by decide), r _ (nat_lit 43) 43 21 (by decide), r _ (nat_lit 21) 21 43 (by decide), 
    r _ (nat_lit 14) 14 50 (by decide), r _ (nat_lit 28) 28 36 (by decide), r _ (nat_lit 20) 20 44 (by decide), r _ (nat_lit 3) 3 61 (by decide), 
    r _ (nat_lit 45) 45 19 (by decide), r _ (nat_lit 61) 61 3 (by decide), r _ (nat_lit 6) 6 58 (by decide), r _ (nat_lit 25) 25 39 (by decide), 
    r _ (nat_lit 8) 8 56 (by decide), r _ (nat_lit 18) 18 46 (by decide), r _ (nat_lit 27) 27 37 (by decide), r _ (nat_lit 36) 36 28 (by decide), 
    r _ (nat_lit 10) 10 54 (by decide), r _ (nat_lit 15) 15 49 (by decide), r _ (nat_lit 56) 56 8 (by decide), r _ (nat_lit 62) 62 2 (by decide), 
    r _ (nat_lit 55) 55 9 (by decide), r _ (nat_lit 39) 39 25 (by decide), r _ (nat_lit 41) 41 23 (by decide), r _ (nat_lit 2) 2 62 (by decide)]

variable {β : Type} {z : β}
theorem settle_eq (s : StK) (k : StK → β) : settle z s k = k s := rfl
theorem roundsK_eq (k : StK → β) : ∀ (l : List ℕ) (s : StK),
    roundsK z m u k l s = k (l.foldl (fun s rc => roundK m (Nat.mul rc u) s) s)
  | [], _ => rfl
  | rc :: l, s => roundsK_eq k l (roundK m (Nat.mul rc u) s)
theorem Masks.rounds (h : Masks n m u) (hi : i < n) : ∀ (l : List ℕ) (s : StK), (∀ rc ∈ l, rc < 2 ^ 64) →
    lanes i (l.foldl (fun s rc => roundK m (Nat.mul rc u) s) s) = (l.map Nat.toUInt64).foldl (fun s rc => Reg.round rc s) (lanes i s)
  | [], _, _ => rfl
  | rc :: l, s, b => by
    rw [List.foldl_cons, h.rounds hi l _ fun x hx => b x (.tail _ hx), h.round hi (b rc (.head _))]; rfl

theorem getD_ln (w : List ℕ) (j : ℕ) : ln i (w.getD j 0) = (w.map (ln i)).getD j 0 := by
  rw [← ln_zero (i := i), List.getD_map]
theorem Masks.call (h : Masks n m u) (w : List ℕ) (s : StK) : ∃ s', (∀ (k : StK → β), callK z m u w s k = k s') ∧
    ∀ i < n, lanes i s' = Reg.call (w.map (ln i)) (lanes i s) :=
  ⟨_, fun k => roundsK_eq k _ _, fun i hi => by
    rw [h.rounds hi _ _ (by decide)]
    simp only [lanes, getD_ln, ln_zero]
    rfl⟩
theorem Masks.chain (h : Masks n m u) (k : StK → β) : ∀ (c : ℕ) (w : List ℕ) (s : StK), ∃ s', chainK z m u k c w s = k s' ∧
    ∀ i < n, lanes i s' = Reg.chain c (w.map (ln i)) (lanes i s)
  | 0, w, s => (h.call w s).imp fun _ a => ⟨a.1 k, a.2⟩
  | c + 1, w, s => by
    obtain ⟨s₁, a, b⟩ := h.call (z := z) (w.take 16) s
    obtain ⟨s₂, a', b'⟩ := h.chain k c (w.drop 16) s₁
    exact ⟨s₂, (a _).trans a', fun i hi => by rw [b' i hi, b i hi, Reg.chain, List.map_take, List.map_drop]⟩

/-- The chain reads 16 words for each call. -/
theorem chain_take : ∀ (c : ℕ) (w : List UInt64) (s : St) {len : ℕ}, len ≤ 16 * (c + 1) → (∀ j, len ≤ j → j < 16 * (c + 1) → w.getD j 0 = 0) →
    Reg.chain c w s = Reg.chain c (w.take len) s := by
  have call : ∀ (w w' : List UInt64) s, (∀ j < 16, w.getD j 0 = w'.getD j 0) → Reg.call w s = Reg.call w' s := fun w w' s e => by
    simp (disch := decide) only [Reg.call, e]
  have all : ∀ (c : ℕ) (w w' : List UInt64) s, (∀ j < 16 * (c + 1), w.getD j 0 = w'.getD j 0) → Reg.chain c w s = Reg.chain c w' s := by
    intro c
    induction c with
    | zero => exact call
    | succ c ih =>
      intro w w' s e
      rw [Reg.chain, Reg.chain, call (w.take 16) (w'.take 16) s fun j hj => by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hj] using e j (by omega)]
      exact ih _ _ _ fun j hj => by simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using e (16 + j) (by omega)
  refine fun c w s len _ h => all c _ _ s fun j hj => ?_
  by_cases a : j < len
  · simp [List.getD_eq_getElem?_getD, List.getElem?_take, a]
  · rw [h j (by omega) hj]; simp [List.getD_eq_getElem?_getD, List.getElem?_take, a]

theorem Masks.hash (h : Masks n m u) (salt : List UInt64) (dom : ℕ) {len : ℕ} (w : List ℕ) (hl : 0 < len ∧ len ≤ w.length) (k : List ℕ → β)
    (h0 : ∀ i < n, ∀ j, len ≤ j → j < len + 16 → ln i (w.getD j 0) = 0) :
    ∃ D, hashK z m u (salt.map (·.toNat)) dom len w k = k D ∧ ∀ i < n, D.map (ln i) = Reg.hash salt 1 dom ((w.take len).map (ln i)) := by
  obtain ⟨s, a, b⟩ := h.chain (z := z) (fun s => k [s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6]) ((len - 1) / 16) w _
  refine ⟨_, a, fun i hi => ?_⟩
  have sa : ∀ j, ln i ((salt.map (·.toNat)).getD j 0 * u) = salt.getD j 0 := fun j => by
    rw [show (salt.map (·.toNat)).getD j 0 = (salt.getD j 0).toNat from List.getD_map salt 0 (·.toNat), h.spread hi (UInt64.toNat_lt _)]
    simp
  have tag : ln i (Nat.xor 1 ((dom * 2 ^ 16 + len * 2 ^ 40) % 2 ^ 64) * u) = (1 : ℕ).toUInt64 ^^^ (dom * 2 ^ 16 + len * 2 ^ 40).toUInt64 := by
    rw [Nat.xor_eq, h.spread hi (Nat.xor_lt_two_pow (by norm_num) (Nat.mod_lt _ (by norm_num)))]
    exact UInt64.toNat_inj.1 (by simp)
  have := b i hi
  rw [chain_take _ _ _ (len := len) (by omega) fun j a b => by rw [← getD_ln]; exact h0 i hi j a (by omega)] at this
  simp only [lanes, sa, tag, ln_zero] at this
  simp only [Reg.hash, List.length_map, List.length_take, min_eq_left hl.2, List.map_take, ← this, List.map_cons, List.map_nil]

end Aggregate.Honest.Packed
