import NistP.GoSmall.Words.BitsChecked
import NistP.GoSmall.Words.BitsSound
import NistP.SmallBase.Math.Digits
import NistP.Protocol.EcdsaExec
/-! # Bytes, digests and digits -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Bits
open Isa NistP.Edge NistP.Edge.Sym NistP.GoSmall.Bits

def words (h : Bytes) : List W := h.map fun b => BitVec.ofNat 64 b.toNat

theorem acts {i u n want} (h : found i u n want = true) {R : List W → List W → Prop}
    (k : ∀ x y : List W, y.length = n → (∀ j, j < n → ∀ i, i < 64 → (y.getD j 0).getLsbD i = (want j i).eval (val 64 x)) → R x y) : Acts text u R := by
  obtain ⟨j, hj, c⟩ := (Option.any_eq_true _ _).1 h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at c
  obtain ⟨⟨rfl, nf⟩, g, e, c⟩ := c
  exact Acts.of (checked j (List.mem_of_getElem? hj)) (List.mem_singleton_self j) (fun F M x => by rw [M _ _ e]; exact k _ _ (gives_sound c F x).1 (gives_sound c F x).2) (Option.isNone_iff_eq_none.1 nf)

theorem getD_at {α : Type} (l : List α) (d : α) {j : Nat} (h : j < l.length) : l.getD j d = l[j] := by simp [h]

theorem testBit_beNat (h : Bytes) (k : Nat) : (beNat h).testBit k = (ofBytes h.length k).eval (val 64 (words h)) := by
  induction h generalizing k with
  | nil => simp [ofBytes, eval_const]
  | cons b r ih =>
    have lt : beNat r < 2 ^ (8 * r.length) := by rw [Nat.pow_mul]; exact beNat_lt r
    have hb : ∀ i, 8 ≤ i → b.toNat.testBit i = false := fun i hi =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) hi))
    rw [beNat_cons, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.mul_comm b.toNat, Nat.testBit_two_pow_mul_add _ lt, ih]
    unfold ofBytes
    simp only [List.length_cons, apply_ite (Form.eval _), eval_var, eval_const, testBit_val]
    split
    · rw [if_pos (by omega), if_pos (by omega), show (64 * (r.length + 1 - 1 - k / 8) + k % 8) / 64 = (64 * (r.length - 1 - k / 8) + k % 8) / 64 + 1 by omega,
        show (64 * (r.length + 1 - 1 - k / 8) + k % 8) % 64 = (64 * (r.length - 1 - k / 8) + k % 8) % 64 by omega]; rfl
    · split
      · rw [show (64 * (r.length + 1 - 1 - k / 8) + k % 8) / 64 = 0 by omega, show (64 * (r.length + 1 - 1 - k / 8) + k % 8) % 64 = k - 8 * r.length by omega]
        show _ = (BitVec.ofNat 64 b.toNat).getLsbD _
        rw [BitVec.getLsbD_ofNat, decide_eq_true (show k - 8 * r.length < 64 by omega), Bool.true_and]
      · exact hb _ (by omega)

/-- Nine words that hold the number in the `n` bytes, shifted. -/
def Loads (n s : Nat) (x y : List W) : Prop := ∀ h : Bytes, h.length = n → x = words h → y.length = 9 ∧ val 64 y = beNat h >>> s

theorem loads {i f n s} (h : found i (into f 8 9 1 n) 9 (fun j i => ofBytes n (s + (64 * j + i))) = true) (hn : 8 * n ≤ 576 + s) :
    Acts text (into f 8 9 1 n) (Loads n s) :=
  acts h fun x y hy k h hl e => ⟨hy, Nat.eq_of_testBit_eq fun p => by
    rw [Nat.testBit_shiftRight, testBit_beNat, testBit_val, hl, ← e]
    by_cases hp : p < 576
    · rw [k _ (by omega) _ (by omega), Nat.div_add_mod]
    · rw [ofBytes, if_neg (by omega), eval_const, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp⟩

/-- STATUS: `setBytes` on 33, 48 or 66 bytes gives the big-endian number in nine words. -/
theorem setBytes : ∀ n ∈ [33, 48, 66], Acts text (into s!"setBytes{n}" 8 9 1 n) fun x y =>
    ∀ h : Bytes, h.length = n → x = words h → y.length = 9 ∧ val 64 y = beNat h := fun n hn =>
  loads (s := 0) (List.all_eq_true.1 (by kernel_decide : [33, 48, 66].all fun n => found (code.setBytes33.id + (n - 33) / 15) (into s!"setBytes{n}" 8 9 1 n) 9 fun j i => ofBytes n (0 + (64 * j + i))) n hn)
    (by simp at hn; omega)

/-- STATUS: `leftmost` on 1 to 128 bytes gives `bits2int` in nine words, on both curves. -/
theorem leftmost : ∀ c ∈ [params384, params521], ∀ n, 1 ≤ n → n ≤ 128 → Acts text (into s!"leftmost{c.bits}_{n}" 8 9 1 n) fun x y =>
    ∀ h : Bytes, h.length = n → x = words h → y.length = 9 ∧ val 64 y = Exec.bits2int c h := fun c hc n h1 h2 => by
  have hb : c.bits ∈ [384, 521] := by simp at hc; rcases hc with rfl | rfl <;> decide
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := loads (List.all_eq_true.1 (by simp at hb; rcases hb with e | e <;> rw [e]; exact left384; exact left521 : (List.range 128).all (leftmostOk c.bits) = true) n (by simpa using h2)) (by simp at hb; omega)
  refine ⟨this.1, fun X m args x a b d q => (this.2 X m args x a b d q).mono fun v m' ⟨e, f, y, g, k⟩ => ⟨e, f, y, fun h hl hx => ?_, k⟩⟩
  rw [Exec.bits2int, hl]; exact g h hl hx

/-- STATUS: `shiftRight(1)` halves, in place. -/
theorem halve : Acts text ⟨"halve", [.arr 0 true true], [⟨8, 72, true⟩], false, false, 0, none⟩ fun x y => x.length = 9 → y.length = 9 ∧ val 64 y = val 64 x / 2 :=
  acts (i := code.halve.id) (n := 9) (want := fun j i => if 64 * j + i + 1 < 576 then var (64 * j + i + 1) else const false) (by kernel_decide) fun x y hy k hx =>
    ⟨hy, Nat.eq_of_testBit_eq fun p => by
      have far : ∀ (z : List W) q, z.length = 9 → 576 ≤ q → (val 64 z).testBit q = false := fun z q hz hq => by
        rw [testBit_val, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
      rw [Nat.testBit_div_two]
      by_cases hp : p < 576
      · rw [testBit_val, k _ (by omega) _ (by omega), Nat.div_add_mod]
        split
        · exact eval_var ..
        · rw [eval_const, far x _ hx (by omega)]
      · rw [far y _ hy (by omega), far x _ hx (by omega)]⟩

/-- STATUS: `xorPad` with either pad of HMAC gives the key, filled up with zeros to a block, XOR the pad's byte. -/
theorem xorPad : ∀ e ∈ [("xorInner", (0x36 : UInt8)), ("xorOuter", 0x5c)], Acts text (into e.1 1 128 1 64) fun x y =>
    ∀ k : Bytes, k.length = 64 → x = words k → y = words ((k ++ List.replicate 64 0).map (· ^^^ e.2)) := fun e he =>
  acts (List.all_eq_true.1 (by kernel_decide : [("xorInner", (0x36 : UInt8)), ("xorOuter", 0x5c)].all fun e => found (code.xorInner.id + e.2.toNat / 0x5c) (into e.1 1 128 1 64) 128 fun j i =>
      if i < 8 then (if j < 64 then var (64 * j + i) else const false).xor (const (e.2.toNat.testBit i)) else const false) e he) fun x y hy b k hk ex => by
    subst ex
    refine List.ext_getElem (by simp [words, hy, hk]) fun j h1 h2 => BitVec.eq_of_getLsbD_eq fun i hi => ?_
    have := b j (by omega) i hi
    rw [getD_at _ _ h1] at this
    have high (c : UInt8) (h : ¬ i < 8) : c.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le c.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [this, words, List.getElem_map, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, UInt8.toNat_xor, Nat.testBit_xor, apply_ite (Form.eval _), eval_xor, eval_var, eval_const, testBit_val]
    split
    · congr 1
      split
      · rw [List.getElem_append_left (by omega), show (64 * j + i) / 64 = j by omega, show (64 * j + i) % 64 = i by omega, getD_at _ _ (by simp; omega)]
        rw [List.getElem_map, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
      · rw [List.getElem_append_right (by omega), List.getElem_replicate]; exact (Nat.zero_testBit i).symm
    · simp [high, *]

theorem getD_beBytes : ∀ n v j, j < n → ((beBytes n v).getD j 0).toNat = v / 256 ^ (n - 1 - j) % 256
  | n + 1, v, j, h => by
    rw [beBytes, List.getD_eq_getElem?_getD]
    by_cases e : j < n
    · rw [List.getElem?_append_left (by simpa using e), ← List.getD_eq_getElem?_getD, getD_beBytes n _ j e, Nat.div_div_eq_div_mul, ← Nat.pow_succ',
        show (n - 1 - j).succ = n + 1 - 1 - j by omega]
    · obtain rfl : j = n := by omega
      rw [List.getElem?_append_right (by simp)]; simp

/-- STATUS: `fillBytes` writes the lowest 48 or 66 bytes of the number, the highest first. -/
theorem fillBytes : ∀ n ∈ [48, 66], Acts text (filling s!"fillBytes{n}" n) fun x y => y = words (beBytes n (val 64 x)) := fun n hn =>
  acts (List.all_eq_true.1 (by kernel_decide : [48, 66].all fun n => found (code.fillBytes48.id + n / 66) (filling s!"fillBytes{n}" n) n (toBytes n)) n hn) fun x y hy k => by
    refine List.ext_getElem (by simp [words, hy]) fun j h1 h2 => BitVec.eq_of_getLsbD_eq fun i hi => ?_
    have := k j (by omega) i hi
    have b := getD_beBytes n (val 64 x) j (by omega)
    rw [getD_at _ _ h1] at this
    rw [getD_at _ _ (by simp; omega)] at b
    simp only [this, words, List.getElem_map, b, BitVec.getLsbD_ofNat, toBytes, apply_ite (Form.eval _), eval_var, eval_const,
      show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hi, Bool.true_and]
    split <;> simp [*, Nat.add_comm]

theorem testBit_digit (s : Shape) (u m j i : Nat) : (s.mark u m j).testBit i = (Bits.digit s m j i).eval u := by
  simp only [SmallBase.Shape.mark, Bits.digit, apply_ite (Form.eval _), eval_not, eval_xor, eval_var, eval_const]
  generalize s.first (m + 1) - s.first m - 1 = t
  have lt := s.index_lt u j t (s.first m)
  have bit := s.index_testBit u j t (s.first m)
  generalize u.testBit (s.columns * (s.first m + t) + j) = top
  cases i with
  | zero => rw [Nat.testBit_zero]; cases top <;> simp [Nat.add_mod]
  | succ i =>
    rw [Nat.testBit_succ, show ∀ a b (c : Prop) [Decidable c], (if c then 2 * a else 2 * b + 1) / 2 = if c then a else b from fun a b c _ => by split <;> omega]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    have far : ¬i < t → (s.index u j (s.first m) t).testBit i = false := fun h =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega)))
    cases top
    · rw [if_neg (by simp), Nat.sub_sub, Nat.add_comm 1, Nat.testBit_two_pow_sub_succ lt]
      split <;> simp [*]
    · rw [if_pos rfl]
      split <;> simp [*]

theorem testBit_marked (s : Shape) (z : Bool) (u m j i : Nat) (h : s.first (m + 1) - s.first m ≤ 15) :
    (s.mark u m j + 2 ^ 15 * z.toNat).testBit i = (marked s z m j i).eval u := by
  have far (i) (hi : 15 ≤ i) : (s.mark u m j).testBit i = false := by rw [testBit_digit, Bits.digit, if_neg (by omega), if_neg (by omega), eval_const]
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.lt_pow_two_of_testBit _ far), marked]
  split
  · rw [if_neg (by omega), testBit_digit]
  · split
    · subst i; cases z <;> rfl
    · rw [← testBit_digit, far i (by omega)]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show _ < 2 ^ 1 by cases z <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))

/-- STATUS: `digits`, for each table of each shape of the package, gives the digits of the model, with the tag bit on secret shapes. -/
theorem digits : ∀ s ∈ shapes, ∀ m, m < s.2.count → Acts text (into s!"digits_{s.1}_{m}" 2 s.2.columns 8 9) fun x y =>
    y.map (·.toNat) = (List.range s.2.columns).map (s.2.mark (val 64 x) m · + 2 ^ 15 * (secret s.1).toNat) := fun s hs m hm => by
  have all := shaped
  simp only [digitsOk, List.drop_zero, List.all_eq_true, Bool.and_eq_true, List.mem_range, decide_eq_true_eq] at all
  obtain ⟨small, c⟩ := all s hs m hm
  refine acts c fun x y hy k => List.ext_getElem (by simp [hy]) fun j h1 h2 => Nat.eq_of_testBit_eq fun i => ?_
  have hj : j < y.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, testBit_marked _ _ _ _ _ _ small]
  by_cases hi : i < 64
  · rw [← k j (by omega) i hi, getD_at _ _ hj]; rfl
  · rw [marked, if_neg (by omega), Bits.digit, if_neg (by omega), if_neg (by omega), eval_const]; exact BitVec.getLsbD_of_ge _ _ (by omega)

end NistP.GoSmall.Words.Bits
