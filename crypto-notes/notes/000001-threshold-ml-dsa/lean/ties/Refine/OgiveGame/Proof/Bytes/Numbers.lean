import Refine.OgiveGame.Proof.Bytes.Bits
/-! # Numbers, words and residues as bytes -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function
open Common hiding part
open Rust (le number fix)
open Fips204 (part)
open Refine.Mldsa (read)
open _root_.Ogive (Bits Hash Key Salt Word Counts Bodies Seats below Resp pack20)
variable {m n : ℕ}

/-! ## Numbers -/
theorem number_le_of_lt {k : ℕ} (h : k < 256 ^ n) : number (le n k) = k := by rw [Rust.number_le, Nat.mod_eq_of_lt h]
theorem le_inj {a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : le n a = le n b) : a = b := by
  rw [← number_le_of_lt ha, h, number_le_of_lt hb]
theorem le_number : ∀ x : Bytes, le x.length (number x) = x
  | [] => rfl
  | a :: x => by
    have := a.2
    rw [List.length_cons, Rust.le_succ, Rust.number_cons, show (a.val + 256 * number x) / 256 = number x by omega, le_number x]
    exact congrArg (· :: x) (Fin.ext (by simp))
theorem num_lt (b : Bytes) (a n : ℕ) : num b a n < 256 ^ n :=
  (Rust.number_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by simp [part]))
theorem le_num {b : Bytes} {a : ℕ} (h : a + n ≤ b.length) : le n (num b a n) = part b a n := by
  have : (part b a n).length = n := by simp only [part, List.length_take, List.length_drop]; omega
  rw [num]; conv_lhs => rw [← this]
  rw [this]; nth_rw 1 [← this]; exact le_number _
/-- The number that stands after a head of a bytes. -/
theorem num_after {x y : Bytes} {a k : ℕ} (h : x.length = a) (hk : k < 256 ^ n) : num (x ++ (le n k ++ y)) a n = k := by
  rw [num, part, List.drop_left' h, List.take_left' (Rust.le_length ..), number_le_of_lt hk]
theorem num_drop (b : Bytes) (a c n : ℕ) : num (b.drop a) c n = num b (a + c) n := by simp [num, part]
theorem num_head {y : Bytes} {k : ℕ} (hk : k < 256 ^ n) : num (le n k ++ y) 0 n = k := num_after (x := []) rfl hk

/-! ## Words -/
theorem wordOf_lt (F : ℕ → Bool) : wordOf n F < 2 ^ n := (bits_sum F n).1
theorem testBit_wordOf (F : ℕ → Bool) (k : ℕ) : (wordOf n F).testBit k = (decide (k < n) && F k) := (bits_sum F n).2 k
theorem wordNat_eq (w : Word) : wordNat w = wordOf 64 fun e => if h : e < 64 then decide (w ⟨e, h⟩ = 1) else false := by
  rw [wordNat, wordOf, ← Fin.sum_univ_eq_sum_range (fun e => if (if h : e < 64 then decide (w ⟨e, h⟩ = 1) else false) then 2 ^ e else 0) 64]
  refine sum_congr rfl fun e _ => ?_
  rw [dif_pos e.2]
  rcases two_cases (w e) with a | a <;> simp only [Fin.eta, a] <;> simp [ZMod.val_one]
theorem wordNat_lt (w : Word) : wordNat w < 2 ^ 64 := wordNat_eq w ▸ wordOf_lt _
theorem testBit_wordNat' (w : Word) (e : ℕ) : (wordNat w).testBit e = if h : e < 64 then decide (w ⟨e, h⟩ = 1) else false := by
  rw [wordNat_eq, testBit_wordOf]; split <;> simp_all
theorem testBit_wordNat (w : Word) (e : Fin 64) : (wordNat w).testBit e = decide (w e = 1) := by rw [testBit_wordNat', dif_pos e.2]
/-- A number below 2^64 is the number of the word that has its bits. -/
theorem eq_wordNat {x : ℕ} {w : Word} (hx : x < 2 ^ 64) (h : ∀ e : Fin 64, x.testBit e = decide (w e = 1)) : x = wordNat w :=
  Nat.eq_of_testBit_eq fun e => by
    rw [testBit_wordNat']; split
    · exact h ⟨e, ‹_›⟩
    · exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
theorem wordNat_injective : Injective wordNat := fun x y h => funext fun e => by
  have := congrArg (Nat.testBit · e) h
  simp only [testBit_wordNat] at this
  rcases two_cases (x e) with a | a <;> rcases two_cases (y e) with b | b <;> simp_all
@[simp] theorem wordNat_inj {x y : Word} : wordNat x = wordNat y ↔ x = y := wordNat_injective.eq_iff
@[simp] theorem wordNat_zero : wordNat 0 = 0 := by simp [wordNat]
theorem wordNat_add (x y : Word) : wordNat (x + y) = wordNat x ^^^ wordNat y :=
  (eq_wordNat (Nat.xor_lt_two_pow (wordNat_lt x) (wordNat_lt y)) fun e => by
    rw [Nat.testBit_xor, testBit_wordNat, testBit_wordNat]
    rcases two_cases (x e) with a | a <;> rcases two_cases (y e) with b | b <;> simp only [Pi.add_apply, a, b] <;> decide).symm
theorem wordNat_smul (c : ZMod 2) (x : Word) : wordNat (c • x) = if c = 1 then wordNat x else 0 := by
  rcases two_cases c with a | a <;> simp [a]
theorem wordNat_surj {x : ℕ} (h : x < 2 ^ 64) : ∃ w, wordNat w = x :=
  ⟨fun e => if x.testBit e then 1 else 0, (eq_wordNat h fun e => by cases x.testBit e <;> simp).symm⟩
theorem wordNat_single (k : Fin 64) : wordNat (fun e => if e = k then 1 else 0) = 2 ^ k.val :=
  (eq_wordNat (Nat.pow_lt_pow_right (by decide) k.2) fun e => by
    rw [Nat.testBit_two_pow]; by_cases c : e = k <;> simp [c, Fin.val_inj, @eq_comm _ k]).symm
theorem wordOf_below (w : Word) (hn : n ≤ 64) {F : ℕ → Bool} (h : ∀ e : Fin 64, e.val < n → F e = decide (w e = 1)) :
    wordOf n F = wordNat (below n w) :=
  eq_wordNat ((wordOf_lt F).trans_le (Nat.pow_le_pow_right (by decide) hn)) fun e => by
    rw [testBit_wordOf]; unfold below
    by_cases c : e.val < n
    · simp [c, h e c]
    · simp [c]
theorem testBit_above (k w e : ℕ) : (above k w).testBit e = (decide (k < e) && w.testBit e) := by
  rw [above, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases c : k < e
  · simp [c, show k + 1 + (e - (k + 1)) = e by omega, show e ≥ k + 1 from c]
  · simp [c, show ¬ e ≥ k + 1 by omega]
theorem number_bits (w : Word) : number (bits w) = wordNat w :=
  Nat.eq_of_testBit_eq fun e => by rw [number_testBit, bitAt_bits, testBit_wordNat']
theorem le_wordNat (w : Word) : le 8 (wordNat w) = bits w := by
  rw [← number_bits]; exact le_number (bits w) |> (by rwa [bits_length] at ·)
theorem lowBits_congr {w a b : ℕ} (h : ∀ e < w, a.testBit e = b.testBit e) : lowBits w a = lowBits w b :=
  List.map_congr_left fun e he => h e (List.mem_range.1 he)

/-! ## Residues -/
@[simp] theorem vals_length (x : Fin n → ZMod m) : (vals x).length = n := by simp [vals]
theorem vals_get (x : Fin n → ZMod m) (p : Fin n) : (vals x)[p.val]! = (x p).val := by simp [vals]
variable [NeZero m]
theorem vals_injective : Injective (vals : (Fin n → ZMod m) → List ℕ) := fun _ _ h => funext fun p =>
  ZMod.val_injective _ (congrFun (List.ofFn_injective h) p)
theorem vals_lt (x : Fin n → ZMod m) : ∀ y ∈ vals x, y < m := fun _ h => by obtain ⟨p, rfl⟩ := List.mem_ofFn.1 h; exact ZMod.val_lt _
omit [NeZero m] in
theorem eq_vals {v : List ℕ} {x : Fin n → ZMod m} (hl : v.length = n) (h : ∀ p : Fin n, v[p.val]! = (x p).val) : v = vals x :=
  List.ext_getElem (by simp [hl]) fun i a _ => by
    have := h ⟨i, hl ▸ a⟩
    rw [getElem!_pos v i a] at this
    simpa [vals] using this
omit [NeZero m] in
theorem upTo_vals {F : ℕ → ℕ} {x : Fin n → ZMod m} (h : ∀ p : Fin n, F p = (x p).val) : upTo n F = vals x :=
  eq_vals (by simp [upTo]) fun p => by simp [upTo, h]
theorem vals_surj {v : List ℕ} (hl : v.length = n) (hv : ∀ y ∈ v, y < m) : ∃ x : Fin n → ZMod m, vals x = v :=
  ⟨fun p => (v[p.val]! : ℕ), (eq_vals hl fun p => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hv _ (by rw [getElem!_pos v p.val (by omega)]; exact List.getElem_mem _))]).symm⟩
theorem subMod_val (a b : ZMod m) : subMod a.val b.val m = (a - b).val := by
  have := ZMod.val_lt b
  rw [subMod, ← ZMod.val_natCast, Nat.cast_sub (by omega)]; simp
theorem subMod_cast (a : ℕ) {b : ℕ} (h : b ≤ m) : subMod a b m = ((a : ZMod m) - b).val := by
  rw [subMod, ← ZMod.val_natCast, Nat.cast_sub (by omega)]; simp
theorem plus_vals (x y : Fin n → ZMod m) : plus m (vals x) (vals y) = vals (x + y) :=
  List.ext_getElem (by simp [plus]) fun i _ _ => by simp [plus, vals, ZMod.val_add]
theorem minus_vals (x y : Fin n → ZMod m) : minus m (vals x) (vals y) = vals (x - y) :=
  List.ext_getElem (by simp [minus]) fun i _ _ => by simp [minus, vals, subMod_val]
theorem pack_twenty (z : Resp) : pack 20 (vals z) = bits (pack20 z) := by
  refine bits_ext (by rw [pack_length]; simp) fun e => ?_
  rw [bitAt_bits, pack, bitAt_bitString, ← upTo_vals (F := fun p => (vals z)[p]!) (vals_get z), upTo, List.flatMap_map]
  split
  · rename_i h
    have := even_get 20 (fun p => (vals z)[p]!) (n := 640) (k := e / 20) (j := e % 20) (by omega) (by omega)
    rw [Nat.div_add_mod] at this
    rw [this, vals_get z ⟨e / 20, by omega⟩, pack20]
    cases Nat.testBit _ _ <;> simp
  · rw [List.getD_eq_default _ _ (by rw [even_len]; omega)]
end Refine.Ogive.Play
