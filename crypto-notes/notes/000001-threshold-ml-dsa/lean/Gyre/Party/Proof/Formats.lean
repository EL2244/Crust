import Gyre.Party.Statement.Wire
/-! # Packed values: lengths, injectivity, and reading back what was written

The values of a vector are packed as one number, 23 bits each, low end first, and sent as the bytes of that number. -/
noncomputable section
namespace Gyre.Party
open Common

/-- The number that packed values spell. -/
def packNum : List Fq → ℕ
  | [] => 0
  | x :: v => x.val + 2 ^ 23 * packNum v
theorem packNum_eq (v : List Fq) : packNum v = v.foldr (fun x n => x.val + 2 ^ 23 * n) 0 := by
  induction v with
  | nil => rfl
  | cons x v ih => simp [packNum, ih]
theorem pack_eq (v : List Fq) : pack v = (List.range (packedLen v.length)).map fun j => byte (packNum v / 256 ^ j) := by
  simp [pack, packNum_eq]
theorem val_lt_23 (x : Fq) : x.val < 2 ^ 23 := lt_of_lt_of_le (ZMod.val_lt x) (by norm_num [q])
theorem packNum_lt (v : List Fq) : packNum v < 2 ^ (23 * v.length) := by
  induction v with
  | nil => simp [packNum]
  | cons x v ih =>
    have := val_lt_23 x
    rw [packNum, List.length_cons, Nat.mul_succ, pow_add]
    nlinarith [Nat.one_le_two_pow (n := 23 * v.length)]
theorem packNum_append (v w : List Fq) : packNum (v ++ w) = packNum v + 2 ^ (23 * v.length) * packNum w := by
  induction v with
  | nil => simp [packNum]
  | cons x v ih =>
    rw [List.cons_append, packNum, packNum, ih, List.length_cons, Nat.mul_succ, pow_add]; ring
theorem packNum_inj : ∀ {v w : List Fq}, v.length = w.length → packNum v = packNum w → v = w
  | [], [], _, _ => rfl
  | x :: v, y :: w, hl, h => by
    rw [packNum, packNum] at h
    have hx := val_lt_23 x; have hy := val_lt_23 y
    have e1 : x.val = y.val := by omega
    have e2 : packNum v = packNum w := by omega
    rw [ZMod.val_injective _ e1, packNum_inj (by simpa using hl) e2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
/-- Numbers below `256^k` with the same first `k` bytes are equal. -/
theorem eq_of_bytes : ∀ (k : ℕ) {a b : ℕ}, a < 256 ^ k → b < 256 ^ k → (∀ j < k, a / 256 ^ j % 256 = b / 256 ^ j % 256) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, h => by
    have h0 := h 0 (by omega); simp only [pow_zero, Nat.div_one] at h0
    have hd : a / 256 = b / 256 := eq_of_bytes k (by rw [pow_succ] at ha; omega) (by rw [pow_succ] at hb; omega) fun j hj => by
      have := h (j + 1) (by omega); rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    omega
theorem pack_length (v : List Fq) : (pack v).length = packedLen v.length := by simp [pack]
theorem two_pow_le_packed (n : ℕ) : 2 ^ (23 * n) ≤ 256 ^ packedLen n := by
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by unfold packedLen; omega)
/-- Packing is injective on lists of one length. -/
theorem pack_injective {v w : List Fq} (hl : v.length = w.length) (h : pack v = pack w) : v = w := by
  rw [pack_eq, pack_eq] at h
  refine packNum_inj hl (eq_of_bytes (packedLen v.length) ((packNum_lt v).trans_le (two_pow_le_packed _))
    ((packNum_lt w).trans_le (hl ▸ two_pow_le_packed _)) fun j hj => ?_)
  have := congrArg (·[j]?) h
  simp only [hl, List.getElem?_map, List.getElem?_range (hl ▸ hj), Option.map_some, Option.some.injEq] at this
  simpa [byte, Fin.ext_iff] using this
/-- Packings join where the first list fills whole bytes. -/
theorem pack_append (v w : List Fq) (h : 23 * v.length % 8 = 0) : pack (v ++ w) = pack v ++ pack w := by
  have hp : packedLen (v ++ w).length = packedLen v.length + packedLen w.length := by
    simp only [packedLen, List.length_append]; omega
  have h8 : 2 ^ (23 * v.length) = 256 ^ packedLen v.length := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; congr 1; unfold packedLen; omega
  have hlt : packNum v < 256 ^ packedLen v.length := h8 ▸ packNum_lt v
  rw [pack_eq, pack_eq, pack_eq, hp, List.range_add, List.map_append, List.map_map, packNum_append, h8]
  congr 1
  · refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    have e : 256 ^ packedLen v.length = 256 ^ j * (256 * 256 ^ (packedLen v.length - j - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [e, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
    simp [byte, Fin.ext_iff, Nat.add_mod, Nat.mul_mod_right, mul_assoc]
  · refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
theorem unpack_some {b : Bytes} {i n : ℕ} {v : List Fq} (h : unpack b i n = some v) :
    v.length = n ∧ pack v = cut b i (packedLen n) ∧ i + packedLen n ≤ b.length := by
  unfold unpack at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  obtain ⟨h1, h2⟩ := hc.2.choose_spec
  refine ⟨h1, h2, ?_⟩
  have := congrArg List.length h2
  rw [pack_length, h1, cut, List.length_take, List.length_drop] at this
  omega
/-- What was packed reads back. -/
theorem unpack_pack (a c : Bytes) (v : List Fq) : unpack (a ++ pack v ++ c) a.length v.length = some v := by
  have e : cut (a ++ pack v ++ c) a.length (packedLen v.length) = pack v := by
    simp [cut, List.append_assoc, ← pack_length]
  have hc : a.length ≤ (a ++ pack v ++ c).length ∧ ∃ w : List Fq, w.length = v.length ∧
      pack w = cut (a ++ pack v ++ c) a.length (packedLen v.length) :=
    ⟨by simp, v, rfl, e.symm⟩
  rw [unpack, dif_pos hc]
  obtain ⟨h1, h2⟩ := hc.2.choose_spec
  exact congrArg some (pack_injective h1 (h2.trans e))
/-- A packing reads back wherever it stands. -/
theorem unpack_pack_at (b : Bytes) (i : ℕ) (v : List Fq) (h : cut b i (packedLen v.length) = pack v) (hi : i ≤ b.length) :
    unpack b i v.length = some v := by
  have hc : i ≤ b.length ∧ ∃ w : List Fq, w.length = v.length ∧ pack w = cut b i (packedLen v.length) := ⟨hi, v, rfl, h.symm⟩
  rw [unpack, dif_pos hc]
  obtain ⟨h1, h2⟩ := hc.2.choose_spec
  exact congrArg some (pack_injective h1 (h2.trans h))
end Gyre.Party
