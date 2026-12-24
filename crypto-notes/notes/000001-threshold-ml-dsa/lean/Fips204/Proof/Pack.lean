import Fips204.Proof.HintUnpack
import Fips204.Proof.HintPack
/-! # Closed forms of the conversions and encodings of Fips204 -/
namespace Fips204
open Finset Common Pack
variable {p : Params} {n : ℕ}

theorem integerToBytes_one (x : ℕ) : integerToBytes x 1 = [.ofNat 256 x] := by simp [integerToBytes]
theorem integerToBytes_two (x : ℕ) : integerToBytes x 2 = [.ofNat 256 x, .ofNat 256 (x / 256)] := by
  simp [integerToBytes, List.range_succ]
theorem bytesToBits_getD (z : Bytes) (i : ℕ) : (bytesToBits z).getD i false = (z.getD (i / 8) 0).val.testBit (i % 8) := by
  have e := getD_bits (bytesToBits z) i
  have k : number z / 2 ^ i % 2 = (z.getD (i / 8) 0).val / 2 ^ (i % 8) % 2 := by
    have d : number z / 2 ^ i = number z / 256 ^ (i / 8) / 2 ^ (i % 8) := by
      rw [Nat.div_div_eq_div_mul, pow256, ← pow_add, Nat.div_add_mod]
    have v : (z.getD (i / 8) 0).val = number z / 256 ^ (i / 8) % 256 := by
      by_cases h : i / 8 < z.length
      · rw [number_byte z _ h]; simp [h]
      · rw [Nat.div_eq_of_lt ((number_lt z).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp [not_lt.1 h]
    rw [d, v]
    generalize number z / 256 ^ (i / 8) = N
    have : i % 8 < 8 := Nat.mod_lt _ (by norm_num)
    generalize i % 8 = r at this
    interval_cases r <;> omega
  rw [bitsToInteger_bytesToBits, k] at e
  rw [Nat.testBit_eq_decide_div_mod_eq, ← e]
  cases (bytesToBits z).getD i false <;> simp
theorem bitsToInteger_part (v : Bytes) (i c : ℕ) : bitsToInteger (part (bytesToBits v) i c) = number v / 2 ^ i % 2 ^ c := by
  rw [bitsToInteger_part', bitsToInteger_bytesToBits]
theorem simpleBitPack_eq (w : R) (y : ℕ) (h : ∀ i : Fin 256, w[i].toNat < 2 ^ bitlen y) :
    simpleBitPack w y = Common.bitPack (bitlen y) fun i : Fin 256 => w[i].toNat :=
  (simpleBitPack_form ..).trans (packed_eq _ Int.toNat w h)
theorem bitPack_eq (w : R) (a y : ℕ) (h : ∀ i : Fin 256, ((y : ℤ) - w[i]).toNat < 2 ^ bitlen (a + y)) :
    bitPack w a y = Common.bitPack (bitlen (a + y)) fun i : Fin 256 => ((y : ℤ) - w[i]).toNat :=
  (bitPack_form ..).trans (packed_eq _ (fun x => ((y : ℤ) - x).toNat) w h)
theorem simpleBitPack_length (w : R) (y : ℕ) : (simpleBitPack w y).length = 32 * bitlen y :=
  simpleBitPack_form w y ▸ packed_length _ Int.toNat w
theorem bitPack_length (w : R) (a y : ℕ) : (bitPack w a y).length = 32 * bitlen (a + y) :=
  bitPack_form w a y ▸ packed_length _ (fun x => ((y : ℤ) - x).toNat) w
theorem simpleBitUnpack_get (v : Bytes) (y : ℕ) (i : Fin 256) :
    (simpleBitUnpack v y)[i] = (number v / 2 ^ (bitlen y * i) % 2 ^ bitlen y : ℕ) := by
  simp only [simpleBitUnpack, Fin.getElem_fin, Vector.getElem_ofFn, bitsToInteger_part, mul_comm]
theorem bitUnpack_get (v : Bytes) (a y : ℕ) (i : Fin 256) :
    (bitUnpack v a y)[i] = y - (number v / 2 ^ (bitlen (a + y) * i) % 2 ^ bitlen (a + y) : ℕ) := by
  simp only [bitUnpack, Fin.getElem_fin, Vector.getElem_ofFn, bitsToInteger_part, mul_comm]
/-- Packing a vector one polynomial at a time is packing it flat. -/
theorem flatMap_bitPack (c : ℕ) (v : Vec n ℕ) (h : ∀ i, v i < 2 ^ c) :
    (List.finRange n).flatMap (fun i => Common.bitPack c (Ntt.elt v i)) = Common.bitPack c v := by
  let w : ℕ → ℕ := fun i => if hi : i < n * 256 then v ⟨i, hi⟩ else 0
  have hw : ∀ i, w i < 2 ^ c := fun i => by simp only [w]; split; exacts [h _, by positivity]
  let f : ℕ → Bytes := fun i => Common.bitPack c fun k : Fin 256 => w (256 * i + k)
  have e : (List.finRange n).flatMap (fun i => Common.bitPack c (Ntt.elt v i)) = (List.range n).flatMap f := by
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    refine List.flatMap_congr fun i _ => congrArg _ (funext fun k => ?_)
    have : 256 * i.val + k.val < n * 256 := by have := i.isLt; have := k.isLt; nlinarith
    simp only [Ntt.elt, w, this, dif_pos]
    exact congrArg v (Fin.ext (by simp [finProdFinEquiv]; ring))
  obtain ⟨a, b⟩ := number_flatMap n (32 * c) f fun i _ => by simp [f, Common.bitPack]; omega
  rw [e]
  refine eq_bitPack v w (fun i => by simp [w]) _ (by rw [b, show n * 256 * c = 8 * (32 * c * n) by ring]; omega) ?_
  rw [a]; clear a b e
  have g (i) : number (f i) = joined c (fun k => w (256 * i + k)) 256 := by
    have : ∑ k : Fin 256, w (256 * i + k) * 2 ^ (c * k.val) = joined c (fun k => w (256 * i + k)) 256 :=
      Fin.sum_univ_eq_sum_range (fun k => w (256 * i + k) * 2 ^ (c * k)) 256
    rw [number_bitPack, this, Nat.mod_eq_of_lt]
    rw [pow256, show 8 * (256 * c / 8) = c * 256 by omega]; exact joined_lt _ fun _ _ => hw _
  simp only [g]
  generalize n = m
  induction m with
  | zero => simp [joined]
  | succ m ih => rw [sum_range_succ, ih, add_mul, one_mul, joined_add, pow256, mul_comm m 256]; congr 2; ring_nf
theorem simpleBitUnpack_pack (w : R) (y : ℕ) (h : ∀ i : Fin 256, 0 ≤ w[i] ∧ w[i].toNat < 2 ^ bitlen y) :
    simpleBitUnpack (simpleBitPack w y) y = w := by
  refine Vector.ext fun i hi => (simpleBitUnpack_get _ y ⟨i, hi⟩).trans ?_
  rw [show simpleBitPack w y = packed _ Int.toNat w from simpleBitPack_form .., packed_digit _ _ w fun i => (h i).2]
  exact Int.toNat_of_nonneg (h ⟨i, hi⟩).1
theorem bitUnpack_pack (w : R) (a y : ℕ) (h : ∀ i : Fin 256, w[i] ≤ y ∧ ((y : ℤ) - w[i]).toNat < 2 ^ bitlen (a + y)) :
    bitUnpack (bitPack w a y) a y = w := by
  refine Vector.ext fun i hi => (bitUnpack_get _ a y ⟨i, hi⟩).trans ?_
  rw [show bitPack w a y = packed _ (fun x => ((y : ℤ) - x).toNat) w from bitPack_form .., packed_digit _ _ w fun i => (h i).2,
    Int.toNat_of_nonneg (sub_nonneg.2 (h ⟨i, hi⟩).1)]
  simp
theorem pack_simpleBitUnpack (v : Bytes) (y : ℕ) (h : v.length = 32 * bitlen y) : simpleBitPack (simpleBitUnpack v y) y = v := by
  refine eq_of_number (by rw [simpleBitPack_length, h]) ?_
  rw [show simpleBitPack _ y = packed _ Int.toNat _ from simpleBitPack_form .., number_packed _ _ _ (fun i => number v / 2 ^ (bitlen y * i) % 2 ^ bitlen y)
    fun i => by rw [simpleBitUnpack_get, Int.toNat_natCast, Nat.mod_mod], joined_digits, Nat.mod_eq_of_lt]
  have := number_lt v
  rwa [h, pow256, show 8 * (32 * bitlen y) = bitlen y * 256 by ring] at this
theorem pkEncode_pkDecode (_ : Stock p) (pk : Bytes) (hl : pk.length = p.pkLen) : pkEncode p (pkDecode p pk).1 (pkDecode p pk).2 = pk := by
  have b1 := bitlens.1; have b2 := bitlens.2.1
  have hd : bitlen (q - 1) - d = 10 := by rw [b1]; rfl
  rw [Params.pkLen, hd] at hl
  rw [hd] at b2
  simp only [pkEncode, pkDecode, hd, Vector.toList_ofFn, List.ofFn_eq_map, List.flatMap_map]
  have e : (List.finRange p.k).flatMap (fun i : Fin p.k => simpleBitPack (simpleBitUnpack (part pk (32 + 32 * 10 * i) (32 * 10)) (2 ^ 10 - 1)) (2 ^ 10 - 1)) =
      (List.range p.k).flatMap fun i => part pk (32 + 32 * 10 * i) (32 * 10) := by
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    refine List.flatMap_congr fun i _ => pack_simpleBitUnpack _ _ ?_
    have := i.isLt
    rw [b2, part, List.length_take, List.length_drop, hl]; omega
  erw [e, flatMap_part]
  rw [part, part, List.drop_zero, List.take_of_length_le (l := pk.drop 32) (by rw [List.length_drop, hl]; omega), List.take_append_drop]
/-- skDecode undoes skEncode on values in range. -/
theorem skDecode_skEncode (_ : Stock p) (s : Secret p) (hl : s.rho.length = 32 ∧ s.K.length = 32 ∧ s.tr.length = 64)
    (h1 : norm s.s1 ≤ p.eta) (h2 : norm s.s2 ≤ p.eta) (h0 : ∀ (i : Fin p.k) (j : Fin 256), -4096 < s.t0[i][j] ∧ s.t0[i][j] ≤ 4096) :
    skDecode p (skEncode p s) = s := by
  obtain ⟨rho, K, tr, s1, s2, t0⟩ := s
  obtain ⟨l1, l2, l3⟩ := hl
  simp only at l1 l2 l3 h1 h2 h0
  have he : p.eta + p.eta < 2 ^ bitlen (p.eta + p.eta) := Nat.lt_size_self _
  have small {m} (v : Vector R m) (hv : norm v ≤ p.eta) (i : Fin m) : bitUnpack (bitPack v[i] p.eta p.eta) p.eta p.eta = v[i] :=
    bitUnpack_pack _ _ _ fun j => by have := (norm_le v _).1 hv i j; constructor <;> omega
  have len (w : R) : (bitPack w p.eta p.eta).length = 32 * bitlen (2 * p.eta) := by rw [bitPack_length, two_mul]
  have b0 := bitlens.2.2.2.2.2.2.1
  have len0 (w : R) : (bitPack w (2 ^ (d - 1) - 1) (2 ^ (d - 1))).length = 32 * d := by rw [bitPack_length, b0]; rfl
  have l128 : (rho ++ K ++ tr).length = 128 := by simp [l1, l2, l3]
  have m1 := length_flatMap_const s1.toList (bitPack · p.eta p.eta) _ len
  have m2 := length_flatMap_const s2.toList (bitPack · p.eta p.eta) _ len
  rw [Vector.length_toList] at m1 m2
  simp only [skDecode, skEncode, Secret.mk.injEq]
  refine ⟨?_, ?_, ?_, Vector.ext fun i hi => ?_, Vector.ext fun i hi => ?_, Vector.ext fun i hi => ?_⟩
  · simp only [List.append_assoc]; exact part_append_left _ _ l1
  · simp only [List.append_assoc]; exact (part_append_right _ _ 0 _ l1).trans (part_append_left _ _ l2)
  · simp only [List.append_assoc]
    exact (part_append_right _ _ 32 _ l1).trans ((part_append_right _ _ 0 _ l2).trans (part_append_left _ _ l3))
  · rw [Vector.getElem_ofFn, List.append_assoc _ _ (List.flatMap _ t0.toList), List.append_assoc _ (List.flatMap _ s1.toList),
      part_append_right _ _ _ _ l128, part_flatMap _ _ _ len _ i (by simpa using hi), Vector.getElem_toList]
    exact small s1 h1 ⟨i, hi⟩
  · rw [Vector.getElem_ofFn, List.append_assoc _ _ (List.flatMap _ t0.toList), mul_add, ← add_assoc,
      part_append_right _ _ _ _ (by rw [List.length_append, l128, m1]), part_flatMap _ _ _ len _ i (by simpa using hi), Vector.getElem_toList]
    exact small s2 h2 ⟨i, hi⟩
  · rw [Vector.getElem_ofFn, part_append_right _ _ _ _ (by rw [List.length_append, List.length_append, l128, m1, m2]; ring),
      ← List.append_nil (List.flatMap _ t0.toList), part_flatMap _ _ _ len0 _ i (by simpa using hi), Vector.getElem_toList]
    refine bitUnpack_pack _ _ _ fun j => ?_
    have := h0 ⟨i, hi⟩ j
    rw [b0, show ((2 ^ (d - 1) : ℕ) : ℤ) = 4096 from rfl]
    simp only [Fin.getElem_fin] at this ⊢
    constructor <;> omega
/-! ## Hints (Fips204.Proof.HintUnpack has lastOf, firstOf and Hinted, and Fips204.Proof.HintPack the lemmas on HintBitPack) -/
theorem hintBitUnpack_eq_none (y : Bytes) : hintBitUnpack p y = none ↔ ¬ Hinted p y :=
  ⟨fun e H => (by obtain ⟨h, f, -⟩ := (hintBitUnpack_cases y).1 H; rw [e] at f; cases f), (hintBitUnpack_cases y).2⟩
theorem hintBitUnpack_eq_some (y : Bytes) (h : Vector R2 p.k) : hintBitUnpack p y = some h ↔ Hinted p y ∧
    ∀ (i : Fin p.k) (c : Fin 256), (h[i][c] = true ↔ ∃ j, firstOf p y i ≤ j ∧ j < lastOf p y i ∧ y.getD j 0 = c) := by
  refine ⟨fun e => ?_, fun ⟨H, t⟩ => ?_⟩
  · have H : Hinted p y := not_not.1 fun n => by rw [(hintBitUnpack_eq_none y).2 n] at e; cases e
    obtain ⟨h', f, t⟩ := (hintBitUnpack_cases y).1 H
    obtain rfl : h = h' := Option.some.inj (e.symm.trans f)
    exact ⟨H, t⟩
  · obtain ⟨h', f, t'⟩ := (hintBitUnpack_cases y).1 H
    rw [f]
    exact congrArg some (Vector.ext fun i hi => Vector.ext fun c hc =>
      Bool.eq_iff_iff.2 ((t' ⟨i, hi⟩ ⟨c, hc⟩).trans (t ⟨i, hi⟩ ⟨c, hc⟩).symm))
end Fips204
