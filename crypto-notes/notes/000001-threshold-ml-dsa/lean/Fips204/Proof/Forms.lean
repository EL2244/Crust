import Fips204.Statement.Algorithms
import Fips204.Proof.Keccak
import Forms.MlDsa
import Mathlib.Tactic.Ring
/-! # The algorithms without a hash, on lists

A theorem NAME_form gives an algorithm of Fips204.Statement.Algorithms in the form with which proofs compute, and is the
equation by which rw and simp unfold NAME. A theorem NAME_std gives it on values of note 000014. -/
namespace Fips204
open Standards hiding Bytes Bits
open Standards.Fips204 hiding q d bitlen R Rq pkEncode pkDecode skEncode skDecode sigEncode sigDecode w1Encode zetas
open Agree Agree.MlDsa Adapt
variable (p : Params) {n : ℕ}

/-- A parameter set of note 000014 as one of this note. -/
abbrev Adapt.ofSet [P : ParameterSet] : Params := ⟨τ, lam, γ₁, γ₂, k, ℓ, η, ω, P.range⟩
theorem Adapt.exists_ofSet : ∃ P, p = @ofSet P := ⟨p.set, rfl⟩

theorem Adapt.part_bytesIn (X : Standards.Bytes) (i n) : part (bytesIn X) i n = bytesIn (MlDsa.part X i n) := by
  simp [part, MlDsa.part, bytesIn]
theorem Adapt.bytesIn_inj {X Y : Standards.Bytes} : bytesIn X = bytesIn Y ↔ X = Y :=
  ⟨fun h => by simpa using congrArg bytesOut h, congrArg _⟩
theorem Adapt.fit_eq (x : Bytes) : fit n x = .ofFn fun i => .ofFin (x.getD i 0) := by
  ext1 i hi
  by_cases e : i < x.length <;> simp [fit, first, List.getElem_append, e] <;> rfl
theorem Adapt.fit_bytesIn (v : 𝔹 n) : fit n (bytesIn v.toList) = v := by ext i hi; simp [fit_eq, bytesIn, hi]
theorem Adapt.bytesIn_fit {x : Bytes} (h : x.length = n) : bytesIn (fit n x).toList = x :=
  List.ext_getElem (by simp [h]) fun i _ hi => by simp [fit_eq, bytesIn, hi]
theorem Adapt.getD_fit (x : Bytes) {i : ℕ} (h : i < n) : (fit n x).toList.getD i 0 = (bytesOut x).getD i 0 := by
  by_cases e : i < x.length <;> simp [fit_eq, h, e] <;> rfl
theorem Adapt.take_part_fit (x : Bytes) {a m : ℕ} (h : a + m ≤ n) :
    (bytesIn (MlDsa.part (fit n x).toList a m)).take (x.length - a) = part x a m := by
  refine List.ext_getElem (by simp [part, MlDsa.part]; omega) fun i h1 h2 => ?_
  simp [part, MlDsa.part] at h1 h2
  simp [part, MlDsa.part, bytesIn, fit_eq, show a + i < x.length by omega]
theorem Adapt.field_congr {u v : Standards.Bytes} {c i m : ℕ} (hi : i < 256) (hm : m = 32 * c) (h : ∀ j < m, u.getD j 0 = v.getD j 0) :
    field c u i = field c v i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [field, testBit_natOfBitsLsb, List.getElem?_take, List.getElem?_drop]
  split
  next hj =>
    have : i * c + c ≤ 256 * c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c hi
    rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, Agree.Keccak.getD_bits, Agree.Keccak.getD_bits, h _ (by omega)]
  next => rfl
theorem Adapt.field_part_fit (x : Bytes) {a c i : ℕ} (hi : i < 256) (h : a + 32 * c ≤ n) :
    field c (MlDsa.part (fit n x).toList a (32 * c)) i = field c (bytesOut (part x a (32 * c))) i :=
  field_congr hi rfl fun j hj => by
    have := getD_fit (n := n) x (i := a + j) (by omega)
    simpa [part, MlDsa.part, List.getElem?_take, hj, List.getD_eq_getElem?_getD] using this

/-! ## Numbers, bits and bytes -/

theorem bitlen_std {a : ℕ} (h : 0 < a) : bitlen a = Standards.Fips204.bitlen a :=
  eq_of_forall_ge_iff fun n => by rw [bitlen, Nat.size_le, Standards.Fips204.bitlen, Nat.succ_le_iff, Nat.log2_lt h.ne']

theorem modpm_std (m : ℤ) (α : ℕ) [NeZero α] : Common.modpm m α = m mod± α := by
  have := Int.emod_nonneg m (b := α) (by simpa using NeZero.ne α)
  simp only [Common.modpm, modPM, val_mod]
  split_ifs <;> omega

theorem integerToBits_std (x α) : integerToBits x α = (List.range α).map x.testBit := by
  unfold integerToBits; exact toList_IntegerToBits ..
theorem integerToBits_form (x α : ℕ) : integerToBits x α = ((List.range α).map fun i => x / 2 ^ i % 2 = 1 : Bits) := by
  simp only [integerToBits_std, ← Nat.testBit_eq_decide_div_mod_eq]
attribute [eqns integerToBits_form] integerToBits

theorem bitsToInteger_std (y) : bitsToInteger y = natOfBitsLsb y := by
  unfold bitsToInteger; exact BitsToInteger_eq _
theorem bitsToInteger_form (y : Bits) : bitsToInteger y = (y.foldr (fun bit x => 2 * x + bit.toNat) 0 : ℕ) := by
  simp only [bitsToInteger_std, natOfBitsLsb, Nat.add_comm]
attribute [eqns bitsToInteger_form] bitsToInteger

theorem integerToBytes_std (x α) : integerToBytes x α = bytesIn (IntegerToBytes x α).toList := by
  rw [toList_IntegerToBytes, bytesIn, List.map_map]; rfl
theorem integerToBytes_form (x α : ℕ) : integerToBytes x α = (List.range α).map fun i => .ofNat 256 (x / 256 ^ i) := rfl
theorem bytesToBits_std (z : Standards.Bytes) : bytesToBits (bytesIn z) = bitsOfBytesLsb z := by
  unfold bytesToBits; rw [toList_BytesToBits, bytesOut_bytesIn]
theorem bytesToBits_form (z : Bytes) : bytesToBits z = (z.flatMap fun x : Fin 256 => integerToBits x 8 : Bits) := by
  unfold bytesToBits
  simp only [toList_BytesToBits, bitsOfBytesLsb, List.flatMap_map, integerToBits_std]
  exact List.flatMap_congr fun b _ => List.ext_getElem (by simp) fun i _ _ => by simp
attribute [eqns bytesToBits_form] bytesToBits

theorem Adapt.add_bit : ∀ (x : Byte) (e : Fin 8) (c : Bool), (∀ j : Fin 8, e ≤ j → x[j] = false) →
    ∀ j : Fin 8, (x + (c.toNat * 2 ^ e.val : Nat))[j] = if j = e then c else x[j] := by decide +kernel
theorem Adapt.getElem_BitsToBytes {α} (b : Vector Bool α) (i j : ℕ) (hi) (hj : j < 8) :
    (BitsToBytes b)[i][j] = b.toList.getD (8 * i + j) false := by
  simp only [BitsToBytes, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  refine foldl_finRange (fun t (B : 𝔹 (ceilDiv α 8)) => ∀ i j (hi : i < ceilDiv α 8) (hj : j < 8),
    B[i][j] = if 8 * i + j < t then b.toList.getD (8 * i + j) false else false) (by simp) (fun t B ih i j hi hj => ?_) i j hi hj
    |>.trans (by
      split
      · rfl
      · next h => simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show b.toList.length ≤ _ by simpa using h)])
  rw [Vector.getElem_set]
  split
  next e =>
    subst e
    refine (add_bit _ ⟨t % 8, by omega⟩ _ (fun j (h : t.val % 8 ≤ j.val) =>
      (ih _ j _ j.isLt).trans (by simp; omega)) ⟨j, hj⟩).trans ?_
    simp only [Fin.mk.injEq, Fin.getElem_fin, ih]
    grind
  next e => rw [ih]; grind
theorem bitsToBytes_form (y : Bits) : bitsToBytes y = ((List.range ((y.length + 7) / 8)).map fun j => .ofNat 256 (bitsToInteger (part y (8 * j) 8)) : Bytes) := by
  unfold bitsToBytes
  refine List.ext_getElem (by rw [length_bytesIn, Vector.length_toList]; simp [ceilDiv]) fun i _ hi => ?_
  simp only [bytesIn, List.getElem_map, List.getElem_range, bitsToInteger_std, Vector.getElem_toList]
  refine congrArg BitVec.toFin (BitVec.eq_of_getElem_eq fun j hj => ?_ : _ = BitVec.ofNat 8 _)
  rw [getElem_BitsToBytes]
  simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, part, hj, whole, List.getElem?_take]
attribute [eqns bitsToBytes_form] bitsToBytes

theorem bitsToBytes_std {X : Standards.Bytes} {y : Bits} (h : bitsOfBytesLsb X = y) : bitsToBytes y = bytesIn X := by
  subst h
  refine List.ext_getElem (by simp [bitsToBytes]; omega) fun i _ hi => ?_
  simp only [bitsToBytes, bytesIn, List.getElem_map, List.getElem_range, bitsToInteger_std]
  refine congrArg BitVec.toFin (BitVec.eq_of_getLsbD_eq fun j hj => ?_ : BitVec.ofNat 8 _ = _)
  have := Agree.Keccak.getD_bits X (8 * i + j)
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega] at this
  simp at hi
  simpa [BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, part, hj, hi, -BitVec.getLsbD_eq_getElem] using this


theorem coeffFromThreeBytes_form (b0 b1 b2 : Fin 256) : coeffFromThreeBytes b0 b1 b2 = (let b2' := if b2.val > 127 then b2.val - 128 else b2.val
  let z := 2 ^ 16 * b2' + 2 ^ 8 * b1.val + b0.val
  if z < q then some z else none : Option Fq) := by
  have (n : ℕ) : (if n < q then some (n : Fq) else none) = if h : n < q then some ⟨n, h⟩ else none := by
    split
    · exact congrArg some (Fin.ext (ZMod.val_cast_of_lt (n := q) ‹_›))
    · rfl
  unfold coeffFromThreeBytes
  simp only [CoeffFromThreeBytes, this, BitVec.toNat_ofFin]
  split <;> rfl
attribute [eqns coeffFromThreeBytes_form] coeffFromThreeBytes

theorem coeffFromHalfByte_form (x : ℕ) : coeffFromHalfByte p x = (if p.eta = 2 ∧ x < 15 then some (2 - (x % 5 : ℕ)) else if p.eta = 4 ∧ x < 9 then some (4 - x) else none : Option ℤ) := by
  obtain ⟨P, rfl⟩ := exists_ofSet p
  unfold coeffFromHalfByte
  simp only [CoeffFromHalfByte, Fin.lt_def, show (15 : Fin 16).val = 15 from rfl, show (9 : Fin 16).val = 9 from rfl]
  split_ifs <;> first | omega | simp
attribute [eqns coeffFromHalfByte_form] coeffFromHalfByte

theorem simpleBitPack_form (w : R) (y : ℕ) : simpleBitPack w y = (bitsToBytes (w.toList.flatMap fun x => integerToBits x.toNat (bitlen y)) : Bytes) := by
  unfold simpleBitPack; refine (Seal.wrap_eq _).trans ?_; split
  next h => simp only [bitlen_std h.1, integerToBits_std, bitsToBytes_std (bits_SimpleBitPack w y h.2)]
  next => rfl
attribute [eqns simpleBitPack_form] simpleBitPack

theorem simpleBitPack_std (w : R) {b} (hb : 0 < b) (h) : simpleBitPack w b = bytesIn (SimpleBitPack w b h).toList := by
  unfold simpleBitPack; refine (Seal.wrap_eq _).trans ?_; exact dif_pos ⟨hb, h⟩
theorem bitPack_form (w : R) (a y : ℕ) : bitPack w a y = (bitsToBytes (w.toList.flatMap fun x : ℤ => integerToBits (y - x).toNat (bitlen (a + y))) : Bytes) := by
  unfold bitPack; refine (Seal.wrap_eq _).trans ?_; split
  next h => simp only [bitlen_std h.1, integerToBits_std, bitsToBytes_std (bits_BitPack w a y h.2)]
  next => rfl
attribute [eqns bitPack_form] bitPack

theorem bitPack_std (w : R) {a b} (hb : 0 < a + b) (h) : bitPack w a b = bytesIn (BitPack w a b h).toList := by
  unfold bitPack; refine (Seal.wrap_eq _).trans ?_; exact dif_pos ⟨hb, h⟩
theorem simpleBitUnpack_std (v : Bytes) (b) :
    simpleBitUnpack v b = .ofFn fun i => (field (bitlen b) (bytesOut v) i : ℤ) := by
  unfold simpleBitUnpack; refine (Seal.wrap_eq _).trans ?_; split
  next h =>
    rw [SimpleBitUnpack_eq, bitlen_std h]
    exact congrArg _ (funext fun i => congrArg _ (field_congr i.isLt rfl fun j hj => getD_fit v hj))
  next h => obtain rfl : b = 0 := (by omega); ext; simp [field, bitlen, natOfBitsLsb]
theorem simpleBitUnpack_form (v : Bytes) (y : ℕ) : simpleBitUnpack v y = (let c := bitlen y; let z := bytesToBits v
  Vector.ofFn fun i => bitsToInteger (part z (i * c) c) : R) := by
  rw [simpleBitUnpack_std, ← bytesIn_bytesOut v]
  simp only [bytesToBits_std, bitsToInteger_std, bytesOut_bytesIn]; rfl
attribute [eqns simpleBitUnpack_form] simpleBitUnpack

theorem bitUnpack_std (v : Bytes) (a b) :
    bitUnpack v a b = .ofFn fun i => (b : ℤ) - field (bitlen (a + b)) (bytesOut v) i := by
  unfold bitUnpack; refine (Seal.wrap_eq _).trans ?_; split
  next h =>
    rw [BitUnpack_eq, bitlen_std h]
    exact congrArg _ (funext fun i => congrArg _ (congrArg _ (field_congr i.isLt rfl fun j hj => getD_fit v hj)))
  next h => obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := (by omega); ext; simp [field, bitlen, natOfBitsLsb]
theorem bitUnpack_form (v : Bytes) (a y : ℕ) : bitUnpack v a y = (let c := bitlen (a + y); let z := bytesToBits v
  Vector.ofFn fun i => y - bitsToInteger (part z (i * c) c) : R) := by
  rw [bitUnpack_std, ← bytesIn_bytesOut v]
  simp only [bytesToBits_std, bitsToInteger_std, bytesOut_bytesIn]; rfl
attribute [eqns bitUnpack_form] bitUnpack

theorem Adapt.flatMap_bytesIn {α n m} (v : Vector α n) {f : α → Bytes} {g : Fin n → 𝔹 m}
    (h : ∀ i, f v[i] = bytesIn (g i).toList) : v.toList.flatMap f = bytesIn (Vector.ofFn g).flatten.toList := by
  rw [toList_flatten, bytesIn, List.map_flatMap, show v.toList = (List.finRange n).map (v[·]) from
    List.ext_getElem (by simp) (by simp), List.flatMap_map]
  exact List.flatMap_congr fun i _ => h i
theorem ones_std {k} (h : Vector R₂ k) : (h.toList.map (·.count true)).sum = ones h := by
  rw [ones, ← Vector.sum_toList, Vector.toList_map]; rfl

theorem Adapt.sizes : bitlen (q - 1) = 23 ∧ bitlen (2 ^ (23 - 13) - 1) = 10 ∧ bitlen (2 ^ 12 - 1 + 2 ^ 12) = 13 ∧
    bitlen (2 * p.eta) = Standards.Fips204.bitlen (p.eta + p.eta) ∧ bitlen (p.eta + p.eta) = Standards.Fips204.bitlen (p.eta + p.eta) ∧
    bitlen (p.gamma1 - 1) = Standards.Fips204.bitlen (p.gamma1 - 1) ∧
    bitlen (p.gamma1 - 1 + p.gamma1) = Standards.Fips204.bitlen (p.gamma1 - 1 + p.gamma1) ∧ 0 < p.eta + p.eta ∧
    0 < p.gamma1 - 1 + p.gamma1 ∧ 0 < (q - 1) / (2 * p.gamma2) - 1 := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := p.range
  refine ⟨by decide, by decide, by decide, Nat.two_mul p.eta ▸ bitlen_std (by omega), bitlen_std (by omega),
    bitlen_std (by omega), bitlen_std (by omega), by omega, by omega, ?_⟩
  rcases h2 with h | h <;> rw [h] <;> decide

/-! ## Hints and encodings -/

theorem hintBitPack_std (h : Vector R2 p.k) (w) : hintBitPack p h = bytesIn (@HintBitPack p.set h w).toList := by
  unfold hintBitPack; refine (Seal.wrap_eq _).trans ?_; exact dif_pos w
theorem hintBitPack_over {h : Vector R2 p.k} (w : ¬ (h.toList.map (·.count true)).sum ≤ p.omega) :
    hintBitPack p h = List.replicate (p.omega + p.k) 0 := by
  unfold hintBitPack; refine (Seal.wrap_eq _).trans ?_; exact dif_neg (ones_std h ▸ w)
theorem hintBitPack_form (h : Vector R2 p.k) (w : (h.toList.map (·.count true)).sum ≤ p.omega) : hintBitPack p h = (Id.run do
  let mut y : Bytes := List.replicate (p.omega + p.k) 0
  let mut index := 0
  for i in List.finRange p.k do
    for j in List.finRange 256 do
      if h[i][j] then
        y := y.set index j
        index := index + 1
    y := y.set (p.omega + i) (.ofNat 256 index)
  return y : Bytes) := by
  obtain ⟨P, rfl⟩ := exists_ofSet p
  refine Eq.trans (hintBitPack_std _ h (ones_std h ▸ w)) (Eq.symm (?_ : _ = bytesIn (@HintBitPack P h (ones_std h ▸ w)).toList))
  simp only [toList_HintBitPack, ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    map_pure, Id.run_pure]
  refine congrArg Prod.fst ((congrArg (List.foldl _ · _) ?_).trans
    (List.foldl_hom (fun s : Standards.Bytes × ℕ => (bytesIn s.1, s.2)) fun s i => ?_))
  · simp [bytesIn]
  · rw [List.foldl_hom (fun s : Standards.Bytes × ℕ => (bytesIn s.1, s.2)) (g₁ := fun s j =>
      if h[i][j] then (s.1.set s.2 (.ofNat 8 j), s.2 + 1) else s) fun s j => by
        have : (BitVec.ofNat 8 j).toFin = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
        split <;> simp [bytesIn, List.map_set, this]]
    simp [bytesIn, List.map_set]
attribute [eqns hintBitPack_form] hintBitPack

theorem hintBitUnpack_form (y : Bytes) : hintBitUnpack p y = (do
  let mut h : Vector R2 p.k := .replicate _ (.replicate _ false)
  let mut index := 0
  for i in List.finRange p.k do
    let last := (y.getD (p.omega + i) 0).val
    if last < index ∨ last > p.omega then none
    let first := index
    for _ in List.range (last - first) do
      if index > first ∧ y.getD (index - 1) 0 ≥ y.getD index 0 then none
      h := h.set i (h[i].set (y.getD index 0) true)
      index := index + 1
  for i in List.range' index (p.omega - index) do
    if y.getD i 0 ≠ 0 then none
  return h : Option (Vector R2 p.k)) := by
  obtain ⟨P, rfl⟩ := exists_ofSet p
  unfold hintBitUnpack; refine (Seal.wrap_eq _).trans ?_; symm
  show _ = @HintBitUnpack P (fit (ω + k) y)
  have := P.range
  have e (i) (h : i < ω + k) : y.getD i 0 = (fit (ω + k) y)[i].toFin := by simp [fit_eq]
  generalize fit (ω + k) y = Y at e
  have inner (i : Fin k) (hy) (first) (L : List ℕ) (h : Vector R₂ k) (a) (ha : a + L.length = Y[ω + i.val].toNat) :
      (forIn L (h, a) fun _ s =>
        if s.2 > first ∧ y.getD (s.2 - 1) 0 ≥ y.getD s.2 0 then do
          none; pure (.yield (s.1.set i (s.1[i].set (y.getD s.2 0) true), s.2 + 1))
        else pure (.yield (s.1.set i (s.1[i].set (y.getD s.2 0) true), s.2 + 1))) =
      HintBitUnpack.while Y i hy first h a := by
    induction L generalizing h a with
    | nil => rw [HintBitUnpack.while, dif_neg (by simp at ha; omega)]; rfl
    | cons _ L ih =>
      simp only [List.length_cons] at ha
      rw [HintBitUnpack.while, dif_pos (by omega), List.forIn_cons, ← ih _ _ (by omega)]
      simp only [e a (by omega), e (a - 1) (by omega)]
      exact apply_ite (· >>= _) ..
  simp only [HintBitUnpack]
  congr 1
  · congr 1; funext i s
    simp only [e (ω + i) (by omega)]
    split
    next c => exact (show _ = none from dif_pos c).symm
    next c =>
      replace c : ¬ (Y[ω + i.val].toNat < s.2 ∨ Y[ω + i.val].toNat > ω) := c
      rw [dif_neg c, ← inner i _ _ (List.range (Y[ω + i.val].toNat - s.2)) _ _ (by simp; omega)]; rfl
  · funext s
    rw [show List.range' s.2 (ω - s.2) = (between s.2 (ω - 1)).map (·.val) from
      List.ext_getElem (by simp [between]; omega) (by simp [between]), List.forIn_map]
    congr 2; funext i _
    rw [e i (by omega)]
    exact if_congr (not_congr ⟨congrArg BitVec.ofFin, congrArg BitVec.toFin⟩) rfl rfl
attribute [eqns hintBitUnpack_form] hintBitUnpack

theorem hintBitUnpack_std (y : 𝔹 (p.omega + p.k)) : hintBitUnpack p (bytesIn y.toList) = @HintBitUnpack p.set y := by
  unfold hintBitUnpack; refine (Seal.wrap_eq _).trans ?_; exact congrArg _ (fit_bytesIn y)

theorem pkEncode_form (rho : Bytes) (t1 : Vector R p.k) : pkEncode p rho t1 = (rho ++ t1.toList.flatMap fun w => simpleBitPack w (2 ^ (bitlen (q - 1) - d) - 1) : Bytes) := by
  unfold pkEncode; refine (Seal.wrap_eq _).trans ?_; split
  next h =>
    simp only [Standards.Fips204.pkEncode, Vector.toList_cast, Vector.toList_append, bytesIn_append, bytesIn_fit h.1]
    exact congrArg _ (flatMap_bytesIn _ fun i => simpleBitPack_std _ (b := 1023) (by decide) _).symm
  next => rfl
attribute [eqns pkEncode_form] pkEncode

theorem pkEncode_std (ρ : 𝔹 32) (t₁ h) :
    pkEncode p (bytesIn ρ.toList) t₁ = bytesIn (@Standards.Fips204.pkEncode p.set ρ t₁ h).toList := by
  unfold pkEncode; refine (Seal.wrap_eq _).trans ?_; rw [dif_pos ⟨by simp, h⟩, fit_bytesIn]
theorem skEncode_form (s : Secret p) : skEncode p s = (s.rho ++ s.K ++ s.tr ++ s.s1.toList.flatMap (bitPack · p.eta p.eta) ++ s.s2.toList.flatMap (bitPack · p.eta p.eta) ++
    s.t0.toList.flatMap (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1))) : Bytes) := by
  unfold skEncode; refine (Seal.wrap_eq _).trans ?_; split
  next h =>
    symm
    refine Eq.trans ?_ (congrArg bytesIn (Vector.toList_append (ys := (Vector.ofFn fun i => BitPack s.t0[i] 4095 4096
      (h.2.2.2 i)).flatten))).symm
    simp only [Vector.toList_append, bytesIn_append, bytesIn_fit h.1.1, bytesIn_fit h.1.2.1, bytesIn_fit h.1.2.2]
    rw [flatMap_bytesIn _ fun i => bitPack_std _ (sizes p).2.2.2.2.2.2.2.1 (h.2.1 i),
      flatMap_bytesIn _ fun i => bitPack_std _ (sizes p).2.2.2.2.2.2.2.1 (h.2.2.1 i)]
    exact congrArg _ (flatMap_bytesIn s.t0 (f := (bitPack · 4095 4096)) fun i => bitPack_std _ (by decide) (h.2.2.2 i))
  next => rfl
attribute [eqns skEncode_form] skEncode

theorem skEncode_std (ρ K : 𝔹 32) (tr : 𝔹 64) (s₁ s₂ t₀ h) :
    skEncode p ⟨bytesIn ρ.toList, bytesIn K.toList, bytesIn tr.toList, s₁, s₂, t₀⟩ =
      bytesIn (@Standards.Fips204.skEncode p.set ρ K tr s₁ s₂ t₀ h).toList := by
  unfold skEncode; refine (Seal.wrap_eq _).trans ?_; rw [dif_pos ⟨by simp, h⟩]; simp only [fit_bytesIn]
theorem sigEncode_form (ct : Bytes) (z : Vector R p.l) (h : Vector R2 p.k) : sigEncode p ct z h = (ct ++ z.toList.flatMap (bitPack · (p.gamma1 - 1) p.gamma1) ++ hintBitPack p h : Bytes) := by
  unfold sigEncode; refine (Seal.wrap_eq _).trans ?_; split
  next v =>
    simp only [Standards.Fips204.sigEncode, Vector.toList_cast, Vector.toList_append, bytesIn_append, hintBitPack_std p h v.2.2,
      ]
    erw [bytesIn_fit v.1, flatMap_bytesIn _ fun i => bitPack_std _ (sizes p).2.2.2.2.2.2.2.2.1 (v.2.1 i)]; rfl
  next => rfl
attribute [eqns sigEncode_form] sigEncode

theorem sigEncode_std (c : 𝔹 (p.lambda / 4)) (z h hz) :
    sigEncode p (bytesIn c.toList) z h = bytesIn (@Standards.Fips204.sigEncode p.set c z h hz).toList := by
  unfold sigEncode; refine (Seal.wrap_eq _).trans ?_; rw [dif_pos ⟨by simp, hz⟩, fit_bytesIn]
theorem w1Encode_form (w1 : Vector R p.k) : w1Encode p w1 = (w1.toList.flatMap (simpleBitPack · ((q - 1) / (2 * p.gamma2) - 1)) : Bytes) := by
  unfold w1Encode; refine (Seal.wrap_eq _).trans ?_; split
  next h =>
    simp only [Standards.Fips204.w1Encode, Vector.toList_cast]
    exact (flatMap_bytesIn _ fun i => simpleBitPack_std _ (sizes p).2.2.2.2.2.2.2.2.2 _).symm
  next => rfl
attribute [eqns w1Encode_form] w1Encode

theorem w1Encode_std (w h) : w1Encode p w = bytesIn (@Standards.Fips204.w1Encode p.set w h).toList := by
  unfold w1Encode; refine (Seal.wrap_eq _).trans ?_; exact dif_pos h
theorem Adapt.take_str {n m : ℕ} (v : 𝔹 n) (h : n ≤ m) : (bytesIn v.toList).take m = bytesIn v.toList :=
  List.take_of_length_le (by simpa using h)
theorem pkDecode_cut (pk : Bytes) : pkDecode p pk = let x := @Standards.Fips204.pkDecode p.set (fit _ pk)
    ((bytesIn x.1.toList).take pk.length, x.2) := by
  unfold pkDecode; refine (Seal.wrap_eq _).trans ?_; dsimp only; split
  next h =>
    rw [(@MlDsa.pkDecode_eq p.set _).1]
    exact Prod.ext ((take_part_fit pk (a := 0) (by omega)).trans (List.take_of_length_le (Nat.le_of_lt h))).symm rfl
  next h => rw [take_str _ (by omega)]
theorem skDecode_cut (sk : Bytes) : skDecode p sk = let x := @Standards.Fips204.skDecode p.set (fit _ sk)
    ⟨(bytesIn x.1.toList).take sk.length, (bytesIn x.2.1.toList).take (sk.length - 32),
      (bytesIn x.2.2.1.toList).take (sk.length - 64), x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩ := by
  unfold skDecode; refine (Seal.wrap_eq _).trans ?_; dsimp only; split
  next h =>
    obtain ⟨h1, h2, h3, -⟩ := @MlDsa.skDecode_eq p.set (fit _ sk)
    rw [h1, h2, h3, take_part_fit sk (by omega), take_part_fit sk (by omega)]
    exact congrArg (Secret.mk · _ _ _ _ _) (take_part_fit sk (a := 0) (by omega)).symm
  next h => rw [take_str _ (by omega), take_str _ (by omega), take_str _ (by omega)]
theorem sigDecode_cut (sig : Bytes) : sigDecode p sig = let x := @Standards.Fips204.sigDecode p.set (fit _ sig)
    ((bytesIn x.1.toList).take sig.length, x.2) := by
  unfold sigDecode; refine (Seal.wrap_eq _).trans ?_; dsimp only; split
  next h =>
    rw [(@MlDsa.sigDecode_eq p.set _).1]
    exact Prod.ext ((take_part_fit sig (a := 0) (m := @lam p.set / 4) (by omega)).trans (List.take_of_length_le (Nat.le_of_lt h))).symm rfl
  next h => rw [take_str _ (Nat.le_of_not_lt h)]
theorem pkDecode_form (pk : Bytes) : pkDecode p pk = (let m := 32 * (bitlen (q - 1) - d)
  (part pk 0 32, Vector.ofFn fun i => simpleBitUnpack (part pk (32 + m * i) m) (2 ^ (bitlen (q - 1) - d) - 1)) : Bytes × Vector R p.k) := by
  obtain ⟨P, rfl⟩ := exists_ofSet p
  rw [pkDecode_cut]
  show (let x := @Standards.Fips204.pkDecode P (fit (32 + 32 * k * 10) pk); ((bytesIn x.1.toList).take pk.length, x.2)) = _
  obtain ⟨h1, h2⟩ := @MlDsa.pkDecode_eq P (fit (32 + 32 * k * 10) pk)
  simp only [h1, h2, simpleBitUnpack_std, (sizes ofSet).1, d, (sizes ofSet).2.1]
  refine Prod.ext (take_part_fit pk (a := 0) (by omega))
    (congrArg Vector.ofFn (funext fun i => congrArg Vector.ofFn (funext fun j => congrArg Nat.cast ?_)))
  exact field_part_fit pk (c := 10) j.isLt (by have := piece_le (n := 320) (k := k) i; show _ ≤ 32 + 32 * k * 10; omega)
attribute [eqns pkDecode_form] pkDecode

theorem skDecode_form (sk : Bytes) : skDecode p sk = (let m := 32 * bitlen (2 * p.eta)
  ⟨part sk 0 32, part sk 32 32, part sk 64 64, Vector.ofFn fun i => bitUnpack (part sk (128 + m * i) m) p.eta p.eta,
    Vector.ofFn fun i => bitUnpack (part sk (128 + m * (p.l + i)) m) p.eta p.eta,
    Vector.ofFn fun i => bitUnpack (part sk (128 + m * (p.l + p.k) + 32 * d * i) (32 * d)) (2 ^ (d - 1) - 1) (2 ^ (d - 1))⟩ : Secret p) := by
  obtain ⟨P, rfl⟩ := exists_ofSet p
  rw [skDecode_cut]
  have l := sk_length
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := @MlDsa.skDecode_eq P (fit _ sk)
  refine Eq.trans (congr (congr (congr (congr (congr (congrArg (Secret.mk (p := ofSet)) (congrArg (List.take _ <| bytesIn ·) h1))
    (congrArg (List.take _ <| bytesIn ·) h2)) (congrArg (List.take _ <| bytesIn ·) h3)) h4) h5) h6) ?_
  clear h1 h2 h3 h4 h5 h6
  have s := sizes ofSet
  simp only [ofSet] at s
  simp only [bitUnpack_std, d, s, Secret.mk.injEq, Standards.Fips204.d] at l ⊢
  generalize Standards.Fips204.bitlen (η + η) = c at l ⊢
  generalize 32 + 32 + 64 + 32 * ((ℓ + k) * Standards.Fips204.bitlen (2 * η) + 13 * k) = N at l ⊢
  refine ⟨take_part_fit sk (a := 0) (by omega), take_part_fit sk (by omega), take_part_fit sk (by omega), ?_, ?_, ?_⟩ <;>
    refine congrArg Vector.ofFn (funext fun i => congrArg Vector.ofFn (funext fun j => ?_))
  · rw [field_part_fit sk j.isLt (by have := piece_le (n := 32 * c) (k := ℓ) i; omega)]
  · rw [field_part_fit sk j.isLt (by have := piece_le (n := 32 * c) (k := k) i; omega), Nat.mul_add, Nat.mul_comm _ ℓ, Nat.add_assoc]
  · rw [show 416 = 32 * 13 from rfl, field_part_fit sk j.isLt (by have := piece_le (n := 416) (k := k) i; omega), Nat.mul_add,
      Nat.mul_comm _ ℓ, Nat.mul_comm _ k, ← Nat.add_assoc]; rfl
attribute [eqns skDecode_form] skDecode

theorem sigDecode_form (sig : Bytes) : sigDecode p sig = (let m := 32 * (1 + bitlen (p.gamma1 - 1))
  (part sig 0 (p.lambda / 4), Vector.ofFn fun i => bitUnpack (part sig (p.lambda / 4 + m * i) m) (p.gamma1 - 1) p.gamma1,
    hintBitUnpack p (part sig (p.lambda / 4 + m * p.l) (p.omega + p.k))) : Bytes × Vector R p.l × Option (Vector R2 p.k)) := by
  obtain ⟨P, rfl⟩ := exists_ofSet p
  rw [sigDecode_cut]
  have l := σ_length
  obtain ⟨h1, h2, y, h3, h4⟩ := @MlDsa.sigDecode_eq P (fit _ sig)
  have s := sizes ofSet
  simp only [ofSet] at s
  refine Prod.ext ?_ (Prod.ext (h2.trans ?_) (h4.trans ?_))
  · dsimp only; erw [h1]; exact take_part_fit sig (a := 0) (by omega)
  · simp only [bitUnpack_std, s, ← bitlen_γ₁]
    refine congrArg Vector.ofFn (funext fun i => congrArg Vector.ofFn (funext fun j => ?_))
    rw [field_part_fit sig j.isLt (by have := piece_le (n := 32 * Standards.Fips204.bitlen (γ₁ - 1 + γ₁)) (k := ℓ) i; rw [bitlen_γ₁] at *; omega)]
  · unfold hintBitUnpack; refine Eq.trans ?_ (Seal.wrap_eq _).symm
    refine congrArg (@HintBitUnpack P) (Vector.ext fun i hi => ?_)
    rw [← Vector.getElem_toList (by simpa using hi), List.getElem_of_eq h3]
    simp only [s, bitlen_γ₁]
    simp [fit_eq, part, List.getElem?_take, Nat.mul_comm, hi]
attribute [eqns sigDecode_form] sigDecode

/-! ## Rounding -/

theorem Adapt.val_mod_q (r : Z Standards.Fips204.q) : ((r.val mod Standards.Fips204.q).val : ℤ) = r.val := by
  have := r.isLt; simp only [val_mod, Standards.Fips204.q] at *; omega
theorem power2Round_form (r : Fq) : power2Round r = (let r0 := modpm r.val (2 ^ d)
  ((r.val - r0) / 2 ^ d, r0) : ℤ × ℤ) := by
  unfold power2Round; change Z Standards.Fips204.q at r; simp only [Power2Round, val_mod_q, ← modpm_std]; rfl
attribute [eqns power2Round_form] power2Round

theorem decompose_form (r : Fq) : decompose p r = (let r0 := modpm r.val (2 * p.gamma2)
  if r.val - r0 = q - 1 then (0, r0 - 1) else ((r.val - r0) / (2 * p.gamma2), r0) : ℤ × ℤ) := by
  unfold decompose; change Z Standards.Fips204.q at r; simp only [Decompose, val_mod_q, ← modpm_std]; rfl
attribute [eqns decompose_form] decompose

theorem highBits_form (r : Fq) : highBits p r = ((decompose p r).1 : ℤ) := by
  unfold highBits decompose; rfl
attribute [eqns highBits_form] highBits

theorem lowBits_form (r : Fq) : lowBits p r = ((decompose p r).2 : ℤ) := by
  unfold lowBits decompose; rfl
attribute [eqns lowBits_form] lowBits

theorem makeHint_form (z r : Fq) : makeHint p z r = (highBits p r ≠ highBits p (r + z) : Bool) := by
  unfold makeHint highBits; exact decide_eq_decide.2 Iff.rfl
attribute [eqns makeHint_form] makeHint

theorem useHint_form (h : Bool) (r : Fq) : useHint p h r = (let m : ℕ := (q - 1) / (2 * p.gamma2)
  let (r1, r0) := decompose p r
  if h ∧ r0 > 0 then (r1 + 1) % m else if h ∧ r0 ≤ 0 then (r1 - 1) % m else r1 : ℤ) := by
  letI := p.set
  have (x : ℤ) : ((x mod ((q - 1) / (2 * γ₂))).val : ℤ) = x % ((q - 1) / (2 * γ₂) : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 (NeZero.ne _)))
  unfold useHint decompose
  simp only [UseHint, this]; rfl
attribute [eqns useHint_form] useHint

/-! ## The transform -/

theorem bitRev8_form (m : ℕ) : bitRev8 m = (bitsToInteger (integerToBits m 8).reverse : ℕ) := by
  unfold bitRev8
  rw [BitRev8, BitsToInteger_eq, bitsToInteger_std, integerToBits_std]
  refine congrArg _ (List.ext_getElem (by simp) fun i h _ => ?_)
  have h : i < 8 := by simpa using h
  simp only [Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range]
  rw [← Vector.getElem_toList (by simp; omega), List.getElem_of_eq (toList_IntegerToBits ..), List.getElem_map, List.getElem_range]
  exact (Nat.testBit_mod_two_pow m 8 _).trans (by rw [decide_eq_true (by omega)]; rfl)
attribute [eqns bitRev8_form] bitRev8

/-- The powers of 1753 in the order of Appendix B, but for place 0, which no algorithm reads. -/
def zetas : Rq := Vector.ofFn fun m => 1753 ^ bitRev8 m
/-- Entry j of w, where j is below 256 at each use. -/
def at' (w : Rq) (j : ℕ) : Fq := w[j]?.getD 0
theorem cast_std (x : ℤ) : (x : Fq) = x mod q :=
  Fin.ext (by have := ZMod.val_intCast (n := q) x; rw [val_mod, ← this]; rfl)
namespace Adapt
/-- `zeta` and `layer` in the types of the note. -/
def root (m : ℕ) : Fq := zeta m
def pass (len : ℕ) (lo hi : ℕ → Fq → Fq → Fq) (f : Rq) : Rq :=
  .ofFn fun x => if x % (2 * len) < len then lo (x / (2 * len)) (at' f x) (at' f (x + len))
    else hi (x / (2 * len)) (at' f (x - len)) (at' f x)

theorem at_eq (f : Rq) (x : ℕ) (h : x < 256) : at' f x = f[x] := entry_eq f x h

theorem zetas_eq {m} (h : m < 256) : at' zetas m = root m := by
  have e (m : Fin 256) : bitRev8 m = BitRev8 m := by unfold bitRev8; rw [Fin.ofNat_val_eq_self]
  have : root m = ((ζ : ℤ) ^ BitRev8 ⟨m, h⟩ : ℤ) := by
    simp only [root, zeta, Standards.Fips204.zetas, Fin.getElem_fin, Vector.getElem_ofFn, Fin.ofNat, Nat.mod_eq_of_lt h, cast_std]
    rfl
  rw [this, ← e, at_eq _ _ h, zetas, Vector.getElem_ofFn, Int.cast_pow, Int.cast_natCast, Nat.cast_ofNat]

theorem at_put (f : Rq) {j} (h : j < 256) (v x) : at' (f.setIfInBounds j v) x = if x = j then v else at' f x := by
  simp only [at', Vector.getElem?_setIfInBounds]; grind

/-- One pass of the outer loop of Algorithms 41 and 42, with the counter `i b` after `b` blocks. -/
theorem pass_eq {len} (hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) (lo hi : ℕ → Fq → Fq → Fq) (next i : ℕ → ℕ)
    (hi' : ∀ b, i (b + 1) = next (i b)) (step : ℕ → Rq → ℕ → Rq)
    (hstep : ∀ b < 128 / len, ∀ g j, j + len < 256 → ∀ x, at' (step (i (b + 1)) g j) x =
      if x = j then lo b (at' g j) (at' g (j + len))
      else if x = j + len then hi b (at' g j) (at' g (j + len)) else at' g x) (f : Rq) :
    (List.range' 0 (128 / len) (2 * len)).foldl (fun s start =>
      ((List.range' start len).foldl (step (next s.2)) s.1, next s.2)) (f, i 0) = (pass len lo hi f, i (128 / len)) := by
  have full : 0 < len ∧ 2 * len * (128 / len) = 256 := (by decide : ∀ len ∈ [1, 2, 4, 8, 16, 32, 64, 128],
    0 < len ∧ 2 * len * (128 / len) = 256) len hl
  have within (b) (hb : b < 128 / len) (g start n) (h : n ≤ len ∧ start + 2 * len ≤ 256) (x) :
      at' ((List.range' start n).foldl (step (i (b + 1))) g) x =
        if start ≤ x ∧ x < start + n then lo b (at' g x) (at' g (x + len))
        else if start + len ≤ x ∧ x < start + n + len then hi b (at' g (x - len)) (at' g x) else at' g x := by
    induction n generalizing x with
    | zero => rw [if_neg (by omega), if_neg (by omega)]; rfl
    | succ n ih =>
      simp only [List.range'_1_concat, List.foldl_append, List.foldl, hstep b hb _ (start + n) (by omega),
        ih (by omega)]
      split_ifs <;> first | omega | rfl | (subst x; simp only [Nat.add_sub_cancel])
  have blocks (b) (hb : b ≤ 128 / len) : ∃ g, (List.range' 0 b (2 * len)).foldl (fun s start =>
      ((List.range' start len).foldl (step (next s.2)) s.1, next s.2)) (f, i 0) = (g, i b) ∧
      ∀ x < 256, at' g x = if x < 2 * len * b then at' (pass len lo hi f) x else at' f x := by
    induction b with
    | zero => exact ⟨f, rfl, by simp⟩
    | succ b ih =>
      obtain ⟨g, e, hg⟩ := ih (by omega)
      have fits := Nat.mul_le_mul_left (2 * len) hb
      rw [Nat.mul_succ] at fits
      rw [List.range'_concat, List.foldl_append, e, List.foldl_cons, List.foldl_nil, ← hi', Nat.zero_add, Nat.mul_succ]
      refine ⟨_, rfl, fun x hx => ?_⟩
      rw [within b (by omega) _ _ _ ⟨le_rfl, by omega⟩]
      by_cases c : 2 * len * b ≤ x ∧ x < 2 * len * b + 2 * len
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.1
        have hr : r < 2 * len := by omega
        rw [at_eq (pass ..) _ hx, pass, Vector.getElem_ofFn]
        simp only [Nat.mul_add_div (show 0 < 2 * len by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hr,
          Nat.mod_eq_of_lt hr]
        grind
      · grind
  obtain ⟨g, e, hg⟩ := blocks _ le_rfl
  refine e.trans (Prod.ext (Vector.ext fun x hx => ?_) rfl)
  exact (at_eq _ _ hx).symm.trans ((hg x hx).trans ((if_pos (full.2 ▸ hx)).trans (at_eq _ _ hx)))

end Adapt
theorem ntt_form (w : Rq) : ntt w = (Id.run do
  let mut w := w
  let mut m := 0
  for len in [128, 64, 32, 16, 8, 4, 2, 1] do
    for start in List.range' 0 (128 / len) (2 * len) do
      m := m + 1
      let z := at' zetas m
      for j in List.range' start len do
        let t := z * at' w (j + len)
        w := w.setIfInBounds (j + len) (at' w j - t)
        w := w.setIfInBounds j (at' w j + t)
  return w : Rq) := by
  unfold ntt; refine (Seal.wrap_eq _).trans ?_; refine (NTT_eq w).trans (Eq.symm ?_)
  simp only [List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine (?_ : ∀ F : Rq × ℕ → ℕ → Rq × ℕ, (∀ len ∈ [1, 2, 4, 8, 16, 32, 64, 128], ∀ f m, m + 1 = 128 / len →
    F (f, m) len = (forward f len, m + 128 / len)) → (List.foldl F (w, 0) _).1 = _) _ fun len hl f m hm => ?_
  · intro F h
    simp only [List.foldl]
    erw [h 128 (by decide) _ 0 rfl, h 64 (by decide) _ 1 rfl, h 32 (by decide) _ 3 rfl, h 16 (by decide) _ 7 rfl,
      h 8 (by decide) _ 15 rfl, h 4 (by decide) _ 31 rfl, h 2 (by decide) _ 63 rfl, h 1 (by decide) _ 127 rfl]
  refine pass_eq hl (fun b x y => x + root (128 / len + b) * y) (fun b x y => x - root (128 / len + b) * y) (· + 1)
    (m + ·) (fun _ => rfl) (fun m g j =>
      let g' := g.setIfInBounds (j + len) (at' g j - at' zetas m * at' g (j + len))
      g'.setIfInBounds j (at' g' j + at' zetas m * at' g (j + len))) (fun b hb g j hj x => ?_) f
  have : 0 < len ∧ 128 / len ≤ 128 := ⟨by simp at hl; omega, Nat.div_le_self ..⟩
  rw [zetas_eq (by omega), show m + (b + 1) = 128 / len + b by omega]
  simp only [at_put _ hj, at_put _ (show j < 256 by omega), if_neg (show j ≠ j + len by omega)]
attribute [eqns ntt_form] ntt

theorem intt_form (w : Rq) : intt w = (Id.run do
  let mut w := w
  let mut m := 256
  for len in [1, 2, 4, 8, 16, 32, 64, 128] do
    for start in List.range' 0 (128 / len) (2 * len) do
      m := m - 1
      let z := -at' zetas m
      for j in List.range' start len do
        let t := at' w j
        w := w.setIfInBounds j (t + at' w (j + len))
        w := w.setIfInBounds (j + len) (t - at' w (j + len))
        w := w.setIfInBounds (j + len) (z * at' w (j + len))
  return w.map (8347681 * ·) : Rq) := by
  unfold intt; refine (Seal.wrap_eq _).trans ?_; refine (NTTinv_eq w).trans (Eq.symm ?_)
  simp only [List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine congrArg (Vector.map _) ((?_ : ∀ F : Rq × ℕ → ℕ → Rq × ℕ, (∀ len ∈ [1, 2, 4, 8, 16, 32, 64, 128], ∀ f m,
    m = 256 / len → F (f, m) len = (backward f len, m - 128 / len)) → (List.foldl F (w, 256) _).1 = _) _
      fun len hl f m hm => ?_)
  · intro F h
    simp only [List.foldl]
    erw [h 1 (by decide) _ 256 rfl, h 2 (by decide) _ 128 rfl, h 4 (by decide) _ 64 rfl, h 8 (by decide) _ 32 rfl,
      h 16 (by decide) _ 16 rfl, h 32 (by decide) _ 8 rfl, h 64 (by decide) _ 4 rfl, h 128 (by decide) _ 2 rfl]
  refine pass_eq hl (fun _ x y => x + y) (fun b x y => -root (256 / len - 1 - b) * (x - y)) (· - 1) (m - ·)
    (fun _ => rfl) (fun m g j =>
      let g' := g.setIfInBounds j (at' g j + at' g (j + len))
      let g'' := g'.setIfInBounds (j + len) (at' g j - at' g' (j + len))
      g''.setIfInBounds (j + len) (-at' zetas m * at' g'' (j + len))) (fun b hb g j hj x => ?_) f
  have : 0 < len ∧ 256 / len ≤ 256 := ⟨by simp at hl; omega, Nat.div_le_self ..⟩
  rw [zetas_eq (by omega), show m - (b + 1) = 256 / len - 1 - b by omega]
  simp only [at_put _ hj, at_put _ (show j < 256 by omega), if_neg (show j + len ≠ j by omega), if_true]
  split_ifs <;> first | omega | rfl
attribute [eqns intt_form] intt

theorem Adapt.zipWith_ofFn {α β γ n} (f : α → β → γ) (a : Vector α n) (b : Vector β n) :
    Vector.zipWith f a b = .ofFn fun i => f a[i] b[i] := by ext; simp
theorem Adapt.map_ofFn {α β n} (f : α → β) (a : Vector α n) : a.map f = .ofFn fun i => f a[i] := by ext; simp
theorem addNTT_form (a c : Rq) : addNTT a c = (Vector.zipWith (· + ·) a c : Rq) := by
  unfold addNTT; refine (Seal.wrap_eq _).trans ?_; exact (zipWith_ofFn ..).symm
attribute [eqns addNTT_form] addNTT

theorem multiplyNTT_form (a c : Rq) : multiplyNTT a c = (Vector.zipWith (· * ·) a c : Rq) := by
  unfold multiplyNTT; refine (Seal.wrap_eq _).trans ?_; exact (zipWith_ofFn ..).symm
attribute [eqns multiplyNTT_form] multiplyNTT

theorem addNTT_std : addNTT = fun a c => AddNTT a c := by funext; unfold addNTT; exact Seal.wrap_eq _
theorem multiplyNTT_std : multiplyNTT = fun a c => MultiplyNTT a c := by funext; unfold multiplyNTT; exact Seal.wrap_eq _
theorem addVectorNTT_form (v w : Vector Rq n) : addVectorNTT v w = (Vector.zipWith addNTT v w : Vector Rq n) := by
  unfold addVectorNTT; rw [addNTT_std]; refine (Seal.wrap_eq _).trans ?_; exact (zipWith_ofFn ..).symm
attribute [eqns addVectorNTT_form] addVectorNTT

theorem scalarVectorNTT_form (c : Rq) (v : Vector Rq n) : scalarVectorNTT c v = (v.map (multiplyNTT c) : Vector Rq n) := by
  unfold scalarVectorNTT; rw [multiplyNTT_std]; refine (Seal.wrap_eq _).trans ?_; exact (map_ofFn ..).symm
attribute [eqns scalarVectorNTT_form] scalarVectorNTT

theorem matrixVectorNTT_form {k l : ℕ} (M : Vector (Vector Rq l) k) (v : Vector Rq l) : matrixVectorNTT M v = (M.map fun row => (Vector.zipWith multiplyNTT row v).foldl addNTT (.replicate _ 0) : Vector Rq k) := by
  unfold matrixVectorNTT; rw [multiplyNTT_std, addNTT_std]; refine (Seal.wrap_eq _).trans ?_
  refine (MatrixVectorNTT_eq M v).trans (Eq.symm ((map_ofFn ..).trans (congrArg _ (funext fun i => ?_))))
  refine (Vector.foldl_toList _).symm.trans ((congrArg (List.foldl _ _) (show _ = (List.finRange l).map
    fun j => MultiplyNTT M[i][j] v[j] from List.ext_getElem (Vector.length_toList.trans (by simp)) fun j _ _ => ?_)).trans List.foldl_map)
  simp only [Vector.getElem_toList, List.getElem_map, List.getElem_finRange]
  exact Vector.getElem_zipWith _
attribute [eqns matrixVectorNTT_form] matrixVectorNTT

theorem integerToBits_fun : integerToBits = fun (x α : ℕ) => ((List.range α).map fun i => x / 2 ^ i % 2 = 1 : Bits) := by
  funext; exact integerToBits_form ..
theorem bitsToInteger_fun : bitsToInteger = fun (y : Bits) => (y.foldr (fun bit x => 2 * x + bit.toNat) 0 : ℕ) := by
  funext; exact bitsToInteger_form ..
theorem integerToBytes_fun : integerToBytes = fun (x α : ℕ) => ((List.range α).map fun i => .ofNat 256 (x / 256 ^ i) : Bytes) := by
  funext; exact integerToBytes_form ..
theorem bytesToBits_fun : bytesToBits = fun (z : Bytes) => (z.flatMap fun x : Fin 256 => integerToBits x 8 : Bits) := by
  funext; exact bytesToBits_form ..
theorem bitsToBytes_fun : bitsToBytes = fun (y : Bits) => ((List.range ((y.length + 7) / 8)).map fun j => .ofNat 256 (bitsToInteger (part y (8 * j) 8)) : Bytes) := by
  funext; exact bitsToBytes_form ..
theorem coeffFromThreeBytes_fun : coeffFromThreeBytes = fun (b0 b1 b2 : Fin 256) => (let b2' := if b2.val > 127 then b2.val - 128 else b2.val
  let z := 2 ^ 16 * b2' + 2 ^ 8 * b1.val + b0.val
  if z < q then some z else none : Option Fq) := by
  funext; exact coeffFromThreeBytes_form ..
theorem coeffFromHalfByte_fun : coeffFromHalfByte = fun (p : Params) (x : ℕ) => (if p.eta = 2 ∧ x < 15 then some (2 - (x % 5 : ℕ)) else if p.eta = 4 ∧ x < 9 then some (4 - x) else none : Option ℤ) := by
  funext; exact coeffFromHalfByte_form ..
theorem simpleBitPack_fun : simpleBitPack = fun (w : R) (y : ℕ) => (bitsToBytes (w.toList.flatMap fun x => integerToBits x.toNat (bitlen y)) : Bytes) := by
  funext; exact simpleBitPack_form ..
theorem bitPack_fun : bitPack = fun (w : R) (a y : ℕ) => (bitsToBytes (w.toList.flatMap fun x : ℤ => integerToBits (y - x).toNat (bitlen (a + y))) : Bytes) := by
  funext; exact bitPack_form ..
theorem simpleBitUnpack_fun : simpleBitUnpack = fun (v : Bytes) (y : ℕ) => (let c := bitlen y; let z := bytesToBits v
  Vector.ofFn fun i => bitsToInteger (part z (i * c) c) : R) := by
  funext; exact simpleBitUnpack_form ..
theorem bitUnpack_fun : bitUnpack = fun (v : Bytes) (a y : ℕ) => (let c := bitlen (a + y); let z := bytesToBits v
  Vector.ofFn fun i => y - bitsToInteger (part z (i * c) c) : R) := by
  funext; exact bitUnpack_form ..
theorem hintBitUnpack_fun : hintBitUnpack = fun (p : Params) (y : Bytes) => (do
  let mut h : Vector R2 p.k := .replicate _ (.replicate _ false)
  let mut index := 0
  for i in List.finRange p.k do
    let last := (y.getD (p.omega + i) 0).val
    if last < index ∨ last > p.omega then none
    let first := index
    for _ in List.range (last - first) do
      if index > first ∧ y.getD (index - 1) 0 ≥ y.getD index 0 then none
      h := h.set i (h[i].set (y.getD index 0) true)
      index := index + 1
  for i in List.range' index (p.omega - index) do
    if y.getD i 0 ≠ 0 then none
  return h : Option (Vector R2 p.k)) := by
  funext; exact hintBitUnpack_form ..
theorem pkEncode_fun : pkEncode = fun (p : Params) (rho : Bytes) (t1 : Vector R p.k) => (rho ++ t1.toList.flatMap fun w => simpleBitPack w (2 ^ (bitlen (q - 1) - d) - 1) : Bytes) := by
  funext; exact pkEncode_form ..
theorem skEncode_fun : skEncode = fun (p : Params) (s : Secret p) => (s.rho ++ s.K ++ s.tr ++ s.s1.toList.flatMap (bitPack · p.eta p.eta) ++ s.s2.toList.flatMap (bitPack · p.eta p.eta) ++
    s.t0.toList.flatMap (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1))) : Bytes) := by
  funext; exact skEncode_form ..
theorem sigEncode_fun : sigEncode = fun (p : Params) (ct : Bytes) (z : Vector R p.l) (h : Vector R2 p.k) => (ct ++ z.toList.flatMap (bitPack · (p.gamma1 - 1) p.gamma1) ++ hintBitPack p h : Bytes) := by
  funext; exact sigEncode_form ..
theorem w1Encode_fun : w1Encode = fun (p : Params) (w1 : Vector R p.k) => (w1.toList.flatMap (simpleBitPack · ((q - 1) / (2 * p.gamma2) - 1)) : Bytes) := by
  funext; exact w1Encode_form ..
theorem pkDecode_fun : pkDecode = fun (p : Params) (pk : Bytes) => (let m := 32 * (bitlen (q - 1) - d)
  (part pk 0 32, Vector.ofFn fun i => simpleBitUnpack (part pk (32 + m * i) m) (2 ^ (bitlen (q - 1) - d) - 1)) : Bytes × Vector R p.k) := by
  funext; exact pkDecode_form ..
theorem skDecode_fun : skDecode = fun (p : Params) (sk : Bytes) => (let m := 32 * bitlen (2 * p.eta)
  ⟨part sk 0 32, part sk 32 32, part sk 64 64, Vector.ofFn fun i => bitUnpack (part sk (128 + m * i) m) p.eta p.eta,
    Vector.ofFn fun i => bitUnpack (part sk (128 + m * (p.l + i)) m) p.eta p.eta,
    Vector.ofFn fun i => bitUnpack (part sk (128 + m * (p.l + p.k) + 32 * d * i) (32 * d)) (2 ^ (d - 1) - 1) (2 ^ (d - 1))⟩ : Secret p) := by
  funext; exact skDecode_form ..
theorem sigDecode_fun : sigDecode = fun (p : Params) (sig : Bytes) => (let m := 32 * (1 + bitlen (p.gamma1 - 1))
  (part sig 0 (p.lambda / 4), Vector.ofFn fun i => bitUnpack (part sig (p.lambda / 4 + m * i) m) (p.gamma1 - 1) p.gamma1,
    hintBitUnpack p (part sig (p.lambda / 4 + m * p.l) (p.omega + p.k))) : Bytes × Vector R p.l × Option (Vector R2 p.k)) := by
  funext; exact sigDecode_form ..
theorem power2Round_fun : power2Round = fun (r : Fq) => (let r0 := modpm r.val (2 ^ d)
  ((r.val - r0) / 2 ^ d, r0) : ℤ × ℤ) := by
  funext; exact power2Round_form ..
theorem decompose_fun : decompose = fun (p : Params) (r : Fq) => (let r0 := modpm r.val (2 * p.gamma2)
  if r.val - r0 = q - 1 then (0, r0 - 1) else ((r.val - r0) / (2 * p.gamma2), r0) : ℤ × ℤ) := by
  funext; exact decompose_form ..
theorem highBits_fun : highBits = fun (p : Params) (r : Fq) => ((decompose p r).1 : ℤ) := by
  funext; exact highBits_form ..
theorem lowBits_fun : lowBits = fun (p : Params) (r : Fq) => ((decompose p r).2 : ℤ) := by
  funext; exact lowBits_form ..
theorem makeHint_fun : makeHint = fun (p : Params) (z r : Fq) => (highBits p r ≠ highBits p (r + z) : Bool) := by
  funext; exact makeHint_form ..
theorem useHint_fun : useHint = fun (p : Params) (h : Bool) (r : Fq) => (let m : ℕ := (q - 1) / (2 * p.gamma2)
  let (r1, r0) := decompose p r
  if h ∧ r0 > 0 then (r1 + 1) % m else if h ∧ r0 ≤ 0 then (r1 - 1) % m else r1 : ℤ) := by
  funext; exact useHint_form ..
theorem bitRev8_fun : bitRev8 = fun (m : ℕ) => (bitsToInteger (integerToBits m 8).reverse : ℕ) := by
  funext; exact bitRev8_form ..
theorem ntt_fun : ntt = fun (w : Rq) => (Id.run do
  let mut w := w
  let mut m := 0
  for len in [128, 64, 32, 16, 8, 4, 2, 1] do
    for start in List.range' 0 (128 / len) (2 * len) do
      m := m + 1
      let z := at' zetas m
      for j in List.range' start len do
        let t := z * at' w (j + len)
        w := w.setIfInBounds (j + len) (at' w j - t)
        w := w.setIfInBounds j (at' w j + t)
  return w : Rq) := by
  funext; exact ntt_form ..
theorem intt_fun : intt = fun (w : Rq) => (Id.run do
  let mut w := w
  let mut m := 256
  for len in [1, 2, 4, 8, 16, 32, 64, 128] do
    for start in List.range' 0 (128 / len) (2 * len) do
      m := m - 1
      let z := -at' zetas m
      for j in List.range' start len do
        let t := at' w j
        w := w.setIfInBounds j (t + at' w (j + len))
        w := w.setIfInBounds (j + len) (t - at' w (j + len))
        w := w.setIfInBounds (j + len) (z * at' w (j + len))
  return w.map (8347681 * ·) : Rq) := by
  funext; exact intt_form ..
theorem addNTT_fun : addNTT = fun (a c : Rq) => (Vector.zipWith (· + ·) a c : Rq) := by
  funext; exact addNTT_form ..
theorem multiplyNTT_fun : multiplyNTT = fun (a c : Rq) => (Vector.zipWith (· * ·) a c : Rq) := by
  funext; exact multiplyNTT_form ..
theorem addVectorNTT_fun : addVectorNTT = fun (v w : Vector Rq n) => (Vector.zipWith addNTT v w : Vector Rq n) := by
  funext; exact addVectorNTT_form ..
theorem scalarVectorNTT_fun : scalarVectorNTT = fun (c : Rq) (v : Vector Rq n) => (v.map (multiplyNTT c) : Vector Rq n) := by
  funext; exact scalarVectorNTT_form ..
theorem matrixVectorNTT_fun {k l : ℕ} : matrixVectorNTT = fun (M : Vector (Vector Rq l) k) (v : Vector Rq l) => (M.map fun row => (Vector.zipWith multiplyNTT row v).foldl addNTT (.replicate _ 0) : Vector Rq k) := by
  funext; exact matrixVectorNTT_form ..

end Fips204
