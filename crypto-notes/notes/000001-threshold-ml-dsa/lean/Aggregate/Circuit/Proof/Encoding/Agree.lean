import Aggregate.Circuit.Proof.Encoding.Bits
import Aggregate.Circuit.Proof.Encoding.Hint
import Forms.Keccak
import Standards.Fips204.Lemmas.Hints
/-! The encodings of note 000014 at ML-DSA-65 in the form of Twin.lean. -/

namespace Aggregate.Circuit
open Lib Standards Agree.MlDsa

theorem bitsToInteger_form (y : List Bool) : bitsToInteger y = natOfBitsLsb y := by
  induction y with
  | nil => rfl
  | cons b y ih => rw [bitsToInteger_cons, ih, Nat.add_comm]; rfl

theorem bytesToBits_lib (s : List Octet) : bytesToBits s = bitsOfBytesLsb (s.map .ofFin) := by
  delta bytesToBits; rewrite [Seal.wrap_eq]; exact toList_BytesToBits _

theorem eq_bitsToBytes {B : Bytes} {y : List Bool} (h : bitsOfBytesLsb B = y) : B.map BitVec.toFin = bitsToBytes y := by
  rw [← bitsToBytes_bytesToBits (B.map _), bytesToBits_lib, List.map_map, ← h]
  exact congrArg (fun X => bitsToBytes (bitsOfBytesLsb X)) (List.map_id _)

@[simp] theorem octets_length {n} (B : Fips204.𝔹 n) : (octets B).length = n := by simp [octets]

theorem octets_fit {n} {s : List Octet} (h : s.length = n) : octets (fit n s) = s :=
  List.ext_getElem (by simp [h]) fun i _ hi => by simp [octets, fit, hi]

theorem take_fit {n m} (s : List Octet) (h : m ≤ n) :
    (((fit n s).toList.take m).map BitVec.toFin).take s.length = slice s 0 m :=
  List.ext_getElem (by simp [slice]; omega) fun i _ hi => by
    simp [slice] at hi; simp [fit, slice, hi.2]

theorem getD_fit {n a m} (s : List Octet) (h : a + m ≤ n) (u : ℕ) :
    (part (fit n s).toList a m).getD u 0 = ((slice s a m).map BitVec.ofFin).getD u 0 := by
  by_cases c : u < m
  · simp only [part, slice, List.getD_eq_getElem?_getD, List.getElem?_take, c, if_true, List.getElem?_drop, List.getElem?_map,
      Vector.getElem?_toList, fit, Vector.getElem?_ofFn, show a + u < n by omega, dif_pos]
    cases s[a + u]? <;> rfl
  · simp [part, slice, c]

theorem field_fit {n a m} (s : List Octet) (h : a + m ≤ n) (c j : ℕ) :
    field c (part (fit n s).toList a m) j = bitsToInteger (slice (bytesToBits (slice s a m)) (j * c) c) := by
  rw [bitsToInteger_form, bytesToBits_lib, field]
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [testBit_natOfBitsLsb, slice, List.getElem?_take, List.getElem?_drop]
  split
  · simp only [← List.getD_eq_getElem?_getD, Agree.Keccak.getD_bits, getD_fit s h, slice]
  · rfl

theorem pkDecode_form (pk : List Octet) : pkDecode pk =
    (slice pk 0 32, fun i => simpleBitUnpack (slice pk (32 + 320 * i.val) 320) (2 ^ 10 - 1)) := by
  obtain ⟨h1, h2⟩ := Agree.MlDsa.pkDecode_eq (P := Fips204.ML_DSA_65) (fit _ pk)
  delta pkDecode; rewrite [Seal.wrap_eq]
  refine Prod.ext ((congrArg (fun X => (X.map BitVec.toFin).take pk.length) h1).trans (take_fit pk (by decide))) ?_
  funext i j
  simp only [rows, h2, Fin.getElem_fin, Vector.getElem_ofFn, simpleBitUnpack, show bitlen (2 ^ 10 - 1) = 10 by decide +kernel]
  exact congrArg _ (field_fit pk (by show _ ≤ 1952; omega) ..)

theorem rows_table {α m} (f : Fin m → Fin 256 → α) : rows (table f) = f := by funext i j; simp [rows, table]
theorem table_rows {α m} (v : Vector (Vector α 256) m) : table (rows v) = v := by ext i hi j hj; simp [rows, table]

theorem ones_table (h : Hint) : Fips204.ones (table h) = weight h := by
  have e (f : Fin 256 → Bool) : (Vector.ofFn f).count true = (List.filter f (List.finRange 256)).length := by
    rw [← Vector.count_toList, Vector.toList_ofFn, List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map]
    simp [Function.comp_def]
  rw [weight_eq_pre, Fips204.ones, ← Vector.sum_toList, Vector.toList_map, table, Vector.toList_ofFn]
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bit_one, e]
  simp [pre, ones, Nat.add_assoc]

theorem hintBitPack_lib (h : Hint) (w) :
    octets (Fips204.HintBitPack (P := Fips204.ML_DSA_65) (table h) w) = hintBitPack h := by
  have u (y : ℕ → Octet) (n v) : (List.range 61).map (fun t => BitVec.ofFin (w := 8) (Function.update y n v t)) =
      ((List.range 61).map fun t => BitVec.ofFin (w := 8) (y t)).set n (.ofFin v) :=
    List.ext_getElem (by simp) fun i _ _ => by
      simp only [List.getElem_map, List.getElem_range, List.getElem_set, Function.update_apply, eq_comm (a := n)]
      split <;> rfl
  let f (s : (ℕ → Octet) × ℕ) : Bytes × ℕ := ((List.range 61).map fun t => BitVec.ofFin (w := 8) (s.1 t), s.2)
  rw [octets, toList_HintBitPack (P := Fips204.ML_DSA_65)]
  refine (congrArg (fun s => s.1.map BitVec.toFin) ((congrArg (List.foldl _ · _) (show _ = f (fun _ => 0, 0) from rfl)).trans
    (List.foldl_hom f (g₁ := packStep h) (l := List.finRange 6) fun s i => ?_))).trans
      (List.map_map.trans (List.map_congr_left fun _ _ => rfl))
  rw [List.foldl_hom f (g₁ := fun st j => if h i j then (Function.update st.1 st.2 j, st.2 + 1) else st) fun s j => by
    have : BitVec.ofNat 8 j = .ofFin j := BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt j.isLt)
    simp only [table, Fin.getElem_fin, Vector.getElem_ofFn]
    cases h i j <;> simp [f, u, this]]
  simp only [f, packStep, packRow, u]; rfl

theorem hintBitUnpack_lib (y : Fips204.𝔹 61) :
    (Fips204.HintBitUnpack (P := Fips204.ML_DSA_65) y).map rows = hintBitUnpack (octets y) := by
  refine Option.ext fun h => ?_
  rw [hintBitUnpack_iff _ (octets_length _), Option.map_eq_some_iff]
  constructor
  · rintro ⟨H, e, rfl⟩
    obtain ⟨w, rfl⟩ := Fips204.HintBitPack_HintBitUnpack (P := Fips204.ML_DSA_65) e
    refine ⟨by rw [← ones_table, table_rows]; exact w, ?_⟩
    rw [← hintBitPack_lib _ (by rw [table_rows]; exact w)]; simp only [table_rows]
  · rintro ⟨w, e⟩
    rw [← hintBitPack_lib h (by rw [ones_table]; exact w)] at e
    obtain rfl := Vector.toList_inj.1 (List.map_injective_iff.2 (fun _ _ => congrArg BitVec.ofFin) e)
    exact ⟨_, Fips204.HintBitUnpack_HintBitPack (P := Fips204.ML_DSA_65) .., rows_table h⟩

theorem sigDecode_form (σ : List Octet) : sigDecode σ =
    (slice σ 0 48,
     fun i => bitUnpack (slice σ (48 + 640 * i.val) 640) (2 ^ 19 - 1) (2 ^ 19),
     hintBitUnpack (slice σ (48 + 640 * 5) 61)) := by
  obtain ⟨h1, h2, y, h3, h4⟩ := Agree.MlDsa.sigDecode_eq (P := Fips204.ML_DSA_65) (fit _ σ)
  delta sigDecode; rewrite [Seal.wrap_eq]
  refine Prod.ext ((congrArg (fun X => (X.map BitVec.toFin).take σ.length) h1).trans (take_fit σ (by decide)))
    (Prod.ext ?_ ?_)
  · funext i j
    simp only [rows, h2, Fin.getElem_fin, Vector.getElem_ofFn, bitUnpack, bitlen_z]
    exact congrArg (fun x : ℕ => (524288 : ℤ) - x) (field_fit (a := 48 + 640 * i) (m := 640) σ (by show _ ≤ 3309; omega) 20 j)
  · simp only [h4]
    refine (hintBitUnpack_lib y).trans ?_
    have e (t) : (octets y).getD t 0 = (slice σ (48 + 640 * 5) 61).getD t 0 := by
      have := congrArg BitVec.toFin (getD_fit (n := 3309) (a := 3248) (m := 61) σ le_rfl t)
      rw [part, List.take_of_length_le (by simp)] at this
      replace h3 : y.toList = (fit 3309 σ).toList.drop 3248 := h3
      simp only [octets, h3, List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
      revert this
      cases (List.drop 3248 _)[t]? <;> cases (slice σ _ 61)[t]? <;> exact id
    simp only [hintBitUnpack, e]

theorem pack_lib {B : Bytes} {f : Fin 256 → ℕ} {g : ℤ → ℕ} {w : Poly} {c}
    (h : bitsOfBytesLsb B = (Vector.ofFn w).toList.flatMap fun x => (List.range c).map (g x).testBit)
    (e : ∀ i, ∀ t < c, (g (w i)).testBit t = (f i).testBit t) : B.map BitVec.toFin = packNat f c := by
  refine eq_bitsToBytes (h.trans ?_)
  rw [Vector.toList_ofFn, List.ofFn_eq_map, List.flatMap_map]
  exact List.flatMap_congr fun i _ => by
    rw [integerToBits_form]; exact List.map_congr_left fun t ht => e i t (List.mem_range.1 ht)

theorem w1Encode_form (w1 : Fin 6 → Poly) :
    w1Encode w1 = (List.finRange 6).flatMap (fun i => simpleBitPack (w1 i) 15) := by
  delta w1Encode; rewrite [Seal.wrap_eq]
  simp only [octets, Fips204.w1Encode, Vector.toList_cast]
  erw [toList_flatten, List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [simpleBitPack_15_eq]
  refine pack_lib (g := Int.toNat) (w := fun j => ((w1 i j).toNat % 16 : ℕ)) ((bits_SimpleBitPack ..).trans ?_) fun j t ht => ?_
  · simp only [table, Fin.getElem_fin, Vector.getElem_ofFn]; rfl
  · rw [Int.toNat_natCast]; exact (Nat.testBit_mod_two_pow _ 4 t).trans (by simp [ht])

theorem octets_sigEncode [P : Fips204.ParameterSet] (c z h ok) : octets (Fips204.sigEncode c z h ok) = octets c ++
    ((List.finRange _).flatMap (fun i => octets (Fips204.BitPack z[i] (Fips204.γ₁ - 1) Fips204.γ₁ (ok.1 i))) ++
      octets (Fips204.HintBitPack h ok.2)) := by
  simp only [octets, Fips204.sigEncode, Vector.toList_cast, Vector.toList_append, toList_flatten, List.append_assoc,
    List.map_append, List.map_flatMap]

theorem sigEncode_form {ct : List Octet} {z : Fin 5 → Poly} {h : Hint} (hct : ct.length = 48) (hz : ∀ i, ZRange (z i))
    (hw : weight h ≤ 55) : sigEncode ct z h =
      ct ++ (List.finRange 5).flatMap (fun i => bitPack (z i) (2 ^ 19 - 1) (2 ^ 19)) ++ hintBitPack h := by
  have ok : Admits (table z) (table h) := ⟨fun i j => by
    have := hz i j; simp only [table, Fin.getElem_fin, Vector.getElem_ofFn, γ1, Fin.eta] at *; omega,
    by rw [ones_table]; exact hw⟩
  delta sigEncode; rewrite [Seal.wrap_eq]
  refine (dif_pos ok).trans ((octets_sigEncode (P := Fips204.ML_DSA_65) _ _ _ ok).trans ?_)
  rw [List.append_assoc]
  refine congrArg₂ _ (octets_fit hct) (congrArg₂ _ (List.flatMap_congr fun (i : Fin 5) _ => ?_) (hintBitPack_lib h ok.2))
  rw [bitPack_z_eq]
  refine pack_lib (g := fun x => (524288 - x).toNat) (w := z i) ((bits_BitPack _ _ _ (ok.1 i)).trans ?_) fun _ _ _ => rfl
  rw [show (table z)[i] = .ofFn (z i) from Vector.getElem_ofFn .., show Fips204.bitlen _ = 20 by decide +kernel]; rfl

theorem sigEncode_parts (ct : List Octet) (z : Fin 5 → Poly) (h : Hint) : ∃ z' h' ok,
    sigEncode ct z h = octets (Fips204.sigEncode (P := Fips204.ML_DSA_65) (fit 48 ct) z' h' ok) := by
  delta sigEncode; rewrite [Seal.wrap_eq]
  by_cases ok : Admits (table z) (table h)
  · exact ⟨_, _, ok, dif_pos ok⟩
  · exact ⟨_, _, admits_zero, dif_neg ok⟩

theorem take_sigEncode {ct : List Octet} (z : Fin 5 → Poly) (h : Hint) (hct : ct.length = 48) :
    (sigEncode ct z h).take 48 = ct := by
  obtain ⟨z', h', ok, e⟩ := sigEncode_parts ct z h
  rw [e.trans (octets_sigEncode (P := Fips204.ML_DSA_65) _ _ _ ok)]
  exact (List.take_left' (octets_length (n := 48) _)).trans (octets_fit hct)

theorem sigEncode_lib_length (ct z h) : (sigEncode ct z h).length = 3309 := by
  obtain ⟨z', h', ok, e⟩ := sigEncode_parts ct z h
  exact (congrArg List.length e).trans ((octets_length _).trans (by decide +kernel))

attribute [eqns pkDecode_form] pkDecode
attribute [eqns sigDecode_form] sigDecode
attribute [eqns w1Encode_form] w1Encode

end Aggregate.Circuit
