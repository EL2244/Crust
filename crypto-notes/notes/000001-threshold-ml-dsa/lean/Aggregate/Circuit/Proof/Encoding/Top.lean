import Aggregate.Circuit.Proof.Encoding.Agree

namespace Aggregate.Circuit

abbrev Tuple := List Octet × (Fin 5 → Poly) × Hint

def ValidTuple (t : Tuple) : Prop :=
  t.1.length = 48 ∧ (∀ i j, -γ1 + 1 ≤ t.2.1 i j ∧ t.2.1 i j ≤ γ1) ∧ weight t.2.2 ≤ 55

theorem zPack_length (z : Fin 5 → Poly) :
    ((List.finRange 5).flatMap (fun i => bitPack (z i) (2 ^ 19 - 1) (2 ^ 19))).length = 3200 := by
  rw [flatMap_length_const _ _ 640 (fun _ _ => bitPack_z_length _)]
  simp

theorem sigEncode_length (ct : List Octet) (z : Fin 5 → Poly) (h : Hint) (_hct : ct.length = 48) :
    (sigEncode ct z h).length = 3309 := by
  exact sigEncode_lib_length ..

theorem slice_append_left {α : Type} (a b : List α) (i n : ℕ) (h : i + n ≤ a.length) :
    slice (a ++ b) i n = slice a i n := by
  simp only [slice]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem slice_append_right {α : Type} (a b : List α) (i n : ℕ) :
    slice (a ++ b) (a.length + i) n = slice b i n := by
  simp only [slice]
  rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _)]
  simp

theorem slice_full {α : Type} (a : List α) (n : ℕ) (h : a.length = n) : slice a 0 n = a := by
  simp [slice, ← h]

theorem slice_slice {α : Type} (s : List α) (a m i n : ℕ) (h : i + n ≤ m) :
    slice (slice s a m) i n = slice s (a + i) n := by
  simp only [slice, List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

theorem split_sig (σ : List Octet) (hσ : σ.length = 3309) :
    σ = slice σ 0 48 ++ slice σ 48 3200 ++ slice σ (48 + 640 * 5) 61 := by
  simp only [slice, List.drop_zero]
  rw [← List.take_add, List.take_of_length_le (l := List.drop (48 + 640 * 5) σ) (by simp; omega)]
  exact (List.take_append_drop _ _).symm

theorem sigDecode_sigEncode (ct : List Octet) (z : Fin 5 → Poly) (h : Hint)
    (hv : ValidTuple (ct, z, h)) : sigDecode (sigEncode ct z h) = (ct, z, some h) := by
  obtain ⟨hct, hz, hw⟩ := hv
  simp only at hct hz hw
  have hZ := zPack_length z
  rw [sigEncode_form hct hz hw]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [sigDecode]
    rw [List.append_assoc, slice_append_left _ _ _ _ (by omega), slice_full _ _ hct]
  · funext i
    have hi := i.isLt
    simp only [sigDecode]
    rw [slice_append_left _ _ _ _ (by rw [List.length_append, hZ, hct]; omega), ← hct,
      slice_append_right, Nat.mul_comm,
      slice_flatMap _ _ 640 (fun _ _ => bitPack_z_length _) i.val (by simp)]
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
    exact bitUnpack_bitPack_z _ (hz i)
  · simp only [sigDecode]
    rw [show 48 + 640 * 5 = (ct ++ (List.finRange 5).flatMap
        (fun i => bitPack (z i) (2 ^ 19 - 1) (2 ^ 19))).length + 0 by
        rw [List.length_append, hZ, hct],
      slice_append_right, slice_full _ _ (hintBitPack_length h)]
    exact (hintBitUnpack_iff _ (hintBitPack_length h) h).mpr ⟨hw, rfl⟩

theorem sigDecode_eq_iff (σ : List Octet) (hσ : σ.length = 3309) (ct : List Octet)
    (z : Fin 5 → Poly) (h : Hint) :
    sigDecode σ = (ct, z, some h) ↔ ValidTuple (ct, z, h) ∧ σ = sigEncode ct z h := by
  constructor
  · intro hd
    simp only [sigDecode, Prod.mk.injEq] at hd
    obtain ⟨h1, h2, h3⟩ := hd
    obtain ⟨hw, hy⟩ := (hintBitUnpack_iff _ (slice_length _ _ _ (by omega)) h).mp h3
    refine ⟨⟨?_, ?_, hw⟩, ?_⟩
    · rw [← h1]
      exact slice_length _ _ _ (by omega)
    · intro i
      rw [← h2]
      exact bitUnpack_z_range _
    · have hmid : (List.finRange 5).flatMap (fun i => bitPack (z i) (2 ^ 19 - 1) (2 ^ 19)) =
          slice σ 48 3200 := by
        rw [← flatMap_slice_finRange (slice σ 48 3200) 640 5 (slice_length _ _ _ (by omega))]
        refine List.flatMap_congr (fun i _ => ?_)
        have hi := i.isLt
        rw [← h2, bitPack_bitUnpack_z _ (slice_length _ _ _ (by omega)),
          slice_slice _ _ _ _ _ (by omega), Nat.mul_comm]
      rw [sigEncode_form (by rw [← h1]; exact slice_length _ _ _ (by omega))
        (fun i => by rw [← h2]; exact bitUnpack_z_range _) hw, hmid, ← h1, ← hy]
      exact split_sig σ hσ
  · rintro ⟨hv, rfl⟩
    exact sigDecode_sigEncode ct z h hv

structure Rel (P : Prims) (pk : List Octet) (M' : List Bool) (ct : List Octet) (z : Fin 5 → Poly)
    (h : Hint) : Prop where
  len : ct.length = 48
  Z : ∀ i j, |z i j| ≤ 524091
  H : weight h ≤ 55
  MCWT : ∃ (μ : List Octet) (c : Poly) (w1 : Fin 6 → Poly),
    μ = P.H (bytesToBits (P.H (bytesToBits pk) 64) ++ M') 64 ∧
    c = P.sampleInBall ct ∧
    (∀ i j, w1 i j =
      useHint (h i j) (P.wApprox (P.expandA (pkDecode pk).1) z c (pkDecode pk).2 i j)) ∧
    ct = P.H (bytesToBits (μ ++ w1Encode w1)) 48

theorem Rel.valid {P : Prims} {pk : List Octet} {M' : List Bool} {ct : List Octet}
    {z : Fin 5 → Poly} {h : Hint} (r : Rel P pk M' ct z h) : ValidTuple (ct, z, h) := by
  refine ⟨r.len, fun i j => ?_, r.H⟩
  have := abs_le.mp (r.Z i j)
  simp only [γ1]
  omega

theorem verifyInternal_form (P : Prims) (pk : List Octet) (M' : List Bool) (σ : List Octet) :
    verifyInternal P pk M' σ = (sigDecode σ).2.2.elim false fun h =>
      decide (∀ i j, |(sigDecode σ).2.1 i j| < γ1 - β) && decide ((sigDecode σ).1 =
        P.H (bytesToBits (P.H (bytesToBits (P.H (bytesToBits pk) 64) ++ M') 64 ++ w1Encode fun i j => useHint (h i j)
          (P.wApprox (P.expandA (pkDecode pk).1) (sigDecode σ).2.1 (P.sampleInBall (sigDecode σ).1) (pkDecode pk).2 i j))) 48) := by
  unfold verifyInternal
  generalize pkDecode pk = k
  generalize sigDecode σ = s
  obtain ⟨_, _⟩ := k
  obtain ⟨_, _, _ | _⟩ := s <;> simp only [verifyDecoded, Option.elim_some, Option.elim_none]

theorem verifyInternal_iff (P : Prims) (pk : List Octet) (M' : List Bool) (σ : List Octet)
    (hσ : σ.length = 3309) :
    verifyInternal P pk M' σ = true ↔
      ∃ ct z h, Rel P pk M' ct z h ∧ σ = sigEncode ct z h := by
  have key : ∀ ct z h, sigDecode σ = (ct, z, some h) → ValidTuple (ct, z, h) →
      (verifyInternal P pk M' σ = true ↔ Rel P pk M' ct z h) := by
    intro ct z h hd hv
    have hb : γ1 - β = 524092 := by decide
    simp only [verifyInternal_form, hd, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq, hb]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hv.1, fun i j => by have := h1 i j; omega, hv.2.2, _, _, _, rfl, rfl,
        fun _ _ => rfl, h2⟩
    · rintro ⟨-, hZ, -, μ, c, w1, rfl, rfl, hw, hT⟩
      obtain rfl : w1 = fun i j => useHint (h i j) (P.wApprox (P.expandA (pkDecode pk).1) z
        (P.sampleInBall ct) (pkDecode pk).2 i j) := funext fun i => funext fun j => hw i j
      exact ⟨fun i j => by have := hZ i j; omega, hT⟩
  constructor
  · intro hv
    rcases hd : sigDecode σ with ⟨ct, z, _ | h⟩
    · rw [verifyInternal_form, hd] at hv; cases hv
    · obtain ⟨hval, he⟩ := (sigDecode_eq_iff σ hσ ct z h).mp hd
      exact ⟨ct, z, h, (key ct z h hd hval).mp hv, he⟩
  · rintro ⟨ct, z, h, r, he⟩
    exact (key ct z h ((sigDecode_eq_iff σ hσ ct z h).mpr ⟨r.valid, he⟩) r.valid).mpr r

theorem extractor_output (P : Prims) (pk : List Octet) (M' : List Bool) (ct : List Octet)
    (z : Fin 5 → Poly) (h : Hint) (r : Rel P pk M' ct z h) :
    (sigEncode ct z h).length = 3309 ∧ verifyInternal P pk M' (sigEncode ct z h) = true ∧
      ∀ σ : List Octet, σ.length = 3309 → (sigDecode σ = (ct, z, some h) ↔ σ = sigEncode ct z h) := by
  have hl := sigEncode_length ct z h r.len
  refine ⟨hl, (verifyInternal_iff P pk M' _ hl).mpr ⟨ct, z, h, r, rfl⟩, fun σ hσ => ?_⟩
  rw [sigDecode_eq_iff σ hσ]
  exact ⟨fun H => H.2, fun H => ⟨r.valid, H⟩⟩

theorem w1Encode_length (w1 : Fin 6 → Poly) : (w1Encode w1).length = 768 := by
  rw [w1Encode, flatMap_length_const _ _ 128 (fun _ _ => simpleBitPack_15_length _)]
  simp

theorem getD_slice {α : Type} (s : List α) (a n j : ℕ) (hj : j < n) (x : α) :
    (slice s a n).getD j x = s.getD (a + j) x := by
  simp [slice, List.getD_eq_getElem?_getD, hj]

theorem slice_add {α : Type} (s : List α) (a m n : ℕ) :
    slice s a (m + n) = slice s a m ++ slice s (a + m) n := by
  simp only [slice, List.take_add, List.drop_drop]

theorem bitsToInteger_append (x y : List Bool) :
    bitsToInteger (x ++ y) = bitsToInteger x + 2 ^ x.length * bitsToInteger y := by
  induction x with
  | nil => simp
  | cons a x ih => simp only [List.cons_append, bitsToInteger_cons, ih, List.length_cons, pow_succ]; ring

theorem w1Encode_byte (w1 : Fin 6 → Poly) (hw : ∀ i j, 0 ≤ w1 i j ∧ w1 i j < 16) (i : Fin 6)
    (j : Fin 128) :
    (((w1Encode w1).getD (128 * i.val + j.val) 0).val : ℤ) =
      w1 i ⟨2 * j.val, by omega⟩ + 16 * w1 i ⟨2 * j.val + 1, by omega⟩ := by
  have hj := j.isLt
  have a := slice_flatMap (List.finRange 6) (fun i => simpleBitPack (w1 i) 15) 128
    (fun _ _ => simpleBitPack_15_length _) i.val (by simp)
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at a
  rw [Nat.mul_comm 128, ← getD_slice _ _ 128 _ hj, w1Encode, a, simpleBitPack_15_eq, packNat,
    bitsToBytes_eq _ 128 (packBits_length _ 4),
    List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range]
  have lo := slice_flatMap (List.finRange 256) (fun t => integerToBits (w1 i t).toNat 4) 4
    (fun _ _ => integerToBits_length _ _) (2 * j.val) (by simp; omega)
  have hi := slice_flatMap (List.finRange 256) (fun t => integerToBits (w1 i t).toNat 4) 4
    (fun _ _ => integerToBits_length _ _) (2 * j.val + 1) (by simp; omega)
  simp only [List.getElem_finRange, Fin.cast_mk] at lo hi
  have h1 := hw i ⟨2 * j.val, by omega⟩
  have h2 := hw i ⟨2 * j.val + 1, by omega⟩
  rw [show (8 : ℕ) = 4 + 4 from rfl, slice_add, show j.val * (4 + 4) = 2 * j.val * 4 by ring,
    show 2 * j.val * 4 + 4 = (2 * j.val + 1) * 4 by ring, lo, hi, bitsToInteger_append,
    bitsToInteger_integerToBits _ _ (by omega), bitsToInteger_integerToBits _ _ (by omega),
    integerToBits_length]
  simp only [Fin.ofNat]
  omega

theorem useHint_range (h : Bool) (r : ℤ) : 0 ≤ useHint h r ∧ useHint h r < 16 := by
  have h0 := Int.emod_nonneg r (show (8380417 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos r (show (0 : ℤ) < 8380417 by norm_num)
  have hd : 0 ≤ (decompose r).1 ∧ (decompose r).1 < 16 := by
    obtain ⟨a, b, c⟩ := modpm_spec (r % 8380417) 523776 (by norm_num)
    simp only [decompose, show q = 8380417 from rfl, show 2 * γ2 = 523776 from rfl]
    split_ifs with hc
    · simp
    · dsimp only
      omega
  simp only [useHint, m_eq]
  split_ifs <;> omega

end Aggregate.Circuit
