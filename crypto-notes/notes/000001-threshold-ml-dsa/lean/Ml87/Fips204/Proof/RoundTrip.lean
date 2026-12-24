import Ml87.Fips204.Proof.Pack
-- A copy of `Fips204.Proof.RoundTrip` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Each decoder undoes its encoder on values in range -/
namespace Fips204
variable {p : Params}

/-- The count of ones in the rows below i. -/
def upto (h : Vector R2 p.k) (i : ℕ) : ℕ := ((h.toList.take i).flatMap places).length
theorem upto_succ (h : Vector R2 p.k) (i : ℕ) (hi : i < p.k) : upto h (i + 1) = upto h i + (places h[i]).length := by
  rw [upto, List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, List.length_append, upto]; simp
theorem split_rows (h : Vector R2 p.k) (i : ℕ) (hi : i < p.k) : h.toList.flatMap places =
    (h.toList.take i).flatMap places ++ (places h[i] ++ (h.toList.drop (i + 1)).flatMap places) := by
  conv_lhs => rw [← List.take_append_drop i h.toList, List.drop_eq_getElem_cons (by simpa using hi)]
  simp
theorem upto_le (h : Vector R2 p.k) (i : ℕ) : upto h i ≤ (h.toList.flatMap places).length := by
  conv_rhs => rw [← List.take_append_drop i h.toList, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _
theorem unpack_pack_hint (ho : p.omega < 256) (h : Vector R2 p.k) (hw : (h.toList.map (·.count true)).sum ≤ p.omega) :
    hintBitUnpack p (hintBitPack p h) = some h := by
  have hs := places_sum h.toList
  generalize hy : hintBitPack p h = y
  rw [hintBitPack_eq h hw, ← hs] at hy
  rw [← hs] at hw
  have last : ∀ i < p.k, lastOf p y i = upto h (i + 1) := fun i hi => by
    have := upto_le h (i + 1)
    rw [lastOf, ← hy, List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_replicate]; omega)]
    have e : p.omega + i - (h.toList.flatMap places ++ List.replicate (p.omega - (h.toList.flatMap places).length) 0).length = i := by
      simp only [List.length_append, List.length_replicate]; omega
    rw [e, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range, ← places_sum]
    exact Nat.mod_eq_of_lt (by unfold upto at this; omega)
  have first : ∀ i ≤ p.k, firstOf p y i = upto h i := fun i hi => by
    cases i with
    | zero => simp [firstOf, upto]
    | succ i => simpa [firstOf] using last i hi
  have row : ∀ i (hi : i < p.k) t (ht : t < (places h[i]).length), y.getD (upto h i + t) 0 = (places h[i])[t] := fun i hi t ht => by
    rw [← hy, split_rows h i hi, List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by unfold upto; omega),
      show upto h i + t - ((h.toList.take i).flatMap places).length = t by unfold upto; omega, List.append_assoc,
      List.getD_append _ _ _ _ ht, List.getD_eq_getElem _ _ ht]
  refine (hintBitUnpack_eq_some y h).2 ⟨⟨fun i hi => ?_, fun i hi j h1 h2 => ?_, fun j h1 h2 => ?_⟩, fun i c => ?_⟩
  · have := upto_le h (i + 1)
    rw [first i hi.le, last i hi]
    exact ⟨by rw [upto_succ h i hi]; omega, by omega⟩
  · rw [first i hi.le] at h1
    rw [last i hi, upto_succ h i hi] at h2
    obtain ⟨t, rfl⟩ : ∃ t, j = upto h i + t + 1 := ⟨j - 1 - upto h i, by omega⟩
    rw [Nat.add_sub_cancel, row i hi t (by omega), add_assoc, row i hi (t + 1) (by omega)]
    have s : (places h[i]).Pairwise (· < ·) := (List.pairwise_lt_finRange 256).filter _
    exact List.pairwise_iff_getElem.1 s t (t + 1) _ _ (Nat.lt_succ_self t)
  · rw [first _ le_rfl, upto, List.take_of_length_le (by simp)] at h1
    rw [← hy, List.getD_append _ _ _ _ (by simp only [List.length_append, List.length_replicate]; omega), List.getD_append_right _ _ _ _ h1,
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
    rfl
  · have hi := i.isLt
    rw [first i hi.le, last i hi, upto_succ h i hi]
    have m : h[i][c] = true ↔ c ∈ places h[i.val] := by simp [places]
    rw [m, List.mem_iff_getElem]
    constructor
    · rintro ⟨t, ht, e⟩
      exact ⟨upto h i + t, by omega, by omega, (row i hi t ht).trans e⟩
    · rintro ⟨j, h1, h2, e⟩
      obtain ⟨t, rfl⟩ : ∃ t, j = upto h i + t := ⟨j - upto h i, by omega⟩
      exact ⟨t, by omega, (row i hi t (by omega)).symm.trans e⟩
theorem pk_trip (rho : Bytes) (t : Vector R p.k) (hl : rho.length = 32) (h : ∀ (i : Fin p.k) (j : Fin 256), 0 ≤ t[i][j] ∧ t[i][j] < 1024) :
    (pkEncode p rho t).length = p.pkLen ∧ pkDecode p (pkEncode p rho t) = (rho, t) := by
  have b2 := bitlens.2.1
  have hd : bitlen (q - 1) - d = 10 := by rw [bitlens.1]; rfl
  have len (w : R) : (simpleBitPack w (2 ^ (bitlen (q - 1) - d) - 1)).length = 32 * (bitlen (q - 1) - d) := by rw [simpleBitPack_length, b2, hd]
  have m := length_flatMap_const t.toList (simpleBitPack · (2 ^ (bitlen (q - 1) - d) - 1)) _ len
  rw [Vector.length_toList] at m
  refine ⟨by rw [pkEncode, List.length_append, m, hl, Params.pkLen]; ring, ?_⟩
  simp only [pkDecode, pkEncode, Prod.mk.injEq]
  refine ⟨part_append_left _ _ hl, Vector.ext fun i hi => ?_⟩
  rw [Vector.getElem_ofFn, part_append_right _ _ _ _ hl, ← List.append_nil (List.flatMap _ t.toList),
    part_flatMap _ _ _ len _ i (by simpa using hi), Vector.getElem_toList]
  refine simpleBitUnpack_pack _ _ fun j => ?_
  have := h ⟨i, hi⟩ j
  rw [b2]
  simp only [Fin.getElem_fin] at this ⊢
  constructor <;> omega
theorem sig_trip (hp : Stock p) (ct : Bytes) (z : Vector R p.l) (h : Vector R2 p.k) (hl : ct.length = p.lambda / 4) (hz : norm z < p.gamma1)
    (hw : (h.toList.map (·.count true)).sum ≤ p.omega) :
    (sigEncode p ct z h).length = p.sigLen ∧ sigDecode p (sigEncode p ct z h) = (ct, z, some h) := by
  have b : bitlen (p.gamma1 - 1 + p.gamma1) = 1 + bitlen (p.gamma1 - 1) ∧ 2 ^ bitlen (p.gamma1 - 1 + p.gamma1) = 2 * p.gamma1 ∧ p.omega < 256 := by
    obtain ⟨-, -, b3, b4, b5, b6, -⟩ := bitlens
    rcases hp with rfl | rfl | rfl <;> simp only [b3, b4, b5, b6] <;> decide
  have len (w : R) : (bitPack w (p.gamma1 - 1) p.gamma1).length = 32 * (1 + bitlen (p.gamma1 - 1)) := by rw [bitPack_length, b.1]
  have m := length_flatMap_const z.toList (bitPack · (p.gamma1 - 1) p.gamma1) _ len
  rw [Vector.length_toList] at m
  refine ⟨by rw [sigEncode, List.length_append, List.length_append, m, hl, hintBitPack_length, Params.sigLen]; ring, ?_⟩
  simp only [sigDecode, sigEncode, Prod.mk.injEq]
  refine ⟨by rw [List.append_assoc]; exact part_append_left _ _ hl, Vector.ext fun i hi => ?_, ?_⟩
  · rw [Vector.getElem_ofFn, List.append_assoc, part_append_right _ _ _ _ hl, part_flatMap _ _ _ len _ i (by simpa using hi), Vector.getElem_toList]
    refine bitUnpack_pack _ _ _ fun j => ?_
    have := (norm_lt z (by omega)).1 hz ⟨i, hi⟩ j
    rw [b.2.1]
    simp only [Fin.getElem_fin] at this ⊢
    constructor <;> omega
  · rw [← Nat.add_zero (p.lambda / 4 + _), part_append_right _ _ _ _ (by rw [List.length_append, m, hl]), part, List.drop_zero,
      List.take_of_length_le (hintBitPack_length h).le, unpack_pack_hint b.2.2 h hw]
end Fips204
