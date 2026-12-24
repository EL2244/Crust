import Fips204.Proof.RoundTrip
/-! # A key or signature that decodes has one encoding -/
namespace Fips204
open Finset Common Pack
variable {p : Params}

theorem pack_bitUnpack (v : Bytes) (a y : ℕ) (h : v.length = 32 * bitlen (a + y)) : bitPack (bitUnpack v a y) a y = v := by
  refine eq_of_number (by rw [bitPack_length, h]) ?_
  rw [show bitPack _ a y = packed _ (fun x => ((y : ℤ) - x).toNat) _ from bitPack_form ..,
    number_packed _ _ _ (fun i => number v / 2 ^ (bitlen (a + y) * i) % 2 ^ bitlen (a + y))
      fun i => by rw [bitUnpack_get, sub_sub_cancel, Int.toNat_natCast, Nat.mod_mod], joined_digits, Nat.mod_eq_of_lt]
  have := number_lt v
  rwa [h, pow256, show 8 * (32 * bitlen (a + y)) = bitlen (a + y) * 256 by ring] at this

/-- The bytes of y at the places a to a + n - 1. -/
def stretch (y : Bytes) (a n : ℕ) : Bytes := (List.range' a n).map (y.getD · 0)
theorem stretch_length (y : Bytes) (a n : ℕ) : (stretch y a n).length = n := by simp [stretch]
theorem stretch_add (y : Bytes) (a m n : ℕ) : stretch y a (m + n) = stretch y a m ++ stretch y (a + m) n := by
  rw [stretch, ← List.range'_append_1, List.map_append]; rfl
theorem stretch_all (y : Bytes) : stretch y 0 y.length = y :=
  List.ext_getElem (stretch_length ..) fun i _ h => by simp [stretch, List.getD_eq_getElem?_getD, h]
theorem stretch_rises {y : Bytes} {a b : ℕ} (h : ∀ j, a < j → j < b → (y.getD (j - 1) 0).val < (y.getD j 0).val) :
    (stretch y a (b - a)).Pairwise (· < ·) := by
  have up (i d : ℕ) (hi : a ≤ i) (hd : i + d + 1 < b) : y.getD i 0 < y.getD (i + d + 1) 0 := by
    induction d with
    | zero => exact h (i + 1) (by omega) hd
    | succ d ih => exact (ih (by omega)).trans (h (i + d + 2) (by omega) hd)
  refine List.pairwise_iff_getElem.2 fun i j hi hj l => ?_
  rw [stretch_length] at hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l
  simp only [stretch, List.getElem_map, List.getElem_range', Nat.one_mul]
  exact (show a + (i + d + 1) = a + i + d + 1 by omega) ▸ up (a + i) d (by omega) (by omega)

section Hint
variable {y : Bytes} {h : Vector R2 p.k}
theorem places_unpacked (e : hintBitUnpack p y = some h) (i : ℕ) (hi : i < p.k) :
    places h[i] = stretch y (firstOf p y i) (lastOf p y i - firstOf p y i) := by
  obtain ⟨H, G⟩ := (hintBitUnpack_eq_some y h).1 e
  have s1 : (places h[i]).Pairwise (· < ·) := (List.pairwise_lt_finRange 256).filter _
  have s2 := stretch_rises (H.2.1 i hi)
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ u v => absurd u (lt_asymm v)) s1 s2
    ((List.perm_ext_iff_of_nodup (s1.imp ne_of_lt) (s2.imp ne_of_lt)).2 fun x => ?_)
  have m : x ∈ places h[i] ↔ h[(⟨i, hi⟩ : Fin p.k)][x] = true := by simp [places]
  have := (H.1 i hi).1
  rw [m, G, stretch, List.mem_map]
  exact exists_congr fun j => by rw [List.mem_range'_1, ← and_assoc]; exact and_congr_left fun _ => by dsimp only; omega
theorem rows_unpacked (e : hintBitUnpack p y = some h) (m : ℕ) (hm : m ≤ p.k) :
    (h.toList.take m).flatMap places = stretch y 0 (firstOf p y m) := by
  induction m with
  | zero => simp [firstOf, stretch]
  | succ m ih =>
    have := (((hintBitUnpack_eq_some y h).1 e).1.1 m hm).1
    rw [List.take_succ_eq_append_getElem (by simpa using hm), List.flatMap_append, ih (by omega), List.flatMap_singleton,
      Vector.getElem_toList, places_unpacked e m hm, show firstOf p y (m + 1) = firstOf p y m + (lastOf p y m - firstOf p y m) by
        simp only [firstOf, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at this ⊢; omega, stretch_add, Nat.zero_add]
theorem count_unpacked (e : hintBitUnpack p y = some h) (m : ℕ) (hm : m ≤ p.k) :
    ((h.toList.take m).map (·.count true)).sum = firstOf p y m := by rw [← places_sum, rows_unpacked e m hm, stretch_length]
theorem weight_unpacked (e : hintBitUnpack p y = some h) : weight h = firstOf p y p.k := by
  rw [← count_unpacked e p.k le_rfl, List.take_of_length_le (by simp), weight]
/-- An unpacked hint has at most omega ones. -/
theorem weight_le_omega (e : hintBitUnpack p y = some h) : weight h ≤ p.omega := by
  rw [weight_unpacked e, firstOf]
  split
  · exact Nat.zero_le _
  · exact (((hintBitUnpack_eq_some y h).1 e).1.1 _ (by omega)).2
/-- HintBitPack gives back the string from which a hint was unpacked. -/
theorem pack_unpack_hint (hl : y.length = p.omega + p.k) (e : hintBitUnpack p y = some h) : hintBitPack p h = y := by
  have w := weight_le_omega e
  have w' := weight_unpacked e
  have r := rows_unpacked e p.k le_rfl
  rw [List.take_of_length_le (by simp)] at r
  rw [hintBitPack_eq h w, r, show (h.toList.map (·.count true)).sum = firstOf p y p.k from w']
  rw [w'] at w
  conv_rhs => rw [← stretch_all y, hl, stretch_add, ← Nat.add_sub_cancel' w, stretch_add, Nat.zero_add, Nat.zero_add, Nat.add_sub_cancel' w]
  congr 1
  · congr 1
    refine List.ext_getElem (by simp [stretch]) fun j h1 _ => Fin.ext ?_
    rw [List.length_replicate] at h1
    simp only [stretch, List.getElem_replicate, List.getElem_map, List.getElem_range', Nat.one_mul]
    exact (((hintBitUnpack_eq_some y h).1 e).1.2.2 _ (by omega) (by omega)).symm
  · refine List.ext_getElem (by simp [stretch]) fun j h1 _ => Fin.ext ?_
    rw [List.length_map, List.length_range] at h1
    simp only [stretch, List.getElem_map, List.getElem_range, List.getElem_range', Nat.one_mul, count_unpacked e (j + 1) h1, firstOf,
      Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, lastOf, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Fin.isLt _)
end Hint

theorem zWidth (hp : Stock p) : bitlen (p.gamma1 - 1 + p.gamma1) = 1 + bitlen (p.gamma1 - 1) ∧
    2 ^ bitlen (p.gamma1 - 1 + p.gamma1) = 2 * p.gamma1 ∧ p.omega < 256 := by
  obtain ⟨-, -, b3, b4, b5, b6, -⟩ := bitlens
  rcases hp with rfl | rfl | rfl <;> simp only [b3, b4, b5, b6] <;> decide
/-- sigEncode gives back the string from which a signature was decoded. -/
theorem sigEncode_sigDecode (hp : Stock p) {sig ct : Bytes} {z : Vector R p.l} {h : Vector R2 p.k} (hl : sig.length = p.sigLen)
    (e : sigDecode p sig = (ct, z, some h)) : sigEncode p ct z h = sig ∧ weight h ≤ p.omega := by
  simp only [sigDecode, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, e⟩ := e
  refine ⟨?_, weight_le_omega e⟩
  generalize hm : 32 * (1 + bitlen (p.gamma1 - 1)) = m at e ⊢
  have hs : sig.length = p.lambda / 4 + m * p.l + (p.omega + p.k) := by rw [hl, Params.sigLen, ← hm]; ring
  have rows : (List.finRange p.l).flatMap (fun i : Fin p.l => bitPack (bitUnpack (part sig (p.lambda / 4 + m * i) m)
      (p.gamma1 - 1) p.gamma1) (p.gamma1 - 1) p.gamma1) = (List.range p.l).flatMap fun i => part sig (p.lambda / 4 + m * i) m := by
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    refine List.flatMap_congr fun i _ => pack_bitUnpack _ _ _ ?_
    have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt i.isLt)
    rw [(zWidth hp).1, hm, part, List.length_take, List.length_drop, hs]
    rw [Nat.mul_succ] at this; omega
  rw [sigEncode, pack_unpack_hint (by rw [part, List.length_take, List.length_drop, hs]; omega) e, Vector.toList_ofFn,
    List.ofFn_eq_map, List.flatMap_map, rows, flatMap_part]
  simp only [part, List.drop_zero]
  rw [List.take_of_length_le (l := sig.drop (p.lambda / 4 + m * p.l)) (by rw [List.length_drop, hs]; omega), ← List.take_add,
    List.take_append_drop]

theorem canonical_holds : Canonical := fun _ hp => ⟨pkEncode_pkDecode hp, fun _ _ _ _ => sigEncode_sigDecode hp⟩
end Fips204
