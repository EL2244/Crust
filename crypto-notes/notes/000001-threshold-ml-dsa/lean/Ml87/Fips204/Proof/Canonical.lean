import Ml87.Fips204.Proof.RoundTrip
-- A copy of `Fips204.Proof.Canonical` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The places and weight of an unpacked hint -/
namespace Fips204
open Finset Common Pack
variable {p : Params}

/-- The bytes of y at the places a to a + n - 1. -/
def stretch (y : Bytes) (a n : ℕ) : Bytes := (List.range' a n).map (y.getD · 0)
theorem stretch_length (y : Bytes) (a n : ℕ) : (stretch y a n).length = n := by simp [stretch]
theorem stretch_add (y : Bytes) (a m n : ℕ) : stretch y a (m + n) = stretch y a m ++ stretch y (a + m) n := by
  rw [stretch, ← List.range'_append_1, List.map_append]; rfl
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
end Hint

theorem zWidth (hp : Stock p) : bitlen (p.gamma1 - 1 + p.gamma1) = 1 + bitlen (p.gamma1 - 1) ∧
    2 ^ bitlen (p.gamma1 - 1 + p.gamma1) = 2 * p.gamma1 ∧ p.omega < 256 := by
  obtain ⟨-, -, b3, b4, b5, b6, -⟩ := bitlens
  rcases hp with rfl | rfl | rfl <;> simp only [b3, b4, b5, b6] <;> decide
end Fips204
