import Refine.Pingo.Proof.Seeds.Make
/-! # The weights of all sets have a large common factor, so that their sizes sum to less than 2^64 -/
noncomputable section
namespace Refine.Pingo.Bd
open Finset _root_.Pingo

/-- t! times phi of the set u at the place me. -/
def weight (t me u : ℕ) : ℤ := ∏ p ∈ range t, if u.testBit p then (p : ℤ) - me else p + 1
/-- Its size, on a set of numbers. -/
def size (j k : ℕ) (U : Finset ℕ) : ℕ := ∏ p ∈ range k, if p ∈ U then Nat.dist p j else p + 1
/-- The sum and the greatest common divisor of the sizes of the sets of r numbers below k. -/
def table (op : ℕ → ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => table op j k 0 * (k + 1)
  | k + 1, r + 1 => op (table op j k (r + 1) * (k + 1)) (table op j k r * Nat.dist k j)

theorem size_insert (j k : ℕ) (U : Finset ℕ) : size j (k + 1) (insert k U) = size j k U * Nat.dist k j := by
  rw [size, prod_range_succ, if_pos (mem_insert_self ..)]
  congr 1
  exact prod_congr rfl fun p hp => by simp [(mem_range.1 hp).ne]
theorem size_not (j k : ℕ) (U : Finset ℕ) (h : k ∉ U) : size j (k + 1) U = size j k U * (k + 1) := by
  rw [size, prod_range_succ, if_neg h]; rfl
theorem sum_size (j k r : ℕ) : ∑ U ∈ (range k).powerset, (if #U = r then size j k U else 0) = table (· + ·) j k r := by
  induction k generalizing r with
  | zero => cases r <;> simp [size, table]
  | succ k ih =>
    have out (U) (h : U ∈ (range k).powerset) : k ∉ U := fun m => by simpa using mem_powerset.1 h m
    rw [range_add_one, sum_powerset_insert (by simp),
      sum_congr rfl (g := fun U => (if #U = r then size j k U else 0) * (k + 1)) fun U h => by rw [size_not _ _ _ (out U h)]; simp,
      ← sum_mul, ih]
    cases r with
    | zero => rw [sum_eq_zero fun U h => by rw [if_neg (by simp)]]; rfl
    | succ r =>
      rw [sum_congr rfl (g := fun U => (if #U = r then size j k U else 0) * Nat.dist k j) fun U h => by
        rw [size_insert, card_insert_of_notMem (out U h)]; simp, ← sum_mul, ih]
      rfl
theorem dvd_size (j k : ℕ) (U : Finset ℕ) (h : U ⊆ range k) : table Nat.gcd j k #U ∣ size j k U := by
  induction k generalizing U with
  | zero => rw [subset_empty.1 h]; simp [table]
  | succ k ih =>
    by_cases m : k ∈ U
    · have sub : U.erase k ⊆ range k := fun p hp => by
        have := mem_range.1 (h (mem_of_mem_erase hp)); have := ne_of_mem_erase hp; exact mem_range.2 (by omega)
      rw [← insert_erase m, size_insert, card_insert_of_notMem (notMem_erase k U)]
      exact (Nat.gcd_dvd_right ..).trans (Nat.mul_dvd_mul_right (ih _ sub) _)
    · have sub : U ⊆ range k := fun p hp => by
        have := mem_range.1 (h hp); have : p ≠ k := fun e => m (e ▸ hp); exact mem_range.2 (by omega)
      rw [size_not _ _ _ m]
      refine Dvd.dvd.trans ?_ (Nat.mul_dvd_mul_right (ih _ sub) _)
      cases #U with
      | zero => rfl
      | succ r => exact Nat.gcd_dvd_left ..
theorem room : ∀ x ∈ [(5, 2), (7, 3), (9, 4), (13, 6), (17, 8)], ∀ j < x.1,
    table (· + ·) j x.1 x.2 < 2 ^ 64 * table Nat.gcd j x.1 x.2 := by decide +kernel

variable {T f : ℕ}
theorem word_bit (U : Finset (Fin T)) (p : ℕ) : (word U).testBit p = decide (p ∈ U.map Fin.valEmbedding) := by
  rw [Bool.eq_iff_iff, Sd.testBit_word']; simp
theorem abs_weight (j : ℕ) (U : Finset (Fin T)) : (weight T j (word U)).natAbs = size j T (U.map Fin.valEmbedding) := by
  rw [weight, size, ← Int.natAbsHom_apply, map_prod]
  refine prod_congr rfl fun p _ => ?_
  rw [word_bit, Int.natAbsHom_apply]
  by_cases h : p ∈ U.map Fin.valEmbedding <;> simp only [h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, Nat.dist] <;> omega
theorem weight_phi (π : Places T F) (h : Counts π) (j : Fin T) (U : Finset (Fin T)) :
    (weight T j (word U) : F) * (∏ p ∈ range T, (p + 1 : F))⁻¹ = π.phi U (π.x j) := by
  rw [weight, Int.cast_prod, ← prod_inv_distrib, ← prod_mul_distrib, prod_range, Places.phi, ← prod_filter_mul_prod_filter_not univ (· ∈ U),
    filter_univ_mem, prod_eq_one (s := filter _ _), mul_one]
  · refine prod_congr rfl fun p hp => ?_
    rw [word_bit, h p, h j]; simp [hp, div_eq_mul_inv, Fin.val_inj]
  · intro p hp
    have := π.ne p
    rw [h p] at this
    rw [word_bit]
    simp only [mem_filter, mem_univ, true_and] at hp
    simp only [mem_map, Fin.valEmbedding_apply, Fin.val_inj, exists_eq_right, hp, decide_false, Bool.false_eq_true, if_false]
    push_cast at this ⊢
    exact mul_inv_cancel₀ this
/-- A product over the first k places lies below 2^62 in size. -/
theorem weight_small (k me u : ℕ) (hk : k ≤ 17) (hm : me < 17) : (weight k me u).natAbs < 2 ^ 62 := by
  have a : (weight k me u).natAbs ≤ ∏ p ∈ range k, max (p + 1) (16 - p) := by
    rw [weight, ← Int.natAbsHom_apply, map_prod]
    refine prod_le_prod' fun p _ => ?_
    rw [Int.natAbsHom_apply]
    split_ifs <;> omega
  have b : ∏ p ∈ range k, max (p + 1) (16 - p) ≤ ∏ p ∈ range 17, max (p + 1) (16 - p) :=
    prod_le_prod_of_subset_of_one_le' (range_mono hk) fun p _ _ => by omega
  exact (a.trans b).trans_lt (by decide +kernel)
theorem weight_ne (t me u : ℕ) (h : u.testBit me = false) : weight t me u ≠ 0 :=
  prod_ne_zero_iff.2 fun p _ => by
    split_ifs with c
    · have : p ≠ me := fun e => by rw [e, h] at c; cases c
      omega
    · omega
/-- The sizes over a common divisor that each common divisor divides sum to less than 2^64. -/
theorem total_small (h : SizesOfRow T f) (j : Fin T) (l : List (Sets T f)) (nd : l.Nodup) (g : ℕ) (g0 : 0 < g)
    (hg : ∀ d, (∀ U ∈ l, d ∣ (weight T j (word U.1)).natAbs) → d ∣ g) :
    (l.map fun U => (weight T j (word U.1)).natAbs / g).sum < 2 ^ 64 := by
  have sub (U : Sets T f) : U.1.map Fin.valEmbedding ⊆ range T := fun p hp => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 hp; exact mem_range.2 u.2
  have d : table Nat.gcd j T f ≤ g := Nat.le_of_dvd g0 (hg _ fun U _ => by
    have := dvd_size j T _ (sub U); rwa [card_map, U.2, ← abs_weight] at this)
  have s : (l.map fun U => (weight T j (word U.1)).natAbs).sum ≤ table (· + ·) j T f := by
    rw [← sum_size, ← List.sum_toFinset _ nd]
    calc _ = ∑ V ∈ l.toFinset.image fun U => U.1.map Fin.valEmbedding, (if #V = f then size j T V else 0) := by
          rw [sum_image fun a _ b _ e => Subtype.ext (map_injective _ e)]
          exact sum_congr rfl fun U _ => by rw [if_pos (by rw [card_map, U.2]), abs_weight]
      _ ≤ _ := sum_le_sum_of_subset fun V hV => by obtain ⟨U, -, rfl⟩ := mem_image.1 hV; exact mem_powerset.2 (sub U)
  have m : (l.map fun U => (weight T j (word U.1)).natAbs / g).sum * g ≤ (l.map fun U => (weight T j (word U.1)).natAbs).sum := by
    rw [← List.sum_map_mul_right]; exact List.sum_le_sum fun U _ => Nat.div_mul_le_self ..
  have r := room (T, f) h j j.2
  exact Nat.lt_of_mul_lt_mul_right (a := g) ((m.trans s).trans_lt (r.trans_le (Nat.mul_le_mul_left _ d)))

end Refine.Pingo.Bd
