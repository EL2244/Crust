import Refine.GlazeProof.Statement.Game
import Refine.GlazeProof.Proof.Abs
import Refine.GlazeProof.Proof.Sound
/-! # Tables, places and polynomials, as lists and as typed values -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed)
open Fips204.Keccak (encodeString)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Setting}

/-! ## Tables -/
section
variable {α : Type} {m n : ℕ}
theorem flat_eq (x : Fin m → Fin n → α) : flat x = List.ofFn fun k : Fin (m * n) => x k.divNat k.modNat := by
  rw [List.ofFn_mul, flat]
  congr 2
  funext i
  congr 1
  funext j
  have := j.2
  congr 1 <;> apply Fin.ext
  · show _ = (i.val * n + j.val) / n
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt this, Nat.zero_add]
  · show _ = (i.val * n + j.val) % n
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt this]
theorem flat_length (x : Fin m → Fin n → α) : (flat x).length = m * n := by simp [flat_eq]
theorem flat_getD (x : Fin m → Fin n → α) (i j : ℕ) (hi : i < m) (hj : j < n) (d : α) :
    (flat x).getD (i * n + j) d = x ⟨i, hi⟩ ⟨j, hj⟩ := by
  have lt : i * n + j < m * n := by
    calc i * n + j < (i + 1) * n := by rw [Nat.succ_mul]; omega
      _ ≤ m * n := Nat.mul_le_mul_right _ hi
  rw [flat_eq, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_ofFn]
  congr 1 <;> apply Fin.ext
  · show (i * n + j) / n = i
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  · show (i * n + j) % n = j
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
theorem ofFn_getD (l : List α) (h : l.length = n) (d : α) : (List.ofFn fun i : Fin n => l.getD i d) = l := by
  subst h
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp
theorem flat_of_list (l : List α) (h : l.length = m * n) (d : α) :
    flat (fun (i : Fin m) (j : Fin n) => l.getD (i * n + j) d) = l := by
  rw [flat_eq, ← ofFn_getD l h d]
  congr 1
  funext k
  rw [ofFn_getD l h d]
  congr 1
  exact Nat.div_add_mod' _ _
theorem rows_of_list (l : List (List α)) (h : l.length = m) (h' : ∀ r ∈ l, r.length = n) (d : α) :
    (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => (l.getD i []).getD j d) = l := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
  exact ofFn_getD _ (h' _ (List.getElem_mem h2)) d
theorem part_flat (x : Fin m → Fin n → α) (i : ℕ) (hi : i < m) : part (flat x) (i * n) n = List.ofFn (x ⟨i, hi⟩) := by
  have le : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at le
  refine List.ext_getElem (by simp [part, flat_length]; omega) fun j h1 h2 => ?_
  have hj : j < n := by simpa using h2
  have := flat_getD x i j hi hj (x ⟨i, hi⟩ ⟨j, hj⟩)
  rw [List.getD_eq_getElem _ _ (by rw [flat_length]; omega)] at this
  simp [part, this]
theorem part_getD (l : List α) (a k j : ℕ) (hj : j < k) (d : α) : (part l a k).getD j d = l.getD (a + j) d := by
  simp [part, List.getD_eq_getElem?_getD, hj]
theorem cube_eq {k : ℕ} (x : Fin k → Fin m → Fin n → α) :
    (List.ofFn fun i => flat (x i)).flatten = flat fun i (c : Fin (m * n)) => x i c.divNat c.modNat := by
  simp only [flat_eq (m := m)]; rfl
theorem cube_getD {k : ℕ} (x : Fin k → Fin m → Fin n → α) (i j t : ℕ) (hi : i < k) (hj : j < m) (ht : t < n) (d : α) :
    (List.ofFn fun i => flat (x i)).flatten.getD ((i * m + j) * n + t) d = x ⟨i, hi⟩ ⟨j, hj⟩ ⟨t, ht⟩ := by
  have lt : j * n + t < m * n := by
    calc j * n + t < (j + 1) * n := by rw [Nat.succ_mul]; omega
      _ ≤ m * n := Nat.mul_le_mul_right _ hj
  rw [cube_eq, show (i * m + j) * n + t = i * (m * n) + (j * n + t) by ring, flat_getD _ _ _ hi lt]
  congr 1 <;> apply Fin.ext
  · show (j * n + t) / n = j
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  · show (j * n + t) % n = t
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
theorem cube_of_list {k : ℕ} (l : List α) (h : l.length = k * (m * n)) (d : α) :
    (List.ofFn fun i : Fin k => flat fun (j : Fin m) (t : Fin n) => l.getD ((i * m + j) * n + t) d).flatten = l := by
  rw [cube_eq, ← flat_of_list l h d]
  congr 1
  funext i c
  rw [flat_of_list l h d]
  congr 1
  have := Nat.div_add_mod' c.val n
  show (i.val * m + c.val / n) * n + c.val % n = i.val * (m * n) + c.val
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, this]
end

/-! ## Places -/
theorem later_eq : laterPlaces = ((List.range 2336).filter fun n =>
    decide (1632 ≤ n ∧ n < 1691 ∨ 1696 ≤ n ∧ n < 2050 ∨ 2064 ≤ n ∧ n < 2322)).map fun n => (n / 16, n % 16) := by decide +kernel
theorem leaf_eq : leafPlaces = ((List.range 2336).filter fun n =>
    decide (n < 1088 ∧ n % 272 < 257 ∨ 1088 ≤ n ∧ n < 1095)).map fun n => (n / 16, n % 16) := by decide +kernel
theorem spot_of (c : Spot) : spot (16 * c.1.val + c.2.val) = c := by
  have h1 := c.1.2
  have h2 := c.2.2
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · show (16 * c.1.val + c.2.val) / 16 % 146 = _
    omega
  · show (16 * c.1.val + c.2.val) % 16 = _
    omega
theorem mem_places {Q : ℕ → Prop} [DecidablePred Q] (p : Place) :
    p ∈ ((List.range 2336).filter fun n => decide (Q n)).map (fun n => (n / 16, n % 16)) ↔
      p.1 < 146 ∧ p.2 < 16 ∧ Q (16 * p.1 + p.2) := by
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
    exact ⟨by show n / 16 < 146; omega, Nat.mod_lt _ (by decide), by rwa [Nat.div_add_mod]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, ⟨by omega, h3⟩, Prod.ext (by show _ / 16 = _; omega) (by show _ % 16 = _; omega)⟩
theorem mem_later (c : Spot) : (c.1.val, c.2.val) ∈ laterPlaces ↔ IsLater c := by
  rw [later_eq, mem_places]; exact ⟨fun h => h.2.2, fun h => ⟨c.1.2, c.2.2, h⟩⟩
theorem mem_leaf (c : Spot) : (c.1.val, c.2.val) ∈ leafPlaces ↔ IsLeaf c := by
  rw [leaf_eq, mem_places]; exact ⟨fun h => h.2.2, fun h => ⟨c.1.2, c.2.2, h⟩⟩
theorem later_spot {p : Place} (h : p ∈ laterPlaces) : ∃ c : Spot, p = (c.1.val, c.2.val) := by
  rw [later_eq, mem_places] at h; exact ⟨(⟨p.1, h.1⟩, ⟨p.2, h.2.1⟩), rfl⟩
theorem lengths : leafPlaces.length = 1035 ∧ laterPlaces.length = 671 := by decide +kernel

/-- A list of 671 values is the list of some later entries. -/
theorem listed_of (l : List F) (h : l.length = 671) :
    listed (fun c : {c // IsLater c} => (l.getD (laterPlaces.idxOf (c.1.1.val, c.1.2.val)) 0 : Score)) laterPlaces = l := by
  have nd : laterPlaces.Nodup := (List.nodup_append.1 places_nodup).2.1
  refine List.ext_getElem (by rw [listed, List.length_map, lengths.2, h]) fun i h1 h2 => ?_
  have hi : i < laterPlaces.length := by rw [lengths.2]; omega
  obtain ⟨c, hc⟩ := later_spot (List.getElem_mem hi)
  have hl : IsLater c := (mem_later c).1 (hc ▸ List.getElem_mem hi)
  simp only [listed, List.getElem_map, hc, spot_of, dif_pos hl]
  rw [← hc, nd.idxOf_getElem, List.getD_eq_getElem _ _ h2]

theorem offsets_listed (x : Opened) (y : Later) (c : Spot) :
    offsets (listed x leafPlaces) (listed y laterPlaces) (c.1.val, c.2.val) = offset x y c := by
  obtain ⟨h1, h2, -, -⟩ := placed (listed x leafPlaces) (listed y laterPlaces) (by rw [listed, List.length_map, lengths.1])
    (by rw [listed, List.length_map, lengths.2])
  have zip : ∀ (l : List Place) (f : Place → F) p, p ∈ l → (p, f p) ∈ l.zip (l.map f) := fun l f p hp => by
    rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map]
    exact List.mem_map.2 ⟨p, hp, rfl⟩
  unfold offset
  split
  · rename_i h
    refine (h1 _ (List.mem_append_left _ (zip _ _ _ ((mem_leaf c).2 h)))).trans ?_
    simp only [spot_of, dif_pos h]
  · rename_i h
    split
    · rename_i h'
      refine (h1 _ (List.mem_append_right _ (zip _ _ _ ((mem_later c).2 h')))).trans ?_
      simp only [spot_of, dif_pos h']
    · rename_i h'
      exact h2 _ fun m => (List.mem_append.1 m).elim (fun k => h ((mem_leaf c).1 k)) fun k => h' ((mem_later c).1 k)

/-! ## Polynomials -/
theorem lagrange_score (n i : ℕ) (x : Score) :
    @Eq Score (lagrange n i x) (∏ j ∈ (range n).erase i, (x - (j + 1 : ℕ)) / (((i + 1 : ℕ) : Score) - (j + 1 : ℕ))) := rfl
theorem eval_score (c : List Score) (x : Score) : @Eq Score (eval c x) (∑ i ∈ range c.length, c.getD i 0 * x ^ i) := rfl
theorem eval_ofFn {n : ℕ} (a : Fin n → Score) (x : Score) : @Eq Score (eval (List.ofFn a) x) (∑ r, a r * x ^ r.val) := by
  rw [eval_score, List.length_ofFn, ← Fin.sum_univ_eq_sum_range (fun i => (List.ofFn a).getD i 0 * x ^ i)]
  exact sum_congr rfl fun r _ => by rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
theorem poly_eval {n : ℕ} (a : Fin n → Score) (x : Score) : (poly a).eval x = eval (List.ofFn a) x := by
  rw [eval_ofFn, poly, Polynomial.eval_finsetSum]
  exact sum_congr rfl fun r _ => Polynomial.eval_monomial
theorem through_eval {n : ℕ} (a : Fin n → Score) (x : Score) :
    (through a).eval x = ∑ t : Fin n, a t * (lagrange n t x : Score) := by
  rw [through, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun t _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, lagrange_score, Lagrange.basis, Polynomial.eval_prod]
  congr 1
  refine prod_bij (fun j _ => j.val) (fun j hj => ?_) (fun a _ b _ e => Fin.ext e) (fun j hj => ?_) fun j _ => ?_
  · exact mem_erase.2 ⟨fun e => (mem_erase.1 hj).1 (Fin.ext e), mem_range.2 j.2⟩
  · exact ⟨⟨j, mem_range.1 (mem_erase.1 hj).2⟩, mem_erase.2 ⟨fun e => (mem_erase.1 hj).1 (congrArg Fin.val e), mem_univ _⟩, rfl⟩
  · simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    rw [div_eq_inv_mul]

theorem row_small {ρ : Row} (h : ρ ∈ rows) : 0 < ρ.N ∧ ρ.m₀ < 2 ^ 20 ∧ ρ.b.toNat < 2 ^ 16 := by
  have k : 0 < ρ.N ∧ 0 < ρ.bt ∧ ρ.bt < 1000 := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have m1 : 702 * ρ.bt ≤ 10000 * ρ.m₀ ∧ ρ.m₀ < 2 ^ 20 ∧ 0 < ρ.m₀ := by unfold Row.m₀; omega
  refine ⟨k.1, m1.2.1, (Int.toNat_lt' (by decide)).2 (Int.floor_lt.2 ?_)⟩
  have l := Real.log_two_gt_d9
  have a : (702 : ℝ) * ρ.bt ≤ 10000 * ρ.m₀ := by exact_mod_cast m1.1
  have b : (0 : ℝ) < ρ.m₀ := by exact_mod_cast m1.2.2
  rw [Row.scale, div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
  push_cast
  nlinarith

end Refine.Glaze.Argument
