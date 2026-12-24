import Fips204.Statement.Claims
import Ml87.Fips204.Proof.Ring
import Fips204.Proof.Forms
-- A copy of `Fips204.Proof.Base` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Views of the vectors of Fips204 as functions, with the small facts that all proofs use -/
namespace Fips204
open Finset Common
variable {p : Params} {X : Xof} {b : Bound} {n : ℕ} {α : Type}

/-- A vector of polynomials, held flat as Common.MLDSA does. -/
def flat (v : Vector (Vector α 256) n) : Vec n α := fun i => v[i.divNat][i.modNat]

theorem elt_flat (v : Vector (Vector α 256) n) (i : Fin n) : Ntt.elt (flat v) i = v[i].get := by
  funext k
  have h := finProdFinEquiv.symm_apply_apply (i, k)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  show v[(finProdFinEquiv (i, k)).divNat][(finProdFinEquiv (i, k)).modNat] = _
  simp only [h.1, h.2]; rfl
theorem flat_ext {v w : Vector (Vector α 256) n} (h : flat v = flat w) : v = w := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  exact congrFun ((elt_flat v ⟨i, hi⟩).symm.trans (h ▸ elt_flat w ⟨i, hi⟩)) ⟨j, hj⟩
theorem bitlens : bitlen (q - 1) = 23 ∧ bitlen (2 ^ (bitlen (q - 1) - d) - 1) = 10 ∧ bitlen (2 ^ 17 - 1) = 17 ∧ bitlen (2 ^ 19 - 1) = 19 ∧
    bitlen (2 ^ 17 - 1 + 2 ^ 17) = 18 ∧ bitlen (2 ^ 19 - 1 + 2 ^ 19) = 20 ∧ bitlen (2 ^ (d - 1) - 1 + 2 ^ (d - 1)) = 13 ∧
    bitlen (2 + 2) = 3 ∧ bitlen (4 + 4) = 4 ∧ bitlen 15 = 4 ∧ bitlen 43 = 6 := by decide +kernel
theorem h_length (x : Bytes) (n : ℕ) : (X.h x n).length = n := by simp [Xof.h]
theorem h_take (x : Bytes) {m n : ℕ} (h : m ≤ n) : (X.h x n).take m = X.h x m := by
  refine List.ext_getElem (by simp [Xof.h, h]) fun i _ _ => by simp [Xof.h]
theorem h_getD (x : Bytes) {i n : ℕ} (h : i < n) : (X.h x n).getD i 0 = X.H x i := by simp [Xof.h, List.getD_eq_getElem?_getD, h]
theorem norm_le (v : Vector R n) (B : ℕ) : norm v ≤ B ↔ ∀ (i : Fin n) (j : Fin 256), v[i][j].natAbs ≤ B := by
  have one (l : List ℤ) (m : ℕ) : l.foldl (fun m x => max m x.natAbs) m ≤ B ↔ m ≤ B ∧ ∀ x ∈ l, x.natAbs ≤ B := by
    induction l generalizing m with
    | nil => simp
    | cons a l ih => simp [ih, and_assoc]
  have all (l : List R) (m : ℕ) : l.foldl (fun m w => w.foldl (fun m x => max m x.natAbs) m) m ≤ B ↔
      m ≤ B ∧ ∀ w ∈ l, ∀ x ∈ w.toList, x.natAbs ≤ B := by
    induction l generalizing m with
    | nil => simp
    | cons a l ih => rw [List.foldl_cons, ih, ← Vector.foldl_toList, one]; simp [and_assoc]
  rw [norm, ← Vector.foldl_toList, all]
  simp only [Nat.zero_le, true_and, Vector.mem_toList_iff, Vector.mem_iff_getElem]
  exact ⟨fun h i j => h _ ⟨i, i.isLt, rfl⟩ _ ⟨j, j.isLt, rfl⟩, by
    rintro h _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; exact h ⟨i, hi⟩ ⟨j, hj⟩⟩
theorem norm_lt (v : Vector R n) {B : ℕ} (h : 0 < B) : norm v < B ↔ ∀ (i : Fin n) (j : Fin 256), v[i][j].natAbs < B := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp only [Nat.lt_succ_iff, norm_le]
theorem norm_eq_size (v : Vector R n) : norm v = size (flat v) := by
  refine le_antisymm ((norm_le v _).2 fun i j => ?_) (Finset.sup_le fun c _ => (norm_le v _).1 le_rfl c.divNat c.modNat)
  have e : v[i][j] = flat v (finProdFinEquiv (i, j)) := (congrFun (elt_flat v i) j).symm
  rw [e]; exact Finset.le_sup (f := fun i => (flat v i).natAbs) (Finset.mem_univ _)
theorem flat_modq (v : Vector R n) : flat (modq v) = Common.modq (flat v) := by funext c; simp [flat, modq, toRq, Common.modq]
theorem flat_centre (v : Vector Rq n) : flat (centre v) = centred (flat v) := by
  funext c
  simp only [flat, centre, centred, Fin.getElem_fin, Vector.getElem_map]
  generalize v[c.divNat.val][c.modNat.val] = x
  have := x.val_lt
  rw [ZMod.valMinAbs_def_pos, modpm]
  simp only [q] at this ⊢
  split_ifs <;> omega
theorem flat_sub (v w : Vector Rq n) : flat (sub v w) = flat v - flat w := by funext c; simp [flat, sub]
/-! ## Rounding -/
theorem power2Round_spec (r : Fq) : let (r1, r0) := power2Round r
    (r.val : ℤ) = r1 * 2 ^ 13 + r0 ∧ 0 ≤ r1 ∧ r1 < 1024 ∧ -4096 < r0 ∧ r0 ≤ 4096 := by
  have := r.val_lt
  simp only [power2Round, modpm, d, q] at this ⊢
  generalize r.val = n at this ⊢
  norm_num
  split_ifs <;> omega
theorem decompose_eq (h : p.gamma2 = (q - 1) / 32) (r : Fq) : decompose p r = Common.decompose r := by
  have e : (2 * (p.gamma2 : ℤ)) = 523776 := by rw [h]; norm_num [q]
  simp only [decompose, Common.decompose_form, e]
theorem decompose_range (h : Stock p) (r : Fq) : let (r1, r0) := decompose p r
    0 ≤ r1 ∧ r1 < ((q - 1) / (2 * p.gamma2) : ℕ) ∧ -(p.gamma2 : ℤ) ≤ r0 ∧ r0 ≤ p.gamma2 := by
  have := r.val_lt
  rcases h with rfl | rfl | rfl <;> simp only [decompose, modpm, q] at this ⊢ <;> generalize r.val = n at this ⊢ <;>
    norm_num <;> split_ifs <;> simp only <;> omega
theorem useHint_eq (h : p.gamma2 = (q - 1) / 32) (x : Bool) (r : Fq) : useHint p x r = (Common.useHint x r).val := by
  have r' := decompose_range (p := ml65) (.inr (.inl rfl)) r
  have e : ((q - 1) / (2 * p.gamma2) : ℕ) = 16 := by rw [h]; decide
  rw [decompose_eq rfl] at r'
  simp only [useHint, Common.useHint_form, decompose_eq h, e]
  generalize Common.decompose r = y at r' ⊢
  obtain ⟨r1, r0⟩ := y
  have v (z : ℤ) : (((z : ZMod 16).val : ℕ) : ℤ) = z % 16 := ZMod.val_intCast z
  have k : (((q - 1) / (2 * ml65.gamma2) : ℕ) : ℤ) = 16 := by decide
  simp only [k] at r'
  cases x <;> by_cases h0 : 0 < r0 <;> simp only [h0, Bool.false_eq_true, false_and, true_and, ↓reduceIte]
  all_goals first | (rw [v]; omega) | skip
  · exact_mod_cast (v (r1 + 1)).symm
  · rw [if_pos (not_lt.1 h0)]; exact_mod_cast (v (r1 - 1)).symm
end Fips204
