import Refine.Mldsa.Abs
import Rust.Std.Spec
/-! # Small facts on the readings of Abs, which the proofs of several files use -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Rust

/-- Word x of w, as a residue. -/
def fv (w : Poly) (x : ℕ) : Fq := ((w.val[x]!).val : Fq)
theorem rq_get (w : Poly) : (rq w).get = fun j : Fin 256 => fv w j := by
  funext j; show (rq w)[j.val] = _; rw [rq, Vector.getElem_ofFn]; rfl
theorem rq_ext {w : Poly} {v : Rq} (h : ∀ j : Fin 256, fv w j = v.get j) : rq w = v :=
  Vector.ext fun j hj => by rw [rq, Vector.getElem_ofFn]; exact h ⟨j, hj⟩
/-- A read of place i. -/
theorem read_spec {T : Type} [Inhabited T] {N : Usize} (w : Array T N) (i : Usize) (h : i.val < N.val) :
    w.index_usize i ⦃ x => x = w.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
theorem set_get {T : Type} [Inhabited T] {N : Usize} (w : Array T N) (i : Usize) (v : T) (j : ℕ) (h : i.val < N.val) :
    (w.set i v).val[j]! = if j = i.val then v else w.val[j]! := by
  have : w.val.length = N.val := w.property
  simp only [Array.set_val_eq]
  split_ifs with c
  · subst c; simp_lists
  · simp_lists
theorem Under.set {m : ℕ} {w : Poly} (h : Under m w) (i : Usize) (v : U32) (hi : i.val < 256) (hv : v.val < m) :
    Under m (w.set i v) :=
  fun j hj => by rw [set_get w i v j hi]; split_ifs; exacts [hv, h j hj]
theorem fv_set (w : Poly) (i : Usize) (v : U32) (j : ℕ) (h : i.val < 256) :
    fv (w.set i v) j = if j = i.val then (v.val : Fq) else fv w j := by
  unfold fv; rw [set_get w i v j h]; split_ifs <;> rfl
/-- Two lists of one length that agree from place n on. -/
theorem sameFrom_of {α : Type} [Inhabited α] {n : ℕ} {w v : List α} (hl : w.length = v.length)
    (h : ∀ j, n ≤ j → j < v.length → w[j]! = v[j]!) : SameFrom n w v := by
  refine ⟨hl, List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_⟩
  simp only [List.getElem_drop]
  have e := h (n + j) (by omega) (by simp at h2; omega)
  rwa [getElem!_pos w (n + j) (by simp at h1; omega), getElem!_pos v (n + j) (by simp at h2; omega)] at e
theorem SameFrom.trans {α : Type} {n : ℕ} {u w v : List α} (h1 : SameFrom n u w) (h2 : SameFrom n w v) : SameFrom n u v :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-! ## Places of the other readings, vectors and norms -/

theorem ri_getElem (a : Poly) (j : ℕ) (hj : j < 256) : (ri a)[j] = ((a.val[j]!).val : ℤ) := by rw [ri, Vector.getElem_ofFn]
theorem si_getElem (a : SignedPoly) (j : ℕ) (hj : j < 256) : (si a)[j] = (a.val[j]!).val := by rw [si, Vector.getElem_ofFn]
theorem ri_ext {a : Poly} {w : R} (h : ∀ j (hj : j < 256), ((a.val[j]!).val : ℤ) = w[j]) : ri a = w :=
  Vector.ext fun j hj => by rw [ri_getElem a j hj]; exact h j hj
theorem si_ext {a : SignedPoly} {w : R} (h : ∀ j (hj : j < 256), (a.val[j]!).val = w[j]) : si a = w :=
  Vector.ext fun j hj => by rw [si_getElem a j hj]; exact h j hj
theorem vq_getElem (v : List Poly) (n i : ℕ) (hi : i < n) : (vq v n)[i] = rq v[i]! := by rw [vq, Vector.getElem_ofFn]
theorem vq_ext {v : List Poly} {n : ℕ} {w : Vector Rq n} (h : ∀ i (hi : i < n), rq v[i]! = w[i]) : vq v n = w :=
  Vector.ext fun i hi => by rw [vq_getElem v n i hi]; exact h i hi
theorem AllUnder.set {m n : ℕ} {v : List Poly} (h : AllUnder m v n) (i : ℕ) (w : Poly) (hw : Under m w) :
    AllUnder m (v.set i w) n := by
  refine ⟨by simpa using h.1, fun r hr => ?_⟩
  have hl : r < v.length := by have := h.1; omega
  by_cases c : r = i
  · subst c; rwa [getElem!_pos _ _ (by simpa using hl), List.getElem_set_self]
  · rw [getElem!_pos _ _ (by simpa using hl), List.getElem_set_ne (Ne.symm c), ← getElem!_pos]; exact h.2 r hr

theorem norm1_le (w : R) (B : ℕ) : norm1 w ≤ B ↔ ∀ j : Fin 256, w[j].natAbs ≤ B := by
  have one (l : List ℤ) (m : ℕ) : l.foldl (fun m x => max m x.natAbs) m ≤ B ↔ m ≤ B ∧ ∀ x ∈ l, x.natAbs ≤ B := by
    induction l generalizing m with
    | nil => simp
    | cons a l ih => simp [ih, and_assoc]
  rw [norm1, ← Vector.foldl_toList, one]
  simp only [Nat.zero_le, true_and, Vector.mem_toList_iff, Vector.mem_iff_getElem]
  exact ⟨fun h j => h _ ⟨j, j.isLt, rfl⟩, by rintro h _ ⟨j, hj, rfl⟩; exact h ⟨j, hj⟩⟩
theorem le_norm1 (w : R) (j : Fin 256) : w[j].natAbs ≤ norm1 w := (norm1_le w _).1 le_rfl j
theorem norm1_lt (w : R) {B : ℕ} (h : 0 < B) : norm1 w < B ↔ ∀ j : Fin 256, w[j].natAbs < B := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp only [Nat.lt_succ_iff, norm1_le]
/-- The largest size of a fold over lists, from a start m. -/
theorem foldl_max (l : List ℤ) (m : ℕ) :
    l.foldl (fun m x => max m x.natAbs) m = max m (l.foldl (fun m x => max m x.natAbs) 0) := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons]; rw [ih, ih (max 0 _)]; omega
/-- norm1 as a loop over the places. -/
theorem norm1_eq (w : R) : norm1 w = (List.range 256).foldl (fun m j => max m (w[j]!).natAbs) 0 := by
  have e : w.toList = (List.range 256).map fun j => w[j]! :=
    List.ext_getElem (by simp) fun j h1 h2 => by simp at h1; simp [getElem!_pos w j h1]
  rw [norm1, ← Vector.foldl_toList, e, List.foldl_map]
/-- The norm of a vector as a loop over its polynomials. -/
theorem norm_eq {n : ℕ} (v : Vector R n) : Fips204.norm v = (List.range n).foldl (fun m i => max m (norm1 v[i]!)) 0 := by
  have all (l : List R) (m : ℕ) : l.foldl (fun m w => w.foldl (fun m x => max m x.natAbs) m) m =
      l.foldl (fun m w => max m (norm1 w)) m := by
    induction l generalizing m with
    | nil => rfl
    | cons a l ih => simp only [List.foldl_cons]; rw [ih, ← Vector.foldl_toList, foldl_max, norm1, Vector.foldl_toList]
  have e : v.toList = (List.range n).map fun i => v[i]! :=
    List.ext_getElem (by simp) fun j h1 h2 => by simp at h1; simp [getElem!_pos v j h1]
  rw [Fips204.norm, ← Vector.foldl_toList, all, e, List.foldl_map]

end Refine.Mldsa
