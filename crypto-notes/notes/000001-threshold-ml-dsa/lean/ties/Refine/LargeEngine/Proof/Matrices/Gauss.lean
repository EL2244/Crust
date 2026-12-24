import Refine.LargeEngine.Statement.Base
import Rust.Std.Spec
/-! # Gauss-Jordan elimination over a local ring, and square matrices in lists -/
noncomputable section
namespace Refine.LargeEngine.Proof.Gauss
open Finset Classical

theorem local_zmod {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : IsLocalRing (ZMod (p ^ k)) := by
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.one_lt⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : p ∣ a.val
  · obtain ⟨b, e⟩ := h
    refine .inr (IsNilpotent.isUnit_one_sub ⟨k, ?_⟩)
    rw [← ZMod.natCast_zmod_val a, e, ← Nat.cast_pow, mul_pow, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  · exact .inl (ZMod.natCast_zmod_val a ▸ (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).2 h)

variable {R : Type} [CommRing R] {n k r : ℕ} {A B M : ℕ → ℕ → R}
/-- The square matrix on the first n rows and columns. -/
def sq (n : ℕ) (M : ℕ → ℕ → R) : Matrix (Fin n) (Fin n) R := fun i j => M i j
/-- B M = A, the rows of M lie in the span of those of A, and the first k columns of A are those of the unit matrix. -/
structure Part (n k : ℕ) (M A B : ℕ → ℕ → R) : Prop where
  times : ∀ i < n, ∀ j < n, ∑ l ∈ range n, B i l * M l j = A i j
  back : ∀ (I : Ideal R) (x : ℕ → R), (∀ i < n, ∑ j ∈ range n, A i j * x j ∈ I) → ∀ i < n, ∑ j ∈ range n, M i j * x j ∈ I
  unit : ∀ i < n, ∀ j < k, A i j = if i = j then 1 else 0
/-- Row r comes to row k, scaled by u. -/
def brought (k r : ℕ) (u : R) (C : ℕ → ℕ → R) (i j : ℕ) : R := if i = k then C r j * u else C (Equiv.swap k r i) j
/-- Multiples of row k leave the other rows, with the factors in column k of A. -/
def cleared (k : ℕ) (A C : ℕ → ℕ → R) (i j : ℕ) : R := if i = k then C i j else C i j - A i k * C k j
theorem swap_lt {i : ℕ} (hk : k < n) (hr : r < n) (hi : i < n) : Equiv.swap k r i < n := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption
theorem Part.start : Part n 0 M M fun i j => if i = j then 1 else 0 :=
  ⟨fun i hi j _ => by simp [hi], fun _ _ h => h, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Part.pivot [IsLocalRing R] (h : Part n k M A B) (hk : k < n) (hM : IsUnit (sq n M)) : ∃ r, k ≤ r ∧ r < n ∧ IsUnit (A r k) := by
  by_contra c
  push Not at c
  let x : ℕ → R := fun j => if j < k then -A j k else if j = k then 1 else 0
  have hx := h.back (IsLocalRing.maximalIdeal R) x fun i hi => ?_
  · obtain ⟨N, hN⟩ := hM.exists_left_inv
    have e : (1 : R) = ∑ i : Fin n, N ⟨k, hk⟩ i * ∑ j ∈ range n, M i j * x j := by
      have e1 : ∀ j : Fin n, ∑ i : Fin n, N ⟨k, hk⟩ i * M i j = if (⟨k, hk⟩ : Fin n) = j then 1 else 0 := fun j => by
        have := congrFun (congrFun hN ⟨k, hk⟩) j
        rwa [Matrix.mul_apply, Matrix.one_apply] at this
      simp only [← Fin.sum_univ_eq_sum_range (fun j => M _ j * x j), mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp only [← sum_mul, e1, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
      simp [x]
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2
      (e ▸ Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx i i.2)))
  rw [sum_congr rfl (g := fun j => (if j = i ∧ i < k then -A i k else 0) + if j = k then A i k else 0) fun j _ => ?_, sum_add_distrib]
  · by_cases q : i < k
    · simp [q, hi, hk]
    · simpa [q, hk] using c i (by omega) hi
  · simp only [x]
    by_cases q : j < k
    · rw [if_pos q, h.unit i hi j q, if_neg (show j ≠ k by omega)]
      by_cases e : i = j
      · subst e; simp [q]
      · simp [e, Ne.symm e]
    · rw [if_neg q, if_neg (show ¬ (j = i ∧ i < k) by omega)]; split_ifs <;> simp_all
theorem Part.step {u : R} (h : Part n k M A B) (hk : k ≤ r) (hr : r < n) (hu : A r k * u = 1) :
    Part n (k + 1) M (cleared k (brought k r u A) (brought k r u A)) (cleared k (brought k r u A) (brought k r u B)) := by
  have kn : k < n := by omega
  refine ⟨fun i hi j hj => ?_, fun I x hx => h.back I x fun i hi => ?_, fun i hi j hj => ?_⟩
  · simp only [cleared, brought, if_true]
    split_ifs
    · rw [← h.times r hr j hj, sum_mul]; exact sum_congr rfl fun _ _ => by ring
    · rw [← h.times r hr j hj, ← h.times _ (swap_lt kn hr hi) j hj, sum_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
  · have row : ∑ j ∈ range n, A r j * x j ∈ I := by
      have := I.mul_mem_left (A r k) (hx k kn)
      simp only [cleared, brought, if_true] at this
      rwa [sum_congr rfl (g := fun j => u * (A r j * x j)) fun _ _ => by ring, ← mul_sum, ← mul_assoc, hu, one_mul] at this
    by_cases e : i = r
    · exact e ▸ row
    have := hx (Equiv.swap k r i) (swap_lt kn hr hi)
    have d : Equiv.swap k r i ≠ k := fun q => e (by rw [← Equiv.swap_apply_self k r i, q, Equiv.swap_apply_left])
    simp only [cleared, brought, if_neg d, if_true, Equiv.swap_apply_self] at this
    rw [sum_congr rfl (g := fun j => A i j * x j - A i k * u * (A r j * x j)) fun _ _ => by ring, sum_sub_distrib, ← mul_sum] at this
    simpa using I.add_mem this (I.mul_mem_left (A i k * u) row)
  · simp only [cleared, brought, if_true]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with q | rfl
    · rw [h.unit r hr j q, if_neg (show r ≠ j by omega), h.unit _ (swap_lt kn hr hi) j q, Equiv.swap_apply_def]
      split_ifs <;> first | omega | simp
    · rw [hu]; split_ifs <;> simp
theorem Part.left (h : Part n n M A B) : sq n B * sq n M = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [sq]
  rw [Fin.sum_univ_eq_sum_range (fun l => B i l * M l j), h.times i i.2 j j.2, h.unit i i.2 j j.2]
  simp [Fin.ext_iff]
theorem Part.isUnit (h : Part n n M A B) : IsUnit (sq n M) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse h.left)
theorem Part.inv (h : Part n n M A B) : (sq n M)⁻¹ = sq n B := Matrix.inv_eq_left_inv h.left

/-! ## A square matrix in a list, row after row -/
theorem place_lt {i j : ℕ} (hi : i < n) (hj : j < n) : i * n + j < n * n :=
  calc i * n + j < (i + 1) * n := by rw [Nat.succ_mul]; omega
    _ ≤ n * n := Nat.mul_le_mul_right _ hi
theorem place_inj {i j i' j' : ℕ} (hj : j < n) (hj' : j' < n) (e : i * n + j = i' * n + j') : i = i' ∧ j = j' := by
  have h1 := congrArg (· / n) e
  have h2 := congrArg (· % n) e
  have : 0 < n := by omega
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h2
  subst h2
  exact ⟨Nat.eq_of_mul_eq_mul_right this (Nat.add_right_cancel e), rfl⟩
variable {T : Type} [Inhabited T] {V : T → R → Prop} {l : List T}
/-- The list holds the matrix A, with each entry read by V. -/
def Sq (V : T → R → Prop) (n : ℕ) (l : List T) (A : ℕ → ℕ → R) : Prop := l.length = n * n ∧ ∀ i < n, ∀ j < n, V l[i * n + j]! (A i j)
omit [CommRing R] in
theorem Sq.congr (h : Sq V n l A) (e : ∀ i < n, ∀ j < n, A i j = B i j) : Sq V n l B :=
  ⟨h.1, fun i hi j hj => e i hi j hj ▸ h.2 i hi j hj⟩
omit [CommRing R] in
theorem Sq.set (h : Sq V n l A) {i j p : ℕ} (hi : i < n) (hj : j < n) (hp : p = i * n + j) {a y} (ha : V a y) :
    Sq V n (l.set p a) fun i' j' => if i' = i ∧ j' = j then y else A i' j' := by
  subst hp
  refine ⟨by simp [h.1], fun i' hi' j' hj' => ?_⟩
  have hl := h.1 ▸ place_lt hi hj
  dsimp only
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using ha
  · have : i * n + j ≠ i' * n + j' := fun q => e ⟨(place_inj hj hj' q).1.symm, (place_inj hj hj' q).2.symm⟩
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne this] using h.2 i' hi' j' hj'

end Refine.LargeEngine.Proof.Gauss
