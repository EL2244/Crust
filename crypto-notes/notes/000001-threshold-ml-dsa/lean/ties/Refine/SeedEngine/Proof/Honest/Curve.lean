import Refine.SeedEngine.Statement.Honest
import Refine.SeedEngine.Proof.Plan.Fields
import Refine.SeedEngine.Proof.Terms.Math
import Refine.SeedEngine.Proof.Bundle.Weights
import SeedEngine.Proof.SharingTools
/-! # Values on polynomials -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Polynomial Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof

namespace OnCurve
variable {R : Type} [CommRing R] {x : ℕ → R} {a : R} {S S' d d' : ℕ} {y y' : ℕ → R} {v v' : R}
theorem congr (h : OnCurve x a S d y v) (hy : ∀ j ∈ members S, y j = y' j) (hv : v = v') : OnCurve x a S d y' v' := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1, h2.trans hv, fun j hj => (h3 j hj).trans (hy j hj)⟩
theorem mono (h : OnCurve x a S d y v) (hd : d ≤ d') : OnCurve x a S d' y v := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1.trans hd, h2, h3⟩
theorem subset (h : OnCurve x a S d y v) (hS : members S' ⊆ members S) : OnCurve x a S' d y v := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1, h2, fun j hj => h3 j (hS hj)⟩
theorem const (x : ℕ → R) (a : R) (S d : ℕ) (c : R) : OnCurve x a S d (fun _ => c) c :=
  ⟨C c, by simp, by simp, fun _ _ => by simp⟩
theorem zero (x : ℕ → R) (a : R) (S d : ℕ) : OnCurve x a S d (fun _ => 0) 0 := const x a S d 0
theorem add (h : OnCurve x a S d y v) (h' : OnCurve x a S d y' v') : OnCurve x a S d (fun j => y j + y' j) (v + v') := by
  obtain ⟨g, h1, h2, h3⟩ := h
  obtain ⟨g', h1', h2', h3'⟩ := h'
  exact ⟨g + g', natDegree_add_le_of_degree_le h1 h1', by rw [eval_add, h2, h2'], fun j hj => by rw [eval_add, h3 j hj, h3' j hj]⟩
theorem neg (h : OnCurve x a S d y v) : OnCurve x a S d (fun j => -y j) (-v) := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨-g, by simpa using h1, by rw [eval_neg, h2], fun j hj => by rw [eval_neg, h3 j hj]⟩
theorem sub (h : OnCurve x a S d y v) (h' : OnCurve x a S d y' v') : OnCurve x a S d (fun j => y j - y' j) (v - v') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem mul (h : OnCurve x a S d y v) (h' : OnCurve x a S d' y' v') : OnCurve x a S (d + d') (fun j => y j * y' j) (v * v') := by
  obtain ⟨g, h1, h2, h3⟩ := h
  obtain ⟨g', h1', h2', h3'⟩ := h'
  exact ⟨g * g', natDegree_mul_le.trans (Nat.add_le_add h1 h1'), by rw [eval_mul, h2, h2'], fun j hj => by rw [eval_mul, h3 j hj, h3' j hj]⟩
theorem mul_left (h : OnCurve x a S d y v) (c : R) : OnCurve x a S d (fun j => c * y j) (c * v) := by
  simpa using (const x a S 0 c).mul h
theorem mul_right (h : OnCurve x a S d y v) (c : R) : OnCurve x a S d (fun j => y j * c) (v * c) := by
  simpa using h.mul (const x a S 0 c)
theorem sum {ι : Type} (s : Finset ι) {f : ι → ℕ → R} {e : ι → R} (h : ∀ i ∈ s, OnCurve x a S d (f i) (e i)) :
    OnCurve x a S d (fun j => ∑ i ∈ s, f i j) (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero x a S d
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun k hk => h k (by simp [hk]))
theorem list_sum {ι : Type} (l : List ι) {f : ι → ℕ → R} {e : ι → R} (h : ∀ i ∈ l, OnCurve x a S d (f i) (e i)) :
    OnCurve x a S d (fun j => (l.map (f · j)).sum) (l.map e).sum := by
  induction l with
  | nil => simpa using zero x a S d
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (by simp)).add (ih fun k hk => h k (by simp [hk]))
/-- A ring map carries a sharing along. -/
theorem map {R' : Type} [CommRing R'] (φ : R →+* R') (h : OnCurve x a S d y v) :
    OnCurve (fun j => φ (x j)) (φ a) S d (fun j => φ (y j)) (φ v) := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g.map φ, natDegree_map_le.trans h1, by rw [eval_map_apply, h2], fun j hj => by rw [eval_map_apply, h3 j hj]⟩
/-- Interpolation over S gives the value. -/
theorem interp (h : OnCurve x a S d y v) (hx : ∀ i ∈ members S, ∀ j ∈ members S, i ≠ j → IsUnit (x i - x j)) (hd : d < (members S).card) :
    ∑ j ∈ members S, weight x a S j * y j = v := by
  obtain ⟨g, h1, h2, h3⟩ := h
  rw [← h2, SeedEngine.Interp.eval_eq x (members S) hx g (h1.trans_lt hd) a]
  exact Finset.sum_congr rfl fun j hj => by rw [h3 j hj, weight]
end OnCurve

/-! ## Points and slots of valid terms -/
section Apart
variable {t : keys.Terms} (h : Valid t) {i j s s' : ℕ}
include h
theorem apartE (hi : i < t.n.val) (hj : j < t.n.val) (ne : i ≠ j) : IsUnit (pointE (degreeOf t) i - pointE (degreeOf t) j) := by
  obtain ⟨⟨π, -, e, -⟩, -⟩ := slotsJoined_holds t h
  have := π.apart ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using ne)
  rwa [e, e] at this
theorem apartQ (hi : i < t.n.val) (hj : j < t.n.val) (ne : i ≠ j) : IsUnit (pointQ i - pointQ j) := by
  obtain ⟨-, ⟨π, -, e, -⟩, -⟩ := slotsJoined_holds t h
  have := π.apart ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using ne)
  rwa [e, e] at this
theorem slotE_apart (hs : s < t.slots.val) (hj : j < t.n.val) : IsUnit (slotE t s - pointE (degreeOf t) j) := by
  obtain ⟨⟨π, S, e, e'⟩, -⟩ := slotsJoined_holds t h
  have := S.slot ⟨s, hs⟩ ⟨j, hj⟩
  rwa [e, e'] at this
theorem slotQ_apart (hs : s < t.slots.val) (hj : j < t.n.val) : IsUnit (slotQ s - pointQ j) := by
  obtain ⟨-, ⟨π, S, e, e'⟩, -⟩ := slotsJoined_holds t h
  have := S.slot ⟨s, hs⟩ ⟨j, hj⟩
  rwa [e, e'] at this
theorem slotsE_apart (hs : s < t.slots.val) (hs' : s' < t.slots.val) (ne : s ≠ s') : IsUnit (slotE t s - slotE t s') := by
  obtain ⟨⟨π, S, e, e'⟩, -⟩ := slotsJoined_holds t h
  have := S.apart ⟨s, hs⟩ ⟨s', hs'⟩ (by simpa using ne)
  rwa [e', e'] at this
theorem slotsQ_apart (hs : s < t.slots.val) (hs' : s' < t.slots.val) (ne : s ≠ s') : IsUnit (slotQ s - slotQ s') := by
  obtain ⟨-, ⟨π, S, e, e'⟩, -⟩ := slotsJoined_holds t h
  have := S.apart ⟨s, hs⟩ ⟨s', hs'⟩ (by simpa using ne)
  rwa [e', e'] at this
end Apart
/-- The map inF as a ring map. -/
def toF : Fq →+* F := AdjoinRoot.of _
theorem toF_eq (a : Fq) : toF a = inF a := rfl
theorem apartF {t : keys.Terms} (h : Valid t) {i j : ℕ} (hi : i < t.n.val) (hj : j < t.n.val) (ne : i ≠ j) :
    IsUnit (inF (pointQ i) - inF (pointQ j)) := by
  simpa only [map_sub, toF_eq] using (apartQ h hi hj ne).map toF
theorem lt_of_member {S n j : ℕ} (hS : S < 2 ^ n) (hj : j ∈ members S) : j < n := by
  by_contra c
  have := Nat.testBit_lt_two_pow (hS.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))
  simp [members, this] at hj

end Refine.SeedEngine.Batch
