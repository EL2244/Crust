import NistP.Scalar.CombTerm
import NistP.Scalar.ExactSound

/-!
# Combs of any shape: every step comes down to sums over two sets of bit positions
-/
namespace NistP
open Sched

theorem placeSum_add {A B : ℕ} (h : A &&& B = 0) (sg : Bool) (x : ℕ) :
    placeSum sg x (A + B) = placeSum sg x A + placeSum sg x B := by
  cases sg
  · simp [placeSum, and_add x A B h]
  · simp [placeSum, sval_add h]

theorem placeSum_shiftLeft (sg : Bool) (x T j : ℕ) :
    placeSum sg x (T <<< j) = 2 ^ j * placeSum sg (x >>> j) T := by
  rw [Nat.shiftLeft_eq, mul_comm]
  cases sg
  · simp [placeSum, and_pow_mul]
  · simp [placeSum, sval_pow_mul]

@[simp] theorem placeSum_zero (sg : Bool) (x : ℕ) : placeSum sg x 0 = 0 := by
  cases sg <;> simp [placeSum]

theorem add_and_eq_zero {a b c : ℕ} (h : a &&& b = 0) (h₁ : a &&& c = 0) (h₂ : b &&& c = 0) :
    (a + b) &&& c = 0 := by
  rw [← or_eq_add_of_and_eq_zero h, Nat.and_or_distrib_right, h₁, h₂]; rfl

theorem nzMod_two_pow_mul {n : ℕ} (hn : n % 2 = 1) (j : ℕ) (a : ℤ) : NzMod n (2 ^ j * a) ↔ NzMod n a :=
  ⟨fun h hd => h (hd.mul_left _), fun h => h.two_pow_mul hn j⟩

namespace Comb
variable {n : ℕ} {sg : Bool} {x : ℕ}

/-- STATUS: The value of a well-formed comb, times two to the number of doublings still to come, is the sum over its
places plus its offsets. -/
theorem val_eq {c : Comb} (h : c.wf = true) :
    2 ^ c.column * c.val sg x = placeSum sg x c.places + c.offset := by
  induction c with
  | entry T j c => simp [val, column, places, offset, placeSum_shiftLeft, mul_add]
  | dbl a ih =>
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨j, hj⟩ : ∃ j, a.column = j + 1 := ⟨a.column - 1, by omega⟩
    have := ih h.1
    simp only [val, column, places, offset, hj, Nat.add_sub_cancel] at this ⊢
    linear_combination this
  | add a b iha ihb =>
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at h
    have h1 := iha h.1.1.1
    have h2 := ihb h.1.1.2
    simp only [val, column, places, offset, placeSum_add h.1.2, h.2] at h1 ⊢
    linear_combination h1 + h2
  | dblAdd a b _ iha ihb =>
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at h
    have h1 := iha h.1.1.1
    have h2 := ihb h.1.1.2
    simp only [val, column, places, offset, placeSum_add h.1.2, h.2] at h1 ⊢
    linear_combination h1 + h2
  | quadAdd a b iha ihb =>
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at h
    have h1 := iha h.1.1.1
    have h2 := ihb h.1.1.2
    simp only [val, column, places, offset, placeSum_add h.1.2, h.2] at h1 ⊢
    linear_combination h1 + h2
  | col r a b ihr iha ihb =>
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, d1⟩, d2⟩, d3⟩, c1⟩, c2⟩ := h
    have h0 := ihr w1
    have h1 := iha w2
    have h2 := ihb w3
    simp only [val, column, places, offset, placeSum_add (add_and_eq_zero d1 d2 d3), placeSum_add d1,
      c1, c2] at h0 h1 ⊢
    linear_combination h0 + h1 + h2

theorem nzMod_rel (hn : n % 2 = 1) {a b : Comb} (ha : a.wf = true) (hb : b.wf = true) (k : ℤ) (j : ℕ)
    {v : ℤ} (h : 2 ^ a.column * a.val sg x + k * (2 ^ b.column * b.val sg x) = 2 ^ j * v) :
    NzMod n ((rel a k b).val sg x) ↔ NzMod n v := by
  rw [← nzMod_two_pow_mul hn j v, ← h, val_eq ha, val_eq hb]
  simp only [rel, Rel.val]
  congr! 1; ring

theorem Ok.nzMod (hn : n % 2 = 1) {c : Comb} (h : c.Ok n sg x) : NzMod n (c.val sg x) := by
  induction c with
  | entry => exact h
  | dbl a ih => exact (ih h).two_mul hn
  | add => exact h.2.2.2.2.2
  | dblAdd _ _ o => cases o <;> exact h.2.2.2
  | quadAdd => exact h.2.2.2
  | col r a b =>
    have := h.2.2.2.2.2.2.2.2
    rwa [show r.val sg x + a.val sg x + (r.val sg x + b.val sg x) = (col r a b).val sg x by
      rw [val]; ring] at this

/-- STATUS: For odd `n`, a well-formed comb meets no exceptional step exactly if none of the listed
numbers is a multiple of `n`. -/
theorem ok_iff (hn : n % 2 = 1) {c : Comb} (h : c.wf = true) :
    c.Ok n sg x ↔ ∀ r ∈ c.rels, NzMod n (r.val sg x) := by
  induction c with
  | entry T j c =>
    simp only [Ok, rels, val, List.forall_mem_singleton, Rel.val, placeSum_shiftLeft]
    rw [← nzMod_two_pow_mul hn j]
    congr! 1; ring
  | dbl a ih =>
    simp only [wf, Bool.and_eq_true] at h
    exact ih h.1
  | add a b iha ihb =>
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨w1, w2⟩, -⟩, c⟩ := h
    simp only [Ok, rels, List.forall_mem_append, List.forall_mem_cons, ← iha w1, ← ihb w2, AddOkZ,
      nzMod_rel hn w1 w2 (-1) b.column (v := a.val sg x - b.val sg x) (by rw [c]; ring),
      nzMod_rel hn w1 w2 1 b.column (v := a.val sg x + b.val sg x) (by rw [c]; ring)]
    have := @Ok.nzMod n sg x hn
    simp only [List.not_mem_nil, false_imp_iff, implies_true]
    tauto
  | dblAdd a b o iha ihb =>
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨w1, w2⟩, -⟩, c⟩ := h
    have := @Ok.nzMod n sg x hn
    cases o <;>
    simp only [Ok, rels, List.forall_mem_append, List.forall_mem_cons, ← iha w1, ← ihb w2, AddOkZ,
      DblAddOkZ, if_true, if_false, Bool.false_eq_true,
      nzMod_rel hn w1 w2 (-2) (b.column + 1) (v := a.val sg x - b.val sg x) (by rw [c]; ring),
      nzMod_rel hn w1 w2 2 (b.column + 1) (v := a.val sg x + b.val sg x) (by rw [c]; ring),
      nzMod_rel hn w1 w2 1 b.column (v := 2 * a.val sg x + b.val sg x) (by rw [c]; ring),
      List.not_mem_nil, false_imp_iff, implies_true] <;> tauto
  | quadAdd a b iha ihb =>
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨w1, w2⟩, -⟩, c⟩ := h
    simp only [Ok, rels, List.forall_mem_append, List.forall_mem_cons, ← iha w1, ← ihb w2,
      nzMod_rel hn w1 w2 (-2) (b.column + 1) (v := 2 * a.val sg x - b.val sg x) (by rw [c]; ring),
      nzMod_rel hn w1 w2 1 b.column (v := 4 * a.val sg x + b.val sg x) (by rw [c]; ring),
      List.not_mem_nil, false_imp_iff, implies_true]
    tauto
  | col r a b ihr iha ihb =>
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, d1⟩, d2⟩, d3⟩, c1⟩, c2⟩ := h
    have last : NzMod n ((rel (add r a) 1 b).val sg x) ↔
        NzMod n (r.val sg x + a.val sg x + (r.val sg x + b.val sg x)) := by
      rw [← nzMod_two_pow_mul hn b.column (_ + _)]
      have h0 := val_eq (sg := sg) (x := x) w1
      have h1 := val_eq (sg := sg) (x := x) w2
      have h2 := val_eq (sg := sg) (x := x) w3
      rw [c1] at h0
      rw [c2] at h0 h1
      simp only [rel, Rel.val, places, offset, placeSum_add d1]
      congr! 1
      linear_combination -h0 - h1 - h2
    have := @Ok.nzMod n sg x hn
    simp only [Ok, rels, List.forall_mem_append, List.forall_mem_cons, ← ihr w1, ← iha w2, ← ihb w3,
      AddOkZ, last, add_sub_add_left_eq_sub,
      nzMod_rel hn w1 w2 (-2) r.column (v := r.val sg x - a.val sg x) (by rw [c1]; ring),
      nzMod_rel hn w1 w2 2 r.column (v := r.val sg x + a.val sg x) (by rw [c1]; ring),
      nzMod_rel hn w1 w3 (-2) r.column (v := r.val sg x - b.val sg x) (by rw [c1, c2]; ring),
      nzMod_rel hn w1 w3 2 r.column (v := r.val sg x + b.val sg x) (by rw [c1, c2]; ring),
      nzMod_rel hn w2 w3 (-1) a.column (v := a.val sg x - b.val sg x) (by rw [c2]; ring),
      List.not_mem_nil, false_imp_iff, implies_true]
    tauto

/-- The two sets of bit positions are disjoint, and the factor is `0`, `±1` or `±2`. -/
def Rel.Apart (r : Rel) : Prop := r.A &&& r.B = 0 ∧ r.k.natAbs ≤ 2

/-- STATUS: Each listed number is a sum over a set of bit positions plus `0`, `±1` or `±2` times a sum over a
disjoint set, plus a constant. -/
theorem rels_apart {c : Comb} (h : c.wf = true) :
    ∀ r ∈ c.rels, r.Apart ∧ r.A + r.B ≤ c.places := by
  induction c with
  | entry => simp [rels, Rel.Apart, places]
  | dbl a ih =>
    simp only [wf, Bool.and_eq_true] at h
    exact ih h.1
  | add a b iha ihb | quadAdd a b iha ihb =>
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at h
    simp only [rels, List.forall_mem_append, List.forall_mem_cons, places]
    exact ⟨⟨fun r hr => (iha h.1.1.1 r hr).imp_right (by omega),
      fun r hr => (ihb h.1.1.2 r hr).imp_right (by omega)⟩, by simp [Rel.Apart, rel, h.1.2]⟩
  | dblAdd a b o iha ihb =>
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at h
    simp only [rels, List.forall_mem_append, List.forall_mem_cons, places]
    exact ⟨⟨⟨fun r hr => (iha h.1.1.1 r hr).imp_right (by omega),
      fun r hr => (ihb h.1.1.2 r hr).imp_right (by omega)⟩, by simp [Rel.Apart, rel, h.1.2]⟩,
      by cases o <;> simp [Rel.Apart, rel, h.1.2]⟩
  | col r a b ihr iha ihb =>
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, d1⟩, d2⟩, d3⟩, -⟩, -⟩ := h
    simp only [rels, List.forall_mem_append, List.forall_mem_cons, places]
    refine ⟨⟨⟨fun r hr => (ihr w1 r hr).imp_right (by omega),
      fun r hr => (iha w2 r hr).imp_right (by omega)⟩, fun r hr => (ihb w3 r hr).imp_right (by omega)⟩, ?_⟩
    simp [Rel.Apart, rel, d1, d2, d3, places, add_and_eq_zero d1 d2 d3]

end Comb
end NistP
