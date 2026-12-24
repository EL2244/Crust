import NistP.Arith.Link
import NistP.GoSmall.Asm.Spec
/-! # Elements as lists of limbs -/
namespace NistP.GoSmall.Asm
open Isa NistP.Arith

def ranges (first : Nat) (most : List Nat) : Ranges := most.zipIdx.map fun e => (first + e.2, ⟨0, e.1⟩)
def fe (first : Nat) (at' : Weights) : Fe := at'.zipIdx.map fun e => (first + e.2, 2 ^ e.1)

theorem dec_zero (w : W) : dec 0 w = w.toNat := by
  have := w.isLt
  unfold dec; omega

theorem int_eq {rs : Ranges} (h : ∀ e ∈ rs, e.2.lo = 0) (x : List W) {i} (hi : i < vbase) : rs.int x i = (x.getD i 0).toNat := by
  rw [Ranges.int_lt _ _ hi, show (rs.get i).lo = 0 from ?_, dec_zero]
  unfold Ranges.get
  cases e : rs.lookup i with
  | none => rfl
  | some r =>
    obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.1 e
    exact h (i, r) (by simp)

theorem val_eq {m : Nat} {rs : Ranges} (h : ∀ e ∈ rs, e.2.lo = 0) (p y q : List W) : ∀ (at' : Weights) (z : List W), y.length = at'.length →
    z.length + p.length + y.length ≤ vbase →
    ((Fe.val rs (z ++ p ++ y ++ q) (at'.zipIdx p.length |>.map fun e => (z.length + e.2, 2 ^ e.1)) : Int) : ZMod m) = value m at' y := by
  induction y generalizing p with
  | nil => intro a z l _; cases a <;> first | (simp [value, Fe.val]; done) | cases l
  | cons w y ih =>
    intro a z l b
    obtain _ | ⟨k, a⟩ := a
    · cases l
    have := ih (p ++ [w]) a z (by simpa using l) (by simp at b ⊢; omega)
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append, List.nil_append] at this b
    simp only [List.zipIdx_cons, List.map_cons, Fe.val, value, List.zip_cons_cons, List.sum_cons, List.append_assoc, List.cons_append]
    rw [int_eq h _ (by simp at b; omega), Int.cast_add, this]
    simp [value, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem get_ranges (first : Nat) (most : List Nat) (r : Ranges) (hr : ∀ e ∈ r, e.1 < first) {k} (h : k < most.length) (t : Ranges) :
    Ranges.get (r ++ ranges first most ++ t) (first + k) = ⟨0, most[k]⟩ := by
  unfold Ranges.get
  rw [List.lookup_eq_some_iff.2 ⟨r ++ (ranges first most).take k, (ranges first most).drop (k + 1) ++ t, ?_, ?_⟩]; · rfl
  · have : k < (ranges first most).length := by simpa [ranges]
    conv => lhs; rw [← List.take_append_drop k (ranges first most), List.drop_eq_getElem_cons this]
    simp [ranges]
  · intro e he
    rcases List.mem_append.1 he with he | he
    · have := hr e he; simp; omega
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      simp [ranges] at hi ⊢; omega

end NistP.GoSmall.Asm
