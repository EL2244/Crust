import Refine.RangeKeys.Statement.Holds
import Refine.Mldsa.Proof.Scalar
import Rust.Std.Spec
/-! # Values, strings and slices -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical

instance prime : Fact q.Prime := ⟨by norm_num [q]⟩
theorem q_val : q = 8380417 := rfl
@[simp] theorem fq_length (l : List U32) : (fq l).length = l.length := by simp [fq]
@[simp] theorem fq_nil : fq [] = [] := rfl
@[simp] theorem fq_cons (x : U32) (l : List U32) : fq (x :: l) = (x.val : Fq) :: fq l := rfl
@[simp] theorem fq_append (a b : List U32) : fq (a ++ b) = fq a ++ fq b := by simp [fq]
theorem fq_take (n : ℕ) (l : List U32) : fq (l.take n) = (fq l).take n := by simp [fq, List.map_take]
theorem fq_drop (n : ℕ) (l : List U32) : fq (l.drop n) = (fq l).drop n := by simp [fq, List.map_drop]
theorem fq_cut (l : List U32) (a n : ℕ) : fq (cut l a n) = cut (fq l) a n := by simp [cut, fq_take, fq_drop]
theorem fq_get (l : List U32) (i : ℕ) : (fq l)[i]! = ((l[i]!).val : Fq) := by
  by_cases h : i < l.length
  · simp [fq, h]
  · simp [fq, h]; rfl
theorem bytes_cut (l : List U8) (a n : ℕ) : bytes (cut l a n) = cut (bytes l) a n := by simp [cut, bytes_take, bytes_drop]
theorem bytes_get (l : List U8) (i : ℕ) : (bytes l)[i]! = byte l[i]! := by
  by_cases h : i < l.length
  · simp [bytes, h]
  · simp [bytes, h]; rfl
theorem nats_get {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) : (nats l)[i]! = (l[i]!).val := by
  by_cases h : i < l.length
  · simp [nats, h]
  · simp [nats, h]
@[simp] theorem cut_length {α : Type} (l : List α) (a n : ℕ) : (cut l a n).length = min n (l.length - a) := by simp [cut]
theorem slice_eq_cut {α : Type} (l : List α) (a b : ℕ) : l.slice a b = cut l a (b - a) := rfl
@[simp] theorem Red.nil : Red [] := by simp [Red]
theorem Red.append {a b : List U32} (ha : Red a) (hb : Red b) : Red (a ++ b) := fun x h =>
  (List.mem_append.1 h).elim (ha x) (hb x)
theorem Red.take {l : List U32} (h : Red l) (n : ℕ) : Red (l.take n) := fun x hx => h x (List.mem_of_mem_take hx)
theorem Red.drop {l : List U32} (h : Red l) (n : ℕ) : Red (l.drop n) := fun x hx => h x (List.mem_of_mem_drop hx)
theorem Red.cut {l : List U32} (h : Red l) (a n : ℕ) : Red (cut l a n) := (h.drop a).take n
theorem Red.get {l : List U32} (h : Red l) (i : ℕ) : (l[i]!).val < q := by
  by_cases c : i < l.length
  · simpa [c] using h _ (List.getElem_mem c)
  · simp only [getElem!_neg l i c]; decide
theorem Red.set {l : List U32} (h : Red l) (i : ℕ) {x : U32} (hx : x.val < q) : Red (l.set i x) := fun y hy =>
  (List.mem_or_eq_of_mem_set hy).elim (h y) (· ▸ hx)
theorem val_cast {x : ℕ} (h : x < q) : (x : Fq).val = x := ZMod.val_cast_of_lt h
theorem cast_inj {x y : ℕ} (hx : x < q) (hy : y < q) : (x : Fq) = y ↔ x = y :=
  ⟨fun e => by rw [← val_cast hx, e, val_cast hy], fun e => e ▸ rfl⟩
theorem fq_inj {a b : List U32} (ha : Red a) (hb : Red b) : fq a = fq b ↔ a = b := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih => cases b with
    | nil => simp at e
    | cons y b =>
      simp only [fq_cons, List.cons.injEq] at e
      rw [UScalar.eq_of_val_eq ((cast_inj (ha x (by simp)) (hb y (by simp))).1 e.1),
        ih (fun z h => ha z (by simp [h])) (fun z h => hb z (by simp [h])) e.2]
theorem fq_eq_points (l : List U32) : fq l = points (nats l) := by simp [fq, points, nats]
theorem nilas_le (k n : ℕ) : Nilas.le k n = le k n := by
  apply List.ext_getElem <;> simp [Nilas.le, le]

end Refine.RangeKeys
