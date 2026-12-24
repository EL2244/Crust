import Refine.RangeKeys.Proof.Lot
/-! # Helpers for echo.rs: lists of arrays and loops that append -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow

theorem arrays_get {n : Usize} (l : List (Std.Array U8 n)) (j : ℕ) (h : j < l.length) : (arrays l)[j]! = bytes (l[j]!).val := by
  simp [arrays, h]
@[simp] theorem arrays_length {n : Usize} (l : List (Std.Array U8 n)) : (arrays l).length = l.length := by simp [arrays]
theorem foldl_append_range' {α : Type} (f : ℕ → List α) (a m : ℕ) (init : List α) :
    (List.range' a m).foldl (fun acc j => acc ++ f j) init = init ++ (List.range' a m).flatMap f := by
  induction m generalizing a init with
  | zero => simp
  | succ m ih => rw [List.range'_succ, List.foldl_cons, ih, List.flatMap_cons, List.append_assoc]
theorem foldl_append_range {α : Type} (f : ℕ → List α) (m : ℕ) :
    (List.range' 0 m).foldl (fun acc j => acc ++ f j) [] = (List.range m).flatMap f := by
  rw [foldl_append_range', List.nil_append, List.range_eq_range']
theorem u8_cast_val (x : Usize) (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]; exact Nat.mod_eq_of_lt h

theorem foldl_count (p : ℕ → Prop) [DecidablePred p] (a m : ℕ) :
    (List.range' 0 m).foldl (fun acc j => acc + if p j then 1 else 0) a = a + ((Finset.range m).filter p).card := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [List.range'_concat, List.foldl_concat, ih, Finset.range_add_one, Finset.filter_insert]
    split <;> simp_all [Finset.card_insert_of_notMem]; omega
@[simp] theorem byte_zero : byte 0#u8 = 0 := rfl

theorem map_range_get {α β : Type} [Inhabited α] (l : List α) (f : α → β) :
    (List.range l.length).map (fun j => f l[j]!) = l.map f :=
  List.ext_getElem (by simp) fun i h1 _ => by
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, getElem!_pos l i h1]
theorem flatMap_range_get {α β : Type} [Inhabited α] (l : List α) (f : α → List β) :
    (List.range l.length).flatMap (fun j => f l[j]!) = l.flatMap f := by
  show ((List.range l.length).map (fun j => f l[j]!)).flatten = (l.map f).flatten
  rw [map_range_get]
theorem foldl_snoc_range' {α : Type} (f : ℕ → α) (a m : ℕ) (init : List α) :
    (List.range' a m).foldl (fun acc j => acc ++ [f j]) init = init ++ (List.range' a m).map f := by
  induction m generalizing a init with
  | zero => simp
  | succ m ih => rw [List.range'_succ, List.foldl_cons, ih]; simp
theorem foldl_snoc_range {α : Type} (f : ℕ → α) (m : ℕ) (init : List α) :
    (List.range' 0 m).foldl (fun acc j => acc ++ [f j]) init = init ++ (List.range m).map f := by
  rw [foldl_snoc_range', List.range_eq_range']

end Refine.RangeKeys
