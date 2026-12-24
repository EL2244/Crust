import Refine.Freshet.Proof.Base
/-! # Blocks of equal length, and packed values -/
noncomputable section
namespace Refine.Freshet.Dealt
open Common Rust Classical
open Refine.Nilas (field)
open Refine.RangeKeys.Spec (Vals cut pack unpack packedLen)

theorem flat_length {α β : Type} (l : List α) (f : α → List β) {m : ℕ} (h : ∀ a ∈ l, (f a).length = m) :
    (l.flatMap f).length = m * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb),
      List.length_cons, Nat.mul_succ, Nat.add_comm]
/-- Block j stands after j blocks. -/
theorem drop_flat {β : Type} {n m j : ℕ} (f : ℕ → List β) (h : ∀ a < n, (f a).length = m) (hj : j < n) (y : List β) :
    ∃ z, ((List.range n).flatMap f ++ y).drop (m * j) = f j ++ z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [Nat.add_assoc, List.range_add, List.flatMap_append, List.append_assoc, List.drop_left' (by
    rw [flat_length _ _ fun a ha => h a (by have := List.mem_range.1 ha; omega), List.length_range]),
    List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.append_assoc]
  exact ⟨_, rfl⟩
theorem cut_flat {β : Type} {n m j : ℕ} (f : ℕ → List β) (h : ∀ a < n, (f a).length = m) (hj : j < n) :
    cut ((List.range n).flatMap f) (m * j) m = f j := by
  obtain ⟨z, e⟩ := drop_flat f h hj []
  rw [List.append_nil] at e
  rw [cut, e, List.take_left' (h j hj)]
theorem get_flat {β : Type} [Inhabited β] {n m j i : ℕ} (f : ℕ → List β) (h : ∀ a < n, (f a).length = m) (hj : j < n) (hi : i < m) :
    ((List.range n).flatMap f)[m * j + i]! = (f j)[i]! := by
  rw [← Refine.RangeKeys.cut_get _ _ m _ hi, cut_flat f h hj]
/-- A part of a string, found after a known place. -/
theorem cut_of_drop {β : Type} {x u v w : List β} {a b n : ℕ} (e : x.drop a = u ++ v ++ w) (hu : u.length = b) (hv : v.length = n) :
    cut x (a + b) n = v := by
  rw [cut, ← List.drop_drop, e, List.append_assoc, List.drop_left' hu, List.take_left' hv]

theorem number_drop (x : Bytes) (c : ℕ) : number (x.drop c) = number x / 256 ^ c := by
  induction c generalizing x with
  | zero => simp
  | succ c ih =>
    cases x with
    | nil => simp [number]
    | cons a x =>
      have := a.isLt
      rw [List.drop_succ_cons, ih, number_cons, pow_succ', ← Nat.div_div_eq_div_mul,
        show (a.val + 256 * number x) / 256 = number x by omega]
theorem field_drop (x : Bytes) (m i : ℕ) : field 23 (x.drop (23 * m)) i = field 23 x (8 * m + i) := by
  rw [field, field, number_drop, Nat.div_div_eq_div_mul, show 256 = 2 ^ 8 by norm_num, ← pow_mul, ← pow_add]
  congr 3; ring
/-- Reading undoes packing, whatever follows. -/
theorem field_pack (v : Vals) (y : Bytes) {i : ℕ} (hi : i < v.length) : (field 23 (pack v ++ y) i : Fq) = v[i]! := by
  have l := Refine.RangeKeys.pack_length v
  have e := Refine.RangeKeys.unpack_pack v
  rw [← Refine.RangeKeys.field_of_take _ (packedLen v.length) i (8 * packedLen v.length - 23 * i)
    (by unfold packedLen; omega) (by unfold packedLen; omega) (by rw [List.length_append, l]; omega), List.take_left' l]
  unfold unpack at e
  split_ifs at e
  conv_rhs => rw [← Except.ok.inj e, Refine.RangeKeys.range_map_get _ hi]
  rfl

end Refine.Freshet.Dealt
