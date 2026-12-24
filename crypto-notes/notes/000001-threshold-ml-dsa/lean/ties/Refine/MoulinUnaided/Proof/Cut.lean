import Refine.MoulinUnaided.Proof.Bytes
/-! # Pieces of bytes -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin Classical

@[simp] theorem len_nil : len [] = 0 := rfl
@[simp] theorem len_cons (f fs) : len (f :: fs) = f.len + len fs := by simp [len]
@[simp] theorem len_append (a b) : len (a ++ b) = len a + len b := by simp [len]
theorem len_flatMap {α} (l : List α) (g : α → List Form) : len (l.flatMap g) = (l.map fun x => len (g x)).sum := by
  induction l <;> simp_all
@[simp] theorem len_bytes (n) : (Form.bytes n).len = n := by simp [Form.len, Form.bytes]; omega
@[simp] theorem len_replicate (n fs) : len (List.replicate n fs).flatten = n * len fs := by
  induction n <;> simp_all [List.replicate_succ, add_mul, add_comm]
@[simp] theorem length_cut : ∀ ns (y : Bytes), (cut ns y).length = ns.length
  | [], _ => rfl
  | _ :: ns, _ => congrArg (· + 1) (length_cut ns _)
theorem cut_getD : ∀ (ns : List ℕ) (y : Bytes) (i : ℕ), (cut ns y).getD i [] = (y.drop (ns.take i).sum).take (ns.getD i 0)
  | [], _, _ => by simp [cut]
  | _ :: _, _, 0 => by simp [cut]
  | n :: ns, y, i + 1 => by simp only [cut, List.getD_cons_succ, cut_getD ns, List.take_succ_cons, List.sum_cons, List.drop_drop]
theorem flatten_cut : ∀ (ns : List ℕ) (y : Bytes), (cut ns y).flatten = y.take ns.sum
  | [], _ => by simp [cut]
  | n :: ns, y => by simp [cut, flatten_cut ns, List.take_add]
theorem cut_flatten : ∀ (l : List Bytes) (z : Bytes), cut (l.map List.length) (l.flatten ++ z) = l
  | [], _ => rfl
  | x :: l, z => by simp [cut, cut_flatten l]
theorem cut_take : ∀ (ns : List ℕ) (y : Bytes) {c}, ns.sum ≤ c → cut ns (y.take c) = cut ns y
  | [], _, _, _ => rfl
  | n :: ns, y, c, h => by
    simp only [List.sum_cons] at h
    simp only [cut, List.take_take, min_eq_left (show n ≤ c by omega), List.drop_take, cut_take ns _ (show ns.sum ≤ c - n by omega)]
theorem sum_take_succ (ns : List ℕ) (i : ℕ) : (ns.take (i + 1)).sum = (ns.take i).sum + ns.getD i 0 := by
  induction ns generalizing i with
  | nil => simp
  | cons n ns ih => cases i with
    | zero => simp
    | succ i => simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ, ih]; omega
theorem sum_take_le (ns : List ℕ) (i : ℕ) : (ns.take i).sum ≤ ns.sum := by
  conv_rhs => rw [← List.take_append_drop i ns, List.sum_append]
  omega
theorem Form.Holds.length {f : Form} {y} (h : f.Holds y) : y.length = f.len := by rw [h.1]; simp [Form.len, Form.read]
theorem fits_cons {f fs y} : Fits (f :: fs) y ↔ f.Holds (y.take f.len) ∧ Fits fs (y.drop f.len) := by
  simp only [Fits, List.map_cons, cut, List.forall₂_cons, len_cons, List.length_drop]
  refine ⟨fun ⟨a, b, c⟩ => ⟨b, by omega, c⟩, fun ⟨b, a, c⟩ => ⟨?_, b, c⟩⟩
  have := b.length; rw [List.length_take] at this; omega
theorem fits_append : ∀ {a b : List Form} {y}, Fits (a ++ b) y ↔ Fits a (y.take (len a)) ∧ Fits b (y.drop (len a))
  | [], _, _ => by simp [Fits, cut]
  | f :: a, b, y => by
    rw [List.cons_append, fits_cons, fits_cons, fits_append, len_cons, List.take_take, min_eq_left (Nat.le_add_right ..),
      List.drop_take, Nat.add_sub_cancel_left, List.drop_drop, and_assoc]
/-- Piece i of bytes that fit forms in groups fits group i. -/
theorem fits_piece {α} (g : α → List Form) : ∀ (l : List α) {y}, Fits (l.flatMap g) y → ∀ i (h : i < l.length),
    Fits (g l[i]) ((cut (l.map fun x => len (g x)) y).getD i [])
  | x :: l, y, h, 0, _ => (fits_append.1 h).1
  | x :: l, y, h, i + 1, hi => fits_piece g l (fits_append.1 h).2 i (by simpa using hi)
end Refine.MoulinUnaided.Wire
