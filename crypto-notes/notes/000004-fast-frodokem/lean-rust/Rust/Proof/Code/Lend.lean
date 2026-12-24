import Rust.Proof.Steps

/-! A part of a slice that two splits lend out and give back. -/

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

theorem window_val {T : Type} {a s o s1 x : Aeneas.Std.Slice T} {i k : Nat}
    {b b1 : Aeneas.Std.Slice T × Aeneas.Std.Slice T → Aeneas.Std.Slice T} (h : i + k ≤ a.length)
    (p2 : s.val = a.val.take i) (p3 : o.val = a.val.drop i)
    (p4 : ∀ u v : Aeneas.Std.Slice T, u.length = i → v.length = a.length - i →
      (b (u, v)).val = u.val ++ v.val ∧ (b (u, v)).length = a.length)
    (q3 : s1.val = o.val.drop k)
    (q4 : ∀ u v : Aeneas.Std.Slice T, u.length = k → v.length = o.length - k →
      (b1 (u, v)).val = u.val ++ v.val ∧ (b1 (u, v)).length = o.length)
    (hx : x.length = k) :
    (b (s, b1 (x, s1))).val = a.val.take i ++ (x.val ++ a.val.drop (i + k)) := by
  simp only [Slice.length] at *
  have ⟨e1, l1⟩ := q4 x s1 hx (by rw [q3, List.length_drop])
  have ⟨e2, _⟩ := p4 s (b1 (x, s1)) (by rw [p2, List.length_take]; omega) (by rw [l1, p3, List.length_drop])
  rw [e2, e1, p2, q3, p3, List.drop_drop]

variable [Unspecified]

theorem window8 {a x w : List U8} {i k : Nat} (h : i + k ≤ a.length) (hx : x.length = k)
    (hw : w = a.take i ++ (x ++ a.drop (i + k))) :
    w.length = a.length ∧
    by8 w = Seq.add (Seq.add (Seq.take (by8 a) i) (by8 x)) (Seq.skip (by8 a) (i + k : Nat)) ∧
    (∀ t : Int, 0 ≤ t ∧ t < i → Seq.index (by8 w) t = Seq.index (by8 a) t) ∧
    (∀ t : Int, 0 ≤ t ∧ t < k → Seq.index (by8 w) (i + t) = Seq.index (by8 x) t) ∧
    (∀ t : Int, (i + k : Nat) ≤ t ∧ t < a.length → Seq.index (by8 w) t = Seq.index (by8 a) t) := by
  have e : by8 w = Seq.add (Seq.add (Seq.take (by8 a) i) (by8 x)) (Seq.skip (by8 a) (i + k : Nat)) := by
    rw [hw, ← List.append_assoc, by8_append, by8_append, by8_take _ (by omega), by8_drop _ h]
  refine ⟨by rw [hw]; simp; omega, e, ?_, ?_, ?_⟩ <;> rw [e] <;> intro t ht <;> grind

theorem part8 {a o x : List U8} {i k : Nat} (h : i + k ≤ a.length) (ho : o = a.drop i) (hx : x = o.take k) :
    x.length = k ∧ ∀ t : Int, 0 ≤ t ∧ t < k → Seq.index (by8 x) t = Seq.index (by8 a) (i + t) := by
  refine ⟨by rw [hx, ho]; simp; omega, fun t ht => ?_⟩
  rw [hx, ho, by8_take _ (by simp; omega), by8_drop _ (by omega)]
  grind

theorem window64 {a x w : List U64} {i k : Nat} (h : i + k ≤ a.length) (hx : x.length = k)
    (hw : w = a.take i ++ (x ++ a.drop (i + k))) :
    w.length = a.length ∧
    by64 w = Seq.add (Seq.add (Seq.take (by64 a) i) (by64 x)) (Seq.skip (by64 a) (i + k : Nat)) ∧
    (∀ t : Int, 0 ≤ t ∧ t < i → Seq.index (by64 w) t = Seq.index (by64 a) t) ∧
    (∀ t : Int, 0 ≤ t ∧ t < k → Seq.index (by64 w) (i + t) = Seq.index (by64 x) t) ∧
    (∀ t : Int, (i + k : Nat) ≤ t ∧ t < a.length → Seq.index (by64 w) t = Seq.index (by64 a) t) := by
  have e : by64 w = Seq.add (Seq.add (Seq.take (by64 a) i) (by64 x)) (Seq.skip (by64 a) (i + k : Nat)) := by
    rw [hw, ← List.append_assoc, by64_append, by64_append, by64_take _ (by omega), by64_drop _ h]
  refine ⟨by rw [hw]; simp; omega, e, ?_, ?_, ?_⟩ <;> rw [e] <;> intro t ht <;> grind

theorem part64 {a o x : List U64} {i k : Nat} (h : i + k ≤ a.length) (ho : o = a.drop i) (hx : x = o.take k) :
    x.length = k ∧ ∀ t : Int, 0 ≤ t ∧ t < k → Seq.index (by64 x) t = Seq.index (by64 a) (i + t) := by
  refine ⟨by rw [hx, ho]; simp; omega, fun t ht => ?_⟩
  rw [hx, ho, by64_take _ (by simp; omega), by64_drop _ (by omega)]
  grind

end FrodoAsm.Verus.Kem
