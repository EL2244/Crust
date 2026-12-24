import Refine.Freshet.Proof.Table
/-! # Terms read back from their bytes -/
noncomputable section
namespace Refine.Freshet
open Common Rust Spec Classical
open Refine.RangeKeys.Spec (cut)
variable {s : Setting}

theorem cut_at {α : Type} (p x r : List α) {a n : ℕ} (ha : p.length = a) (hn : x.length = n) : cut (p ++ (x ++ r)) a n = x := by
  rw [cut, List.drop_left' ha, List.take_left' hn]
theorem numberAt_be (p r : Bytes) {a n k : ℕ} (ha : p.length = a) (h : k < 256 ^ n) : numberAt (p ++ (be n k ++ r)) a n = k := by
  rw [numberAt, cut_at p _ r ha (be_length n k), be, List.reverse_reverse, number_le, Nat.mod_eq_of_lt h]
theorem terms_length (τ : Terms) : τ.bytes.length = 15 + τ.note.length + τ.keys.length := by
  simp only [Terms.bytes, List.length_append, le_length, be_length]; omega
theorem readTerms_bytes {τ : Terms} (h : τ.Ok s) (hs : s.Ok) (p r : Bytes) :
    readTerms s (p ++ τ.bytes ++ r) p.length = .ok (τ, p.length + τ.bytes.length) := by
  obtain ⟨z1, z2, z3, z4, -⟩ := h.sizes hs
  obtain ⟨n1, n2, kc, kl⟩ := h
  have f64 : τ.first < 256 ^ 8 := by
    by_contra c
    rw [keyCount, if_pos (by omega)] at kc; cases kc
  have len := terms_length τ
  obtain ⟨note, first, views, span, keys⟩ := τ
  dsimp only at *
  set x := p ++ Terms.bytes ⟨note, first, views, span, keys⟩ ++ r with hx
  have one : le 1 note.length = [Fin.ofNat 256 note.length] := by simp [le]
  have e0 : x = p ++ (Fin.ofNat 256 note.length :: (note ++ (be 8 first ++ (be 4 views ++ (be 2 span ++ (keys ++ r)))))) := by
    simp only [hx, Terms.bytes, one, List.append_assoc, List.cons_append, List.nil_append]
  have g0 : x[p.length]! = Fin.ofNat 256 note.length := by rw [e0]; simp
  have v0 : x[p.length]!.val = note.length := by rw [g0]; exact Nat.mod_eq_of_lt (by omega)
  have lx : x.length = p.length + (15 + note.length + keys.length) + r.length := by rw [hx, List.length_append, List.length_append, len]
  let c := p ++ [Fin.ofNat 256 note.length]
  have lc : c.length = p.length + 1 := by simp [c]
  have e1 : x = c ++ (note ++ (be 8 first ++ (be 4 views ++ (be 2 span ++ (keys ++ r))))) := by rw [e0]; simp [c]
  have a1 : cut x (p.length + 1) note.length = note := by rw [e1]; exact cut_at _ _ _ lc rfl
  have a2 : numberAt x (p.length + 1 + note.length) 8 = first := by
    rw [e1, ← List.append_assoc]; exact numberAt_be _ _ (by simp [lc]) f64
  have a3 : numberAt x (p.length + 1 + note.length + 8) 4 = views := by
    rw [e1, ← List.append_assoc, ← List.append_assoc]; exact numberAt_be _ _ (by simp [lc]; omega) (by omega)
  have a4 : numberAt x (p.length + 1 + note.length + 12) 2 = span := by
    rw [e1, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]; exact numberAt_be _ _ (by simp [lc]; omega) (by omega)
  have a5 : cut x (p.length + 1 + note.length + 14) keys.length = keys := by
    rw [e1, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact cut_at _ _ _ (by simp [lc]; omega) rfl
  have ne : x[p.length]! ≠ 0 := fun z => by rw [z] at v0; exact absurd (show note.length = 0 from v0.symm) (by omega)
  rw [readTerms]
  dsimp only
  rw [v0, if_neg (by omega), a1, a2, a3, a4, kc]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [← kl, if_neg (by omega), a5, len]
  congr 2; omega

end Refine.Freshet
