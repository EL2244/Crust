import Refine.LargeEngine.Proof.Keys.Stored
/-! # The string whose digest a run keeps of its keys -/
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Rust large_engine Refine.SeedEngine Refine.SeedEngine.Proof Proof.Pairs Calls

theorem kept_holds : Kept := fun k k' h h' e => by
  have s := h.terms.small; have s' := h'.terms.small; have m := h.me; have m' := h'.me
  have b := h.terms.apart.2; have b' := h'.terms.apart.2
  have byte {x y : ℕ} (hx : x < 256) (hy : y < 256) (e : le 1 x = le 1 y) : x = y := by
    rw [le_byte hx, le_byte hy] at e; simpa using e
  have l := congrArg List.length e
  simp only [keptKeys, termBytes, List.append_assoc] at e l
  obtain ⟨e1, e⟩ := List.append_inj e (by simp)
  obtain ⟨e2, e⟩ := List.append_inj e (by simp)
  obtain ⟨e3, e⟩ := List.append_inj e (by simp)
  have n := byte (by omega) (by omega) e1
  have f := byte (by omega) (by omega) e2
  have o := byte (by omega) (by omega) e3
  have len (t : points.Terms) : ((List.range (min t.n.val 256)).flatMap fun j => le 1 (numberAt t j)).length = min t.n.val 256 := by
    rw [flat_length (n := 1) fun _ _ => by simp]; simp
  simp only [List.length_append, le_length, keys_length, bytes_length, Array.property, h.pairs, h'.pairs, n] at l
  by_cases w : Whole k.terms <;> by_cases w' : Whole k'.terms <;>
    simp only [w, w', if_true, if_false, List.length_append, le_length, len, List.length_nil, List.nil_append, List.append_assoc] at e l
  · exact ⟨whole_ext w w' n f o, UScalar.eq_of_val_eq (byte (by omega) (by omega) (List.append_inj e (by simp)).1)⟩
  · omega
  · omega
  obtain ⟨e4, e⟩ := List.append_inj e (by simp)
  obtain ⟨e5, e⟩ := List.append_inj e (by rw [len, len, n])
  refine ⟨terms_ext n f o (UScalar.eq_of_val_eq (byte (by omega) (by omega) e4)) fun j hj => ?_,
    UScalar.eq_of_val_eq (byte (by omega) (by omega) (List.append_inj e (by simp)).1)⟩
  by_cases c : j < k.terms.n.val
  · have one (t : points.Terms) (x : ℕ) : numberAt t x < 256 := (t.numbers.val[x % 256]!).hBounds
    have all (t : points.Terms) (a : ℕ) : ((List.range a).flatMap fun j => le 1 (numberAt t j)) = (List.range a).map fun j => ⟨numberAt t j, one t j⟩ := by
      simp only [le_byte (one t _)]; exact (List.map_eq_flatMap ..).symm
    rw [all, all, ← n] at e5
    simpa using List.map_inj_left.1 e5 j (by simp; omega)
  · rw [h.tail.resolve_left w j hj (by omega), h'.tail.resolve_left w' j hj (by omega)]

end Refine.LargeEngine
