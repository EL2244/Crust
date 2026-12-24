import Refine.Aggregate.Proof.Load.MathHead
open Aggregate.Iop.Keccak

namespace Refine.Aggregate.Packed.Mod

open Aggregate.Iop

theorem headIs_of_take {cls : ℕ} {p : Pinned} {w : List ℕ}
    (h : w.take (headWords cls p).length = headWords cls p) : HeadIs p w := by
  obtain ⟨r, rfl⟩ : ∃ r, w = headWords cls p ++ r := ⟨_, by rw [← h, h, eq_comm]; conv_lhs => rw [← h]; exact List.take_append_drop _ _⟩
  unfold headWords
  refine ⟨by simp, by simp, by simp, by simp, by simp, ?_⟩
  simp [Nat.add_comm 8, List.getD_eq_getElem?_getD]

theorem headIs_of_test {cls : ℕ} {b : List (Fin 256)} (h : prefixTest cls (b.map toU8) = true) :
    ∃ p, pinned.lookup cls = some p ∧ HeadIs p ((Aggregate.Reader.wordsOf b).map Fin.val) := by
  unfold prefixTest at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.length_map] at h
    exact ⟨p, hp, headIs_of_take (by rw [← leWords_eq _ _ h.1]; exact h.2)⟩
  · cases h

theorem pinned_fits : ∀ x ∈ pinned, let w := paramWords x.2.kind
    Fits ⟨w.getD 0 0, w.getD 1 0, w.getD 2 0, w.getD 3 0, w.getD 4 0, w.getD 5 0, w.getD 6 0, w.getD 7 0⟩ ∧
      8 ≤ w.length ∧ x.2.kind.sl ≤ x.2.kind.mu ∧ x.2.kind.mu ≤ 30 ∧ x.2.kind.cut < 2 ^ x.2.kind.mu ∧ x.2.ln ≤ 12 ∧
      x.2.cols = if 10 < x.2.ln then x.2.ln + 9 else 19 := by
  unfold Fits
  decide +kernel

end Refine.Aggregate.Packed.Mod
