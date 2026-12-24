import Refine.MoulinMajorityFull.Proof.PackedProgIs
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical MoulinMajority

def blocks (n : ℕ) (f : ℕ → ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun s => (List.range (f s)).map (s, ·)
def before (f : ℕ → ℕ) (s : ℕ) : ℕ := ((List.range s).map f).sum

theorem blocks_succ (n : ℕ) (f : ℕ → ℕ) : blocks (n + 1) f = blocks n f ++ (List.range (f n)).map (n, ·) := by
  simp [blocks, List.range_succ, List.flatMap_append]
theorem blocks_length (n : ℕ) (f : ℕ → ℕ) : (blocks n f).length = before f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [blocks_succ, List.length_append, ih]; simp [before, List.range_succ]
theorem before_succ (f : ℕ → ℕ) (s : ℕ) : before f (s + 1) = before f s + f s := by
  simp [before, List.range_succ]
theorem before_mono (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : before f a ≤ before f b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [before_succ]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · rw [show a = b + 1 by omega]

theorem blocks_get {n : ℕ} {f : ℕ → ℕ} {s i : ℕ} (hs : s < n) (hi : i < f s) :
    (blocks n f)[before f s + i]? = some (s, i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blocks_succ]
    rcases Nat.lt_or_ge s n with h | h
    · have hlt : before f s + i < (blocks n f).length := by
        rw [blocks_length]
        have := before_mono f (show s + 1 ≤ n by omega)
        rw [before_succ] at this
        omega
      rw [List.getElem?_append_left hlt, ih h]
    · have hsn : s = n := by omega
      subst hsn
      rw [List.getElem?_append_right (by rw [blocks_length]; omega), blocks_length, Nat.add_sub_cancel_left]
      simp [hi]

theorem blocks_cover {n : ℕ} {f : ℕ → ℕ} {g : ℕ} (hg : g < (blocks n f).length) :
    ∃ s i, s < n ∧ i < f s ∧ g = before f s + i := by
  induction n with
  | zero => simp [blocks] at hg
  | succ n ih =>
    rw [blocks_succ, List.length_append, blocks_length] at hg
    rcases Nat.lt_or_ge g (before f n) with h | h
    · obtain ⟨s, i, hs, hi, e⟩ := ih (by rw [blocks_length]; exact h)
      exact ⟨s, i, by omega, hi, e⟩
    · simp at hg
      exact ⟨n, g - before f n, by omega, by omega, by omega⟩

theorem before_succ' (f : ℕ → ℕ) (s : ℕ) : before f (s + 1) = f 0 + before (fun j => f (j + 1)) s := by
  induction s with
  | zero => simp [before]
  | succ s ih => rw [before_succ, ih, before_succ]; omega
theorem placed_get (p : ℕ) (l : List moulin_majority_full.packed.reveal.Reveal) {s : ℕ} (hs : s < l.length) :
    (placed p l)[s]? = some (p + before (fun s => ((l[s]?).map (·.covers.val.length)).getD 0) s, l[s]) := by
  induction l generalizing p s with
  | nil => simp at hs
  | cons x l ih =>
    cases s with
    | zero => simp [placed, before]
    | succ s =>
      simp only [placed, List.getElem?_cons_succ]
      rw [ih (p + x.covers.val.length) (by simpa using hs)]
      rw [before_succ']
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some, List.getElem_cons_succ,
        Option.some.injEq, Prod.mk.injEq, and_true]
      omega
end Refine.MoulinMajorityFull.Packed
