import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Proof.HashBytes.Base
noncomputable section
namespace Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common Rime.Estimates.Encoding
variable {G : Setting}
theorem frame_small {s : String} {p : List Bytes} (h : s.length ≤ 64) (n : p.length ≤ 6) (a : ∀ x ∈ p, x.length < 2 ^ 61 + 2 ^ 10) :
    (frame s p).length < 2 ^ 64 := by
  have : (p.flatMap fun x => le64 x.length ++ x).length ≤ p.length * (2 ^ 61 + 2 ^ 11) := by
    clear n
    induction p with
    | nil => simp
    | cons x l ih =>
      have := ih fun y m => a y (by simp [m]); have := a x (by simp)
      rw [List.flatMap_cons, List.length_append, List.length_append, le64_length, List.length_cons]; omega
  have e : (ascii s).length = s.length := by simp [ascii, String.length_toList]
  rw [frame, List.length_append, List.length_append, e, List.length_replicate]; omega
theorem flat_le {α : Type} (f : α → Bytes) (m : ℕ) (l : List α) (h : ∀ x, (f x).length ≤ m) : (l.flatMap f).length ≤ m * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a; rw [List.flatMap_cons, List.length_append, List.length_cons]; nlinarith
theorem keys_len (l : List Key) : (flat l).length = 32 * l.length := flat_len _ 32 bytes_length l
theorem parties_len : (parties G).length = G.n := List.length_finRange
theorem parts_len (h : G.n ≤ 10) : (pieceSets G).length ≤ 1024 :=
  (List.length_filterMap_le ..).trans (by rw [List.length_range]; exact Nat.pow_le_pow_right (by omega) h)
theorem above_len (h : G.n ≤ 10) (i : Party G) : (above i).length < 10 := by
  have : (above i).length < (List.finRange G.n).length :=
    List.length_filter_lt_length_iff_exists.2 ⟨i, List.mem_finRange i, by simp⟩
  rw [List.length_finRange] at this; omega
end Rime.Estimates.Whole
