import NistP.Small.Aeneas.Join.Chosen86
/-! # The call of a field of AArch64, under any word CHOICE -/
namespace NistP.Small.Aeneas.Join
open Isa Isa.Core Isa.X86 A64
variable {p : Isa.Core.Program} {F : A64.Field} {k : List ℕ}

theorem call64_eq (p : Isa.Core.Program) (F s) : A64.call p F = callOf { A64.call p F default with stack := s } unasked unasked fun r => (A64.call p F r).stack := rfl
theorem free64 (r : Run) : 109 ∈ unasked r ∧ 119 ∈ unasked r := by simp [unasked]
theorem same64 (r : Run) (l) : unasked { r with consts := l } = unasked r := rfl
theorem paced64 (r : Run) (v) : (A64.call p F { r with consts := (k.set 119 v).zipIdx.map (·.swap) }).stack = (A64.call p F { r with consts := k.zipIdx.map (·.swap) }).stack := by
  simp only [A64.call, same64, filter_set (free64 r).2 v k 119 0 rfl]
theorem shaped64 {c s} (hc : Room c s) (h : ∀ x, k[169]? = some x → x = c) (fr : A64.frame p % 8 = 0) (r : Run) (e : r.consts = k.zipIdx.map (·.swap)) :
    let d := (A64.call p F r).stack; 0 < d ∧ (brief r.prog → d ≤ s + 16 + A64.frame p ∧ (s + 16 + A64.frame p - d) % 16 = 0) ∧ d % 8 = 0 := by
  have := choice_word h (!(unasked r).contains ·.1)
  simp only [A64.call, A64.deep, e] at this ⊢
  generalize Option.getD _ 0 = w at this ⊢
  have d := byte_le (l := r.prog) hc
  obtain ⟨_, a, b, m⟩ := hc
  by_cases z : brief r.prog <;> simp only [z, true_imp_iff, false_imp_iff, Bool.false_eq_true, true_and] at d ⊢ <;>
  rcases ‹w = 0 ∨ w = c› with rfl | rfl <;> split_ifs <;> (try simp only [Nat.zero_div, Nat.zero_mod] at *) <;> (try simp only [and_true]) <;> omega

end NistP.Small.Aeneas.Join
