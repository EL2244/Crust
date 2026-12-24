import Model.Batch.PackedCommit
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM Sys MM.Index

variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι]

namespace Layout
open Lay
variable {T : Task} {L : Layout F E ι T} {H : List ι}

theorem ideal_stable (h : L.Ok H) (σ : Nat → Nat → F) (r : Nat) : ∀ r', r ≤ r' → ∀ a, L.AtomOk r a → ∀ g,
    ideal T.c L.msk L.mxd σ r a g = ideal T.c L.msk L.mxd σ r' a g := by
  induction r with
  | zero => intro _ _ a ha; cases a <;> exact absurd ha.2 (Nat.not_lt_zero _)
  | succ r ih =>
    intro r' hr a ha g
    obtain ⟨r', rfl⟩ : ∃ s, r' = s + 1 := ⟨r' - 1, by omega⟩
    cases a with
    | res i => exact evalS_congr (h.msk i) (fun _ _ => rfl) fun a e => ih r' (by omega) a (e.mono (Nat.le_of_lt_succ ha.2)) g
    | mres p =>
      simp only [ideal]
      congr 1
      funext e
      exact evalS_congr (h.mxd _) (fun _ _ => rfl) fun a e' => ih r' (by omega) a (e'.mono (Nat.le_of_lt_succ ha.2)) _

end Layout
end MM.Packed
