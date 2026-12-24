import SeedEngine.Statement.Rules
/-! Rounds and rings of a program. -/
namespace SeedEngine.Setting
open Finset
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {P : G.Program}

omit [G.Chosen] in
theorem Program.depth_le_span (P : G.Program) : P.depth ≤ P.span := Nat.le_add_right _ _

omit [G.Chosen] in
theorem Program.span_le_last (P : G.Program) : P.span ≤ P.last := le_max_right _ _

omit [G.Chosen] in
theorem Program.closing_le_last (P : G.Program) : P.closing ≤ P.last := le_max_left _ _

omit [G.Chosen] in
theorem Program.depth_le_closing (P : G.Program) : P.depth ≤ P.closing := by unfold Program.closing; omega

omit [G.Chosen] in
/-- With no loose place after the weights, the last round is that of the check. -/
theorem Program.last_eq_closing (h : P.tail = 0) : P.last = P.closing :=
  max_eq_left (by have := P.depth_le_closing; unfold Program.span; omega)

omit [G.Chosen] in
theorem Program.Shape.round_span (hP : P.Shape X) (p : G.Place) : P.round p ≤ P.span := (hP.places p).2

omit [G.Chosen] in
theorem Program.Shape.round_last (hP : P.Shape X) (p : G.Place) : P.round p ≤ P.last := (hP.places p).2.trans P.span_le_last

omit [G.Chosen] in
/-- A place that is not loose stands by the round of the weights. -/
theorem Program.Shape.round_depth (hP : P.Shape X) {p : G.Place} (h : ¬ P.Loose p) : P.round p ≤ P.depth :=
  not_lt.1 fun a => h (hP.late p a (hP.places p).2)

omit [G.Chosen] in
theorem Program.Shape.rings_sub (hP : P.Shape X) : X.rings P ⊆ X.used := by
  unfold Profile.rings
  cases e : P.rings with
  | none => exact Subset.refl _
  | some R => exact (hP.rings R e).2.1

omit [G.Chosen] in
theorem Program.Shape.rings_nonempty (hP : P.Shape X) (h : X.used.Nonempty) : (X.rings P).Nonempty := by
  unfold Profile.rings
  cases e : P.rings with
  | none => exact h
  | some R => exact (hP.rings R e).1

omit [G.Chosen] in
/-- Verdict tests each ring with rows, a fold or a tie of the program. -/
theorem Program.Shape.mem_rings (hP : P.Shape X) (h : X.rowed ⊆ X.used) {c : G.Rg} (hc : P.Tests c) : c ∈ X.rings P := by
  unfold Profile.rings
  cases e : P.rings with
  | some R => exact (hP.rings R e).2.2 c hc
  | none =>
    rcases hc with ⟨s, hs⟩ | hc | ⟨hl, rfl | ⟨m, rfl, hm⟩⟩
    exacts [h (hP.rowed s c hs), h ((hP.blocks c).2.2 hc), h (hP.link hl).2.2.1, (hP.link hl).2.2.2 ⟨m, hm⟩]

omit [G.Chosen] in
theorem Program.mem_dealing {j : G.H} {m : G.Mod} : j ∈ P.dealing m ↔ j ∈ P.dealers ∧ P.under j m := by
  classical exact mem_filter

omit [G.Chosen] in
/-- A dealer has the factor zero in the sums that it does not run. -/
theorem Program.Shape.hatted_zero (hP : P.Shape X) {j} (hj : j ∈ P.dealers) {t : G.Sums} (h : ¬ P.under j t.1) (v : G.Seen) {l}
    (hl : l ∈ P.numbers j) : P.hatted v j t l = 0 := by
  simp [Program.hatted, hat, fun ι e => hP.factors j hj l hl ⟨t.1, ι⟩ e h]

end SeedEngine.Setting
