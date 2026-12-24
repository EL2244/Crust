import MoulinMajority.Adaptive.Counted.Witness.Idle
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Spec
/-! # A solver that makes no call does not follow the reduction -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Shared.Games Moulin.Proof Common Cost
open MoulinMajority.Adaptive.Counted (Within)
open MoulinMajority.Adaptive.Counted.Witness (seen ends_asking unseen)
open scoped ENNReal

theorem idle_fails : IdleFails := ⟨fun G k x y η E c F A pre S κ hκ i idle lt h => by
  have w := (h κ hκ i).2.2.2.1 Bool seen false (fun _ _ r _ => (Adaptive.Counted.Witness.sizes.2.1 r.1).trans_le (by norm_num)) {r | r.2 = true}
  rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun r hr => by exact ends_asking (fun _ => ⟨_, _, rfl⟩) _ _ r hr,
    (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun r hr e => by simp [unseen _ idle r hr] at e), zero_add] at w
  exact lt.not_ge w,
  ⟨.pair (.num 0) (.num 0), .num 0, .pair (.num 0) (.num 0), .num 0⟩, by simp [Reduction.size, Code.size], fun _ _ _ _ => trivial⟩
theorem all_follow : AllFollow := fun G k x y η E c F A pre S he => by
  have w {Q' β : Type} {R' : Q' → Type} [∀ z, Data (R' z)] (ρ j) (p p' : Prog Q' R' β) (hj : j < 4 := by decide) :
      Within ρ ((x.ε : ℝ≥0∞) * spent k x y η (c j)) p p' := fun _ h s _ U =>
    ((MeasureTheory.OuterMeasure.mono _ U.subset_univ).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff (lawWith h p s) _).2 (Set.subset_univ _))).trans
      ((he j hj).trans le_add_self)
  exact fun _ _ _ => ⟨fun _ => w _ 0 _ _, w _ 1 _ _, w _ 2 _ _, w _ 3 _ _, w _ 3 _ _⟩
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
