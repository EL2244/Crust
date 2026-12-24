import Refine.LargeEngine.Proof.Layout.Reads
/-! The claims on the layout and on what runs read of a plan, and their calls as steps. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program

namespace Build
theorem layouts_holds : Layouts := layouts
theorem reading_holds : Reading := reading
end Build

namespace Calls
open Build
variable [W : Fact Words64]
@[step] theorem Layout.of_spec (P : Plan) (ρ : Ring) (h : mass P < 2 ^ 35) : check.layout.Layout.of P ρ ⦃ r =>
    r.width.val = (layout P.steps.val ρ).width ∧ r.stars.val = (layout P.steps.val ρ).stars ∧ r.stay.val = (layout P.steps.val ρ).stay ∧
    r.each.val = (layout P.steps.val ρ).each ∧ nats r.blocks.val = (layout P.steps.val ρ).blocks ⦄ := layout_spec P ρ h
@[step] theorem blocks_spec (P : Plan) (ρ : Ring) (h : mass P < 2 ^ 35) :
    check.blocks P ρ ⦃ r => nats r.val = (layout P.steps.val ρ).blocks ⦄ := by
  unfold check.blocks
  step as ⟨r, _, _, _, _, hr⟩
  exact hr
omit W in
@[step] theorem Plan.terms_spec (P : Plan) : Plan.impl.terms P ⦃ r => r = P.terms ⦄ := by simp [Plan.impl.terms]
@[step] theorem Plan.digest_spec (P : Plan) (h : Formed P) : Plan.digest P ⦃ r => bytes r.val = planDigest P ⦄ :=
  (((reading_holds W.out).1 P).2 h).1
@[step] theorem Plan.levels_spec (P : Plan) (h : Formed P) : Plan.levels P ⦃ r => r.val = levels P ⦄ := (((reading_holds W.out).1 P).2 h).2.1
@[step] theorem Plan.rounds_spec (P : Plan) (h : Formed P) : Plan.rounds P ⦃ r => r.val = rounds P ⦄ := (((reading_holds W.out).1 P).2 h).2.2.1
theorem levels_bounds {P : Plan} (h : Formed P) : 1 ≤ levels P ∧ levels P ≤ 20 := (((reading_holds W.out).1 P).2 h).2.2.2
@[step] theorem deals_spec (t : points.Terms) (run i j : Usize) (h : Valid t) (hi : i.val < 2 ^ 40) (hj : j.val < 2 ^ 40) :
    deals t run i j ⦃ r => (r = true ↔ Deals t run.val i.val j.val) ⦄ := (reading_holds W.out).2.1 t run i j h hi hj
omit W
@[step] theorem Shape.single_spec (s : Shape) : Shape.single s ⦃ r => (r = true ↔ Single s) ⦄ := by simp [single_eq]
@[step] theorem To.wide_spec (t : To) : To.wide t ⦃ r => (r = true ↔ Widens t) ⦄ := by simp [wide_eq]
theorem Op.eq_eq (a b : Op) : Op.Insts.CoreCmpPartialEqOp.eq a b = .ok (decide (a = b)) := opEq a b
theorem SUMS_val : SUMS.val = 32 := by simp [SUMS]
end Calls

end Refine.LargeEngine
