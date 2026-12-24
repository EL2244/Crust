import Refine.SeedEngine.Proof.Program.Basic
import Refine.SeedEngine.Statement.Program
/-! # guard, seal and pack -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Code

theorem guards_holds : Guards := fun c => ⟨fun U lean => by
  unfold sealed.Program.guard guard firm.Plan.is_firm
  simp only [alloc.vec.Vec.is_empty, need_eq, bind_tc_ok, lift, count_eq, cast_card, need_need, Code.need_plan, new_eq]
  refine congrArg ok (ext' rfl rfl rfl rfl rfl rfl ?_)
  simp only [Code.need_refused]
  refine or_congr Iff.rfl (not_congr ?_)
  have a : word (card U) > c.plan.terms.f ↔ c.plan.terms.f.val < card U := by rw [gt_iff_lt, UScalar.lt_equiv, card_word]
  have b : c.plan.terms.slots > 1#usize ↔ 1 < c.plan.terms.slots.val := by rw [gt_iff_lt, UScalar.lt_equiv]; rfl
  by_cases r : c.plan.run = true <;> cases lean <;> simp [r, a, b, within_iff, and_assoc], fun on => by
  unfold sealed.Program.seal «seal»
  split <;> rename_i e
  · exact congrArg ok (ext' (by simp only [e, Option.map_none]; rw [← e]; rfl) rfl rfl rfl rfl rfl (by simp [e]))
  · exact congrArg ok (ext' (by simp only [e, Option.map_some]; rfl) rfl rfl rfl rfl rfl (by simp [e]))⟩
theorem packs_holds : Packs := fun _ _ => rfl

end Refine.SeedEngine.Batch.Build
