import Refine.MoulinBlock.Proof.Program.Placement
import Refine.MoulinBlock.Proof.Program.Begin
import Refine.MoulinBlock.Proof.Maps
/-! # The tables hold the model's placement -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
variable [moulin_unaided.Ext] {c : crs.Crs}

theorem tables_eq : tables.Tables.new suite.Eighteen.Insts.Moulin_blockSuiteSuite c = (do
    let pl ← placement.Placement.new moulin_lines.profile.D18 6#usize
    let m ← maps.Mixer.new moulin_lines.profile.D18
    ok ⟨c, pl, ⟨m⟩, ()⟩) := by
  unfold tables.Tables.new
  simp only [suite.Eighteen.Insts.Moulin_blockSuiteSuite.PROFILE, suite.Eighteen.Insts.Moulin_blockSuiteSuite.STACKS, bind_tc_ok,
    alloc.sync.Arc.new]
theorem tables_new (wide : Wire.Wide) : tables.Tables.new suite.Eighteen.Insts.Moulin_blockSuiteSuite c ⦃ t =>
    t.crs = c ∧ PlacementIs .block t.placement ∧ IsMixer t.mixer.val ⦄ := by
  rw [tables_eq]
  exact spec_bind (placement_new (k := .block) (g := 6#usize) rfl rfl) fun pl hpl => spec_bind (mixes_hold wide) fun m hm => spec.ret ⟨rfl, hpl, hm⟩
theorem built (_ : Wire.Wide) {t} (e : tables.Tables.new suite.Eighteen.Insts.Moulin_blockSuiteSuite c = ok t) : t.crs = c ∧
    LayoutIs t.placement.layout Kind.block.cts Kind.block.pairs (shownOf .block) ∧ Answers .block t.placement.layout := by
  obtain ⟨pl, e', hpl⟩ := spec_imp_exists (placement_new (k := .block) (g := 6#usize) rfl rfl)
  rw [tables_eq, e', bind_tc_ok] at e
  cases hm : maps.Mixer.new moulin_lines.profile.D18 <;> rw [hm] at e
  · rw [bind_tc_ok] at e
    cases Result.ok_injective e
    exact ⟨rfl, hpl.layout, answers hpl.layout hpl.laid⟩
  all_goals simp at e
end Refine.MoulinBlock.Prog
