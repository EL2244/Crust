import Refine.GlazeLasting.Statement.Coin
import Refine.GlazeLasting.Proof.Use.Layout
import Rust.Std.Spec
/-! # The laws of layout, program and lanes as steps -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting

section
variable [I : Layout.Laws] {l : layout.Layout} {L : Layout}
@[step] theorem Layout.new_spec : type_of% (@Layout.Laws.new I) := @Layout.Laws.new I
@[step] theorem Layout.coins_spec (h : LayoutIs l L) : l.coins ⦃ r => r.val = L.coins ⦄ := (I.counts h).1
@[step] theorem Layout.sources_spec (h : LayoutIs l L) : l.sources ⦃ r => r.val = L.sources ⦄ := (I.counts h).2.1
@[step] theorem Layout.masks_spec (h : LayoutIs l L) : layout.Layout.impl.masks l ⦃ r => r.val = L.masks ⦄ := (I.counts h).2.2.1
@[step] theorem Layout.squares_spec (h : LayoutIs l L) : l.squares ⦃ r => r.val = L.squares ⦄ := (I.counts h).2.2.2.1
@[step] theorem Layout.used_spec (h : LayoutIs l L) : l.used ⦃ r => r.val = L.used ⦄ := (I.counts h).2.2.2.2.1
@[step] theorem Layout.rounds_spec (h : LayoutIs l L) : l.rounds ⦃ r => r.val = L.rounds ⦄ := (I.counts h).2.2.2.2.2.1
theorem Layout.clone_eq (h : LayoutIs l L) : layout.Layout.Insts.CoreCloneClone.clone l = .ok l := (I.counts h).2.2.2.2.2.2
@[step] theorem Layout.plain_spec : type_of% (@Layout.Laws.plain I) := @Layout.Laws.plain I
@[step] theorem Layout.mu_spec : type_of% (@Layout.Laws.mu I) := @Layout.Laws.mu I
@[step] theorem Layout.openings_spec : type_of% (@Layout.Laws.openings I) := @Layout.Laws.openings I
@[step] theorem Layout.plan_spec : type_of% (@Layout.Laws.plan I) := @Layout.Laws.plan I
end
section
variable [Ext] [I : Program.Laws]
@[step] theorem Program.start_spec : type_of% (@Program.Laws.start _ I) := @Program.Laws.start _ I
@[step] theorem Program.next_spec : type_of% (@Program.Laws.next _ I) := @Program.Laws.next _ I
@[step] theorem Program.take_spec : type_of% (@Program.Laws.take _ I) := @Program.Laws.take _ I
@[step] theorem Program.record_spec : type_of% (@Program.Laws.record _ I) := @Program.Laws.record _ I
@[step] theorem Program.last_spec : type_of% (@Program.Laws.last _ I) := @Program.Laws.last _ I
end
section
variable [Ext] [I : Lanes.Laws]
theorem Lanes.new_runs : type_of% (@Lanes.Laws.new _ I) := @Lanes.Laws.new _ I
@[step] theorem Lanes.count_spec : type_of% (@Lanes.Laws.count _ I) := @Lanes.Laws.count _ I
@[step] theorem Lanes.shares_spec : type_of% (@Lanes.Laws.shares _ I) := @Lanes.Laws.shares _ I
@[step] theorem Lanes.claims_spec : type_of% (@Lanes.Laws.claims _ I) := @Lanes.Laws.claims _ I
end
namespace LayoutIs
variable {l : layout.Layout} {L : Layout} (h : LayoutIs l L)
include h
theorem per : l.per_block.val = L.per := by rw [h.fields]
theorem blocks : l.blocks.val = L.blocks := by rw [h.fields]
theorem groups : l.groups.val = L.groups := by rw [h.fields]
theorem chain : l.chain.val = L.chain := by rw [h.fields]
theorem index : l.index.val = L.index := by rw [h.fields]
theorem tree : l.tree = L.tree := by rw [h.fields]
end LayoutIs

end Refine.GlazeLasting
