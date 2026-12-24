import Refine.Flat203.Proof.Laws
import Refine.Flat203.Proof.Same.Oracle
import Rust.FlatVerify203.Funs.OraclePlainKeyed
/-! # The labels and the digests of this build -/
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Refine.Aggregate aggregate_flat_verify_203

/-- The words of a digest. -/
abbrev hw : ℕ := 6
@[inherit_doc hw]
abbrev HW : Usize := 6#usize
@[inherit_doc hw]
abbrev Digest : Type := Array U64 HW
abbrev roundLabel : String := "aggregate/flat-203-round"
abbrev treeLabel : String := "aggregate/flat-203-tree"
abbrev keyLabel : String := "aggregate/flat-203-key"
abbrev listLabel : String := "aggregate/flat-203-list"

theorem spells_round : Spells oracle.plain.keyed.labels.ROUND roundLabel := by
  unfold oracle.plain.keyed.labels.ROUND; exact ⟨by decide, by simp⟩
theorem spells_tree : Spells oracle.plain.keyed.labels.TREE treeLabel := by
  unfold oracle.plain.keyed.labels.TREE; exact ⟨by decide, by simp⟩
theorem spells_key : Spells oracle.plain.keyed.labels.KEY keyLabel := by
  unfold oracle.plain.keyed.labels.KEY; exact ⟨by decide, by simp⟩
theorem spells_list : Spells oracle.plain.keyed.labels.LIST listLabel := by
  unfold oracle.plain.keyed.labels.LIST; exact ⟨by decide, by simp⟩
theorem spells_name : Spells oracle.plain.NAME "aggregate/flat-name" := by
  unfold oracle.plain.NAME; exact ⟨by decide, by simp⟩
theorem spells_id : Spells oracle.plain.keyed.ID "aggregate/flat-id" := by
  unfold oracle.plain.keyed.ID; exact ⟨by decide, by simp⟩
theorem DIGEST_eq : transcript.whole.DIGEST = HW := by unfold transcript.whole.DIGEST; rfl
theorem HW_val : HW.val = hw := rfl
theorem hw_range : 4 ≤ hw ∧ hw ≤ 6 := by decide

end Refine.Flat203.Code
