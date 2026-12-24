import LedgerRules.SpanWideChildren
import LedgerRules.RowsToNodeStep
import LedgerRules.LeafAcceptedRelation
/-! Rows give the texts of the wide child verifiers. For a wide file the block premise is asked of an assignment that meets the RENAMED rows: the file's wide block matrices are unread. -/
namespace LedgerRules.BackendDecider.WideChildrenModel
open CompiledCircuits RowChecker Leaf
/-- zeros vanish and the public words are the own header's digest, id and rank -/
def Met (S : Stm) (w σ : Nat → TowerField.K) : Prop := (∀ z ∈ S.zs, z.v ⟨σ, realC, fun _ _ => []⟩ = 0) ∧ ∀ i t, S.pub[i]? = some t → w (169 + i) = t.v ⟨σ, realC, fun _ _ => []⟩
variable {kind g xb b cap L w} (one : w 168 = 1#64) (bk : ∀ j < cap, BK RealLg (blk w j))
include one bk
theorem wide_rows (h : checkW kind g xb b cap L = true) (s : ∀ r ∈ tableC b, (ren xb r).Holds w) : Met (stmW kind g) w fun i => CompiledCircuits.ev w (L.var i) := by
  unfold checkW at h; generalize stmW kind g = S at h ⊢; generalize (buildW kind g).prog = p at h
  have := check_sound real_graph (fun _ _ => []) h one bk fun r m => by obtain ⟨q, u, rfl⟩ := Array.mem_map.1 m; exact s q u
  exact ⟨this.1, this.2.1⟩
theorem imp_rows (h : checkW kind g (fun _ => false) b cap L = true) (s : (glueC b).Sat w) : Met (stmW kind g) w fun i => CompiledCircuits.ev w (L.var i) :=
  wide_rows one bk h fun r m => by simpa [ren, holds_norm] using tableC_holds s r m
theorem narrow_rows {F} (h : check g b cap F L = true) (s : (glueC b).Sat w) : Met (stm g) w fun i => CompiledCircuits.ev w ((WideChildrenModel.over F L).var i) := by
  unfold check at h; generalize stm g = S at h ⊢; generalize (build g).prog = p at h
  have := check_sound real_graph (fun _ _ => []) h one bk (tableC_holds s); exact ⟨this.1, this.2.1⟩
#print axioms wide_rows
#print axioms imp_rows
#print axioms narrow_rows
end LedgerRules.BackendDecider.WideChildrenModel
