import RecursiveGate.OneLogTest
import RecursiveGate.ClosedWideLoc
import LedgerRules.ChildHonestInstance
import ServiceChild.ClosedInstance
/-! One instance of the premises of the chain theorem on logs: Same, AllK, AllSK, and Loc for each root, on the honest provers' real calls. No premise but tests. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep _root_.GenericNodeText RootCheck HonestCodewords LedgerRules.RecursiveRows
open CompiledCircuits (realC)
variable {g : Gt} {n : ℕ} {F : ℕ → Fil} {E : Array Cx} {find : UInt64 → ℕ} {ix : K → ℕ}
attribute [local irreducible] shOf nodeOk txt _root_.GenericNodeText.kd _root_.GenericNodeText.hd slots LedgerRules.BackendDecider.CarryBlocks.rdW CompiledCircuits.tableC CompiledCircuits.glueC instOk honJ name RootCheck.calls Obj.nm Obj.pre Obj.m RootCheck.head walkX forR Calls inE Gt.V vrA treeW asg xof cF Rg.Named Rg.Acc in
theorem forW_loc (t : g.ok = true) (h : forW g n F E find ix = true) {r o one many blk a ws j} (q : rootW g n F r o one many blk a ws j = true) : let Cs := Calls (treeW g.R F) E find
    g.Loc (g.Blocks Cs) (WB realC Cs) (RootCheck.calls (xof realC) g.R g.V (F j).e o r one many blk a ws) (name (xof realC) g.R g.V (F j).e o r one many blk a ws) := by
  intro Cs; replace h : forR g n F E find ix g.R = true := by simp only [forW, memo_eq] at h; exact h
  simp only [forR, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, mem_range] at h
  obtain ⟨⟨np, i⟩, h⟩ := h; obtain ⟨p, z, e1, e2, e3, e4⟩ := of_decide_eq_true q; have k := (Gt.sp t).1; replace h := fun j u => hon_j (okR_ok k) np (h j u)
  have b : ∀ {c w u}, On (Blk c w) u → u ∈ blkC c w := fun ⟨_, _, _, j, l, p, q⟩ => mem_filterMap.2 ⟨j, mem_range.2 l, (if_pos p).trans (congrArg some q.symm)⟩
  obtain ⟨q1, -, q2, q3, q4⟩ := inst (Cl := Cs) (mem := fun u => inE E find (ofCu u)) (cap := g.cap) (c := cF) (fun u h => cu_of u ▸ inE_ok h) (Gt.reads (g.Blocks Cs) t) rfl (fun i w e m => m.imp_right fun m u v => b (m u v)) (slots_g t)
    (congrArg _ cF_eq) (fun _ _ => by rw [cF_eq]) hon_nc (hon_np (k := uD g.R.key) np) i (fun j u => ⟨have ⟨s, m, e, _⟩ := Gt.row t (h j u).1; (show s.id = (obW g.R F j).id from e) ▸ ⟨(fine k m).1, fineA k m _⟩, (h j u).2,
      fun y v => cu_of y ▸ inE_ok (blkW i u y (b v))⟩) j p
  obtain ⟨u, v⟩ := name_eq (h := xof cF) (V := g.V) (x := obW g.R F j) e1 e2 e3 e4; obtain ⟨c, d⟩ := nm_cg (R := g.R) (h := xof cF) (X := g.X) (x := obW g.R F j) (va_eq z _)
  rw [c, ← u] at q1 q2; rw [d, ← v] at q4; rw [cF_eq] at q1 q2 q4
  exact ⟨hon_nc, q4, fun _ => ⟨_, _, q2, (congrArg₂ _ q1.symm (if_neg (Bool.eq_false_iff.1 z))).mp q3⟩⟩
open CompiledCircuits in
attribute [local irreducible] HiddenChild.okAll ServiceTables.okAll CompiledPolyTest.omOk ServicePolyTest.omOk OmPolyForm.omOk ServiceOmPolys.omOk HistoryLog.allB ServiceLog.allB Cfg.AllK Cfg.AllSK in
theorem kids_ok {pk P Q} (h : kidsB E find pk P Q = true) {T G} (s : Same (Calls T E find) G) : Cfg.AllK pk G ∧ Cfg.AllSK pk G := by
  simp only [kidsB, Bool.and_eq_true, CompiledPolyTest.omOk_eq, ServicePolyTest.omOk_eq] at h; exact ⟨HistoryLog.allK h.1.1.1 h.1.1.2 h.1.2 s, ServiceLog.allSK h.2.1.1 h.2.1.2 h.2.2 s⟩
/-- The instance, in the node's form -/
theorem one_calls (t : g.ok = true) (h : forW g n F E find ix = true) {pk P Q} (k : kidsB E find pk P Q = true) : let Cs := Calls (treeW g.R F) E find
    ∃ G, Same Cs G ∧ CompiledCircuits.Cfg.AllK pk G ∧ CompiledCircuits.Cfg.AllSK pk G ∧ ∀ r o A p j, rootW g n F r o 0 0 true (anc o p) (opens o A p) j = true → let y := g.nm r o A p (F j).e; g.Loc (g.Blocks Cs) (WB realC Cs) y.2 y.1 :=
  (same _).imp fun _ s => ⟨s, (kids_ok k s).1, (kids_ok k s).2, fun _ _ _ _ _ => forW_loc t h⟩
#print axioms forW_loc
#print axioms one_calls
end RecursiveGate
