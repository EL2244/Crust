import LedgerRules.DefaultMemo
import LedgerRules.BranchPress
/-! The memo's press under the branch table (slot 77 included). -/
namespace LedgerRules.ChainCircuits.DefaultFormat
variable {W : Type} [DecidableEq W] (o : Ops W) (A : Tab W) (d : Nat) (sd : W) (R : Reads W)
def pressB (tab : List Par) (ys : List (Payee W)) (c : Card W) (en : W) (ln : Option Nat) (own : Bool) (q : SReq W) (x : Option R.Sec) :=
  ((tab.find? (·.branch == q.hd.branch)).filter fun Q => Q.off (.slot 77) || q.ends).bind fun Q => press o Q A d sd R ys c en ln own q x
theorem pressB_inv {tab ys c en ln own q x r} (h : pressB o A d sd R tab ys c en ln own q x = some r) :
    ChainCircuits.pressB o d sd R tab (fun Q => chkB o Q (row A) ys) c en ln own q x = some r.1 ∧ ∃ Q ∈ tab, press o Q A d sd R ys c en ln own q x = some r := by
  obtain ⟨Q, a, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨Option.bind_eq_some_iff.2 ⟨Q, a, ?_⟩, Q, List.mem_of_find?_eq_some (Option.filter_eq_some_iff.1 a).1, h⟩
  simp only [press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, u, _, _, rfl⟩ := h; exact u
end LedgerRules.ChainCircuits.DefaultFormat
