import AuthorizationDebts.FreeTermThefts
/-! A closed instance of Ev.sound. -/
namespace LedgerRules.RecursiveRows.WideDebts.FreeTermModel
open LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe List
/-- all premises of Ev.sound hold at once, with the policy's calls listed: 2 places approve -/
theorem inst : ((Pn 0).Ok ∧ ChainCircuits.NumInj o ∧ evP.Ok o (Pn 0) Hs 2 1 Xh (Xh.rr · ·) 911 pack ∧ Xh.fr = false ∧ stps o (Pn 0) evP.l = [] ∧ (∀ D, NC o.H (zero o) D) ∧ .s sP ∈ pack.facts o (Pn 0)) ∧
    pol.Met (Appr o Xh (evP.own o (Pn 0) 911 pack ++ pol.calls o 2 1 ++ evP.l.flatMap (·.calls o (Pn 0) 2 1)) (fun t k => Xh.rr t k ∨ Xh.rr t k) msg) := by
  refine ⟨⟨p0_ok, nj, ev_pool.1, rfl, ev_pool.2.1, nc, ev_pool.2.2 ▸ .tail _ (.head _)⟩, ?_⟩
  obtain ⟨w, m, -, h⟩ := ((Ev.sound (B := pol.calls o 2 1) p0_ok nj ev_pool.1 (by decide) rfl ev_pool.2.1).of_nc (nc _)).2 (.s sP) (ev_pool.2.2 ▸ .tail _ (.head _))
  cases eq_of_beq (Bool.and_eq_true_iff.1 (all_eq_true.1 (show oneS evP.l by decide +kernel) _ m)).2
  exact h pol (fun _ z => mem_append_left _ (mem_append_right _ z)) rfl
end LedgerRules.RecursiveRows.WideDebts.FreeTermModel
#print axioms LedgerRules.RecursiveRows.WideDebts.FreeTermModel.inst
