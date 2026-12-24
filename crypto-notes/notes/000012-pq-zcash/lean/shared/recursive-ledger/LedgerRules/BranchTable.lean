import LedgerRules.BranchRow
/-! The branch table, row against row. -/
namespace CompiledCircuits
def Cfg.fixed (c : Cfg) : List Nat := [c.net, c.pid, c.lgE, c.L, c.lag, c.dI, c.dH, c.two, c.ts, c.d, min c.dQuad 1, min c.r 1]
/-- (height, dials) y may follow x -/
def follows (x y : Nat × Cfg) : Bool := x.2.fixed = y.2.fixed && x.1 < y.1 && x.2.K ≤ y.2.K && x.2.dQuad ≤ y.2.dQuad && x.2.m ≤ y.2.m && x.2.r ≤ y.2.r && x.2.branch ≠ y.2.branch
/-- rows (first height, row), oldest first: the dials by height, if the table is well formed -/
def table? (t : List (Nat × Br)) : Option (List (Nat × Cfg)) := do
  let l ← t.mapM fun r => do let c ← Cfg.read r.2.cfg; guard (c.P.cells c.maxN ≤ r.2.cap); pure (r.1, c)
  guard (l.head?.any (·.1 = 0) ∧ l.all (fun x => x.2.ok && LedgerRules.ChainCircuits.start x.2.P x.2.Hs) ∧ l.Pairwise (follows · ·)); pure l
theorem table_ok {t l} (h : table? t = some l) : (∀ x ∈ l, x.2.ok = true) ∧ ∀ x ∈ l, ∀ y ∈ l, x.2.fixed = y.2.fixed := by
  simp only [table?, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, g, rfl⟩ := h; split at g <;> cases g
  rename_i k; refine ⟨fun x m => (Bool.and_eq_true_iff.1 (List.all_eq_true.1 k.2.1 x m)).1, fun _ a _ b => ?_⟩
  have p := k.2.2.imp (S := fun x y => x.2.fixed = y.2.fixed) fun z => by simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at z; exact z.1.1.1.1.1.1
  exact List.Pairwise.forall_of_forall_of_flip (R := fun x y : Nat × Cfg => x.2.fixed = y.2.fixed) (fun _ _ => rfl) p (p.imp Eq.symm) a b
def ex (s : String) (cap := 1024) : Br := ⟨"dQuad=13,m=8,ts=1,K=16384,r=2,sc=2,two=0,lag=511,C=4" ++ s, "", cap⟩
#guard (table? [(0, ex ""), (9, ex ",branch=2,own=0")]).isSome
#guard [[(0, ex ""), (9, ex "")], [(0, ex ""), (0, ex ",branch=2")], [(0, ex ""), (9, ex ",branch=2,L=0")], [(0, ex ""), (9, ex ",branch=2,net=2")], [(1, ex "")], [(0, ex "" 512)], [],
  [(0, ex ""), (9, ⟨"dQuad=9,m=8,ts=1,K=16384,r=2,sc=2,two=0,lag=511,C=4,branch=2", "", 1024⟩)], [(0, ex ""), (9, ex ",branch=2"), (11, ex "")]].all (table? · |>.isNone)
#print axioms table_ok
end CompiledCircuits
