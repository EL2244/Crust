import Model.AB.SimE
/-! Hop B and its budgets. -/
namespace E2E.AB
open MM Fields Classical Skel E2E.AD E2E.AL

def StmtBA : Prop := ∀ (X : Explain) (G : End) (E : Env) (nC : Nat) (cap : Caps) (j : Nat) (α : Type) (T : Prog VQA VAA α),
  wonA G E nC cap (vaultSysA G E (engV X) cap.run) j T ≤ AW.succFS cap.run E cap.blk (finishN G E) (simA X E j T)
def StmtBB : Prop := ∀ (X : Explain) (E : Env) (j : Nat) (α : Type) (T : Prog VQA VAA α) (a b : Nat),
  Prog.Budget VQA.isHash T a → Prog.Budget VQA.isMsg T b →
    Prog.Budget AW.QS.isHash (simA X E j T) a ∧ Prog.Budget AW.QS.isMsg (simA X E j T) b

end E2E.AB
