import Model.AL.Legal
import Model.PG.CSim
/-! Hops A, E and the budgets of the parties. Order: A on the true runs, E under the guard, then the sum over j. -/
namespace E2E.AL
open MM Fields Classical Skel E2E.AD

/-- nC bounds the number of sets to which the corrupt set of a committee may grow. -/
def Sets (U : Setup) (nC : Nat) : Prop := ∀ d, UB.B (U.com d).N ((U.com d).f - ((U.com d).parties.filter (U.com d).cor).length) ≤ nC
def WonSome (cap : Caps) (h : VHA) : Prop := ∃ j, j < cap.kg ∧ WonA j h
def StmtA : Prop := ∀ (G : End) (U : Setup) (nC : Nat) (cap : Caps) (named : Bool) (E : Env) (A : AdvA (Key × Bytes × Bytes)), Sets U nC →
  ((progA U cap named A (forgedA G) E).out (vaultSysA G E engA cap.run)).Pr id ≤
    valA G E nC cap (vaultSysA G E engA cap.run) (WonSome cap) (progA U cap named A (forgedA G) E)
/-- S is the ideal run. -/
def StmtEA (S : Sys NQ EA) : Prop := ∀ (G : End) (E : Env) (nC : Nat) (cap : Caps) (W : VHA → Prop) (α : Type) (T : Prog VQA VAA α),
  valA G E nC cap (vaultSysA G E engA cap.run) W T ≤ valA G E nC cap (vaultSysA G E S cap.run) W T + cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384)
def StmtSum : Prop := ∀ (G : End) (E : Env) (nC : Nat) (cap : Caps) (S : Sys VQA VAA) (α : Type) (T : Prog VQA VAA α),
  valA G E nC cap S (WonSome cap) T ≤ Skel.lsum (List.range cap.kg) fun j => wonA G E nC cap S j T
/-- Calls of H, with those for a string; and all other calls but the last. -/
def VQA.isHash : VQA → Nat | .q (.hash _) _ => 1 | .q (.encResp _ _ _ x) _ => max 268 (PG.shutLen x) | _ => 0
def VQA.isMsg : VQA → Nat | .q (.hash _) _ => 0 | .q (.forge ..) _ => 0 | .q (.guess ..) _ => 0 | _ => 1
def StmtC : Prop := ∀ (G : End) (U : Setup) (cap : Caps) (named : Bool) (E : Env) (A : AdvA (Key × Bytes × Bytes)) (qH qM : Nat),
  Prog.Budget CmdA.isHash (A E) qH → Prog.Budget CmdA.isMsg (A E) qM →
    Prog.Budget VQA.isHash (progA U cap named A (forgedA G) E) (qH + 384 * qM) ∧
    Prog.Budget VQA.isMsg (progA U cap named A (forgedA G) E) (2 * qM)

end E2E.AL
