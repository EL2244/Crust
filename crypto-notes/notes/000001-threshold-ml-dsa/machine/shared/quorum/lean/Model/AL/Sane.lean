import Model.AL.Stmt
import Model.PG.C
/-! What the parties need of the answers. -/
namespace E2E.AL
open MM Fields Classical Skel E2E.AD

def SaneStepA (h : VHA) : VQA → VAA → Prop
  | .q x _, .a a => SaneStep (flat h) x a
  | .corruption .., .opened .. => True
  | _, _ => False
def SaneA (G : End) (E : Env) (nC : Nat) (cap : Caps) (S : Sys VQA VAA) : Prop :=
  ∃ I : VHA → S.σ → Prop, (∀ s, S.init.Supp s → I [] s) ∧ ∀ h s q r, I h s → LegalA G E nC cap h q → (S.step s q).Supp r →
    SaneStepA h q r.1 ∧ I ((q, r.1) :: h) r.2
def StmtA1 : Prop := ∀ G E nC cap, SaneA G E nC cap (vaultSysA G E engA cap.run)
/-- A cost that is small on the calls of place i of run n. -/
structure Cheap (c : VQ → Nat) (a b n : Nat) (i : Id) : Prop where
  hash : ∀ x, c (.hash x) ≤ a
  encResp : ∀ I x, c (.encResp n i I x) ≤ a * max 268 (PG.shutLen x) + b
  form : ∀ w, c (.form n i w) ≤ b
  store : ∀ p k d, c (.store n i p k d) ≤ b
  reply : ∀ x, c (.reply n i x) ≤ b
  fin : c (.fin n i) ≤ b
/-- The commands that can open a run. -/
def Opens' : Cmd → Prop | .first .. => True | .peek .. => True | _ => False
/-- The process that a command moves, if it acts. -/
def Acts (U : Setup) (s : World) (P : Proc) : Cmd → Prop
  | .reply h _ => s.procs[h]? = some P ∧ P.dead = false
  | .fin h => s.procs[h]? = some P ∧ P.dead = false
  | .say h _ => s.procs[h]? = some P ∧ (U.com P.p.1).cor P.p.2 = false
  | _ => False
def StmtWalk : Prop := ∀ (U : Setup) (cap : Caps) (E : Env) (named : Bool) (s : World) (x : Cmd) (c : VQ → Nat) (a b : Nat), ¬ Opens' x →
  (∀ y, c (.hash y) ≤ a) → (∀ P n ns, Acts U s P x → P.run = some (n, ns) → Cheap c a b n P.i) →
  PG.BI c (fun r => r.2.runs = s.runs) (ctrl1 U cap E named s x) (a * x.isHash + (384 * a + 2 * b) * x.isMsg)

end E2E.AL
