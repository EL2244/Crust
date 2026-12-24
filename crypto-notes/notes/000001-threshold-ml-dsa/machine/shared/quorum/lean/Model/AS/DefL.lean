import Model.AL.Stmt
import Model.SKC.DefL
/-! Consistency over ideal channels, with adaptive corruption. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel E2E E2E.RO E2E.AL E2E.AD E2E.SKC

def Stands (U : Setup) (s : World) (P : Proc) : Prop := ∀ n ns r, P.run = some (n, ns) → s.runs[n]? = some r → (U.par r.hd).C P.i = false
/-- Once a place that is not corrupted has taken the Sum of round 24 of a key generation, all such places have taken it. -/
def Level (U : Setup) (s : World) : Prop :=
  ∀ P ∈ s.procs, ∀ n ns cs, Stands U s P → P.run = some (n, ns) → P.hd.kind = .keygen → P.cs = some cs → 23 ≤ cs.length →
    ∀ j ∈ (U.par P.hd).hon (U.par P.hd).S, ∃ Q ∈ s.procs, ∃ ns' cs', Q.run = some (n, ns') ∧ Q.i = j ∧ Q.cs = some cs' ∧ cs.take 23 <+: cs'
def isCor : CmdA → Prop | .corrupt .. => True | _ => False
noncomputable def ctrlB (cap : Caps) (E : Env) (s : (Setup × World) × Lb) : CmdA ⊕ Nat × Y → Prog VQA VAA (AnsA × ((Setup × World) × Lb))
  | .inl q => if isCor q ∧ ¬ Level s.1.1 s.1.2 then Prog.fail else (ctrlA cap E false s.1 q).map fun r => (r.1, (r.2, s.2))
  | .inr e => if Fixed s.1.2 e.1 then Prog.fail else .ret (.a (.out .quiet), (s.1, label s.2 e.1 e.2))
noncomputable def ctrlL (cap : Caps) (E : Env) (s : ((Setup × World) × Lb) × TieTab) :
    (CmdA ⊕ Nat × Y) ⊕ TK → Prog VQA VAA ((AnsA ⊕ VB) × (((Setup × World) × Lb) × TieTab))
  | .inl q => (ctrlB cap E s.1 q).map fun r => (.inl r.1, (r.2, s.2))
  | .inr c => .coin (lazy (univ VB) s.2 c) fun r => .ret (.inr r.1, (s.1, r.2))
/-- The world with the processes of places that are not corrupted. -/
noncomputable def standing (U : Setup) (s : World) : World := { s with procs := s.procs.filter (Stands U s ·) }
abbrev AdvL := Env → Prog ((CmdA ⊕ Nat × Y) ⊕ TK) (AnsA ⊕ VB) Unit
noncomputable def failL (U : Setup) (cap : Caps) (A : AdvL) (S : Sys NQ EA) : Rat :=
  envLaw.E fun E => ((((A E).via (ctrlL cap E) (((U, {}), fun _ => none), [])).via (vaultA .one E) .init).out (lowA S cap.run)).Pr fun r =>
    let z := r.1.2.1.1
    decide (Tied z.1 (standing z.1 z.2) r.1.2.1.2 r.1.2.2 ∧ ¬ Consistent z.1 E z.2 r.2)
def StmtL : Prop := ∀ (U : Setup) (nC : Nat) (cap : Caps) (A : AdvL) (q : Nat), Sets U nC → (∀ E, Prog.Budget isR (A E) q) →
  failL U cap A engA ≤ cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384) + cap.kg * (1 / 2 ^ 258 + q / 2 ^ 407)

end E2E.AS
