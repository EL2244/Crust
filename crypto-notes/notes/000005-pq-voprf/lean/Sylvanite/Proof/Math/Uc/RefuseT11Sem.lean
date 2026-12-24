import Sylvanite.Proof.Math.Uc.Ghost
import Sylvanite.Proof.Math.Uc.Fixed
/-! The ghost and the desk as oracles under a fixed hash function. -/
open ENNReal
namespace Sylvanite.Final.Uc.T11
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {H : Q → A} {α β : Type}

set_option linter.unusedSectionVars false

abbrev Tab (Q O F : Type) := Log (Name Q F) fun _ => O

variable (P H) in
/-- Named outputs come from the table. -/
noncomputable def rq : RQ Q (Name Q F) → Tab Q O F → PMF (A × Tab Q O F)
  | .plain q, t => PMF.pure (H q, t)
  | .named q n, t => (ro (unif fun _ => O) n t).map fun o => (P.split.symm (o.1, (P.split (H q)).2), o.2)

theorem eval_inside (c : RProg Q (Name Q F) A α) (t : Tab Q O F) :
    ((c.subst (RQ.semB P.split)).sim (keepL (ro (unif fun _ => O))) t).eval H = c.run (rq P H) t := by
  rw [eval_sim, run_subst]; congr 1; funext x t
  cases x <;> simp [RQ.semB, keepL, rq, PMF.pure_map]
  rfl

theorem run_gplain (c : Comp Q (fun _ => A) α) (t : Tab Q O F) :
    (gplain c).run (rq P H) t = (c.eval H).map (·, t) := by
  rw [gplain, run_subst, ← eval_eq_run]; simp [rq]

abbrev BQ (Q A F : Type) [DecidableEq Q] [Fintype A] [Nonempty A] := ((Rom Q A).E ⊕ Q) ⊕ Op Q F
abbrev BR (Q A O F Leak : Type) [DecidableEq Q] [Fintype A] [Nonempty A] : BQ Q A F → Type :=
  SumR (SumR (Rom Q A).RE fun _ => A) (Op.Ans A O Leak)

variable (U bytes H) in
noncomputable def hL (q : BQ Q A F) (s : Ghost C F × Tab Q O F) :
    PMF (BR Q A O F Leak q × (Ghost C F × Tab Q O F)) :=
  compose (ghostStep U bytes) (rq P H) q s

abbrev Cl (C : S.ClientSim) := Final.Clients S.CK ((S.CK × Bytes × List Bytes) × C.St)

/-- The simulated clients. -/
noncomputable def scl (C : S.ClientSim) (q : Cli (List Bytes)) (s : Cl C) :
    Comp Q (fun _ => A) (q.Ans Leak × Cl C) := (S.simulated C false).clients ⊤ q s

variable (C H) in
noncomputable def dq : ∀ q : ((Rom Q A).E ⊕ Q) ⊕ (Srv ⊕ Cli (List Bytes)), S.Servers × Cl C →
    PMF (SumR (SumR (Rom Q A).RE fun _ => A) (SumR (Srv.Ans Leak) (Cli.Ans Leak)) q × (S.Servers × Cl C))
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), s => PMF.pure (H q, s)
  | .inr q, s => (both S.servers (scl C) q s).eval H

theorem eval_serve (c : DProg Q A Leak α) (s : S.Servers × Cl C) :
    (Model.plain (serve (both S.servers (scl C)) c s)).eval H = c.run (dq C H) s := by
  refine (congrArg (Comp.eval H) (subst_sim ..)).trans ((eval_sim ..).trans ?_)
  congr 1; funext x s
  rcases x with (e | q) | q
  · exact e.elim
  · rfl
  · exact congrArg (Comp.eval H) (plain_hon _)

theorem dq_pub (c : Comp Q (fun _ => A) α) (s : S.Servers × Cl C) :
    (pub c : DProg Q A Leak α).run (dq C H) s = (c.eval H).map (·, s) := by
  rw [pub, alone, hon, subst_subst, run_subst, ← eval_eq_run]; simp [dq]

theorem dq_srv (q : Srv) (s : S.Servers × Cl C) : (srv q : DProg Q A Leak _).run (dq C H) s =
    ((S.servers q s.1).eval H).map fun o => (o.1, o.2, s.2) := by
  simp [srv, call, dq, both]

theorem dq_cli (q : Cli (List Bytes)) (s : S.Servers × Cl C) : (cli q : DProg Q A Leak _).run (dq C H) s =
    ((scl C q s.2).eval H).map fun o => (o.1, s.1, o.2) := by
  simp [cli, call, dq, both]

variable (U bytes H) in
noncomputable def hR (q : BQ Q A F) (s : Desk Q O F × S.Servers × Cl C) :
    PMF (BR Q A O F Leak q × (Desk Q O F × S.Servers × Cl C)) :=
  compose (wrapH (desk P bytes U.tools)) (dq C H) q s

theorem hL_hash (q : Q) (s) : hL U bytes H (.inl (.inr q)) s = PMF.pure (H q, s) := by
  simp [hL, compose, ghostStep, rq, PMF.pure_map]

theorem hR_hash (q : Q) (s) : hR U bytes H (.inl (.inr q)) s = PMF.pure (H q, s) := by
  simp [hR, compose, wrapH, alone, dq, PMF.pure_map]

theorem hL_op (q : Op Q F) (s) : hL U bytes H (.inr q) s =
    ((ghost U bytes q s.1).run (rq P H) s.2).map fun o => (o.1.1, o.1.2, o.2) := rfl

theorem hR_op (q : Op Q F) (s) : hR U bytes H (.inr q) s =
    ((desk P bytes U.tools q s.1).run (dq C H) s.2).map fun o => (o.1.1, o.1.2, o.2) := rfl

end Sylvanite.Final.Uc.T11
