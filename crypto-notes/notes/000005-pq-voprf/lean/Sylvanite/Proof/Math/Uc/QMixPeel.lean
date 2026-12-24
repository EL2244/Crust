import Sylvanite.Proof.Math.Uc.QMixLeftDefs
import Sylvanite.Proof.Math.Uc.QPhysCost
import Sylvanite.Proof.Math.Uc.QMixCost
import Sylvanite.Proof.Math.Uc.QMixPass
import Sylvanite.Spec.Math.Quantum.PrfSimDefs
import Sylvanite.Proof.Math.Quantum.PrfGateDefs
import Sylvanite.Proof.Math.Quantum.PrfVal
import Sylvanite.Proof.Math.Quantum.PhysAlg
import Sylvanite.Proof.Math.Quantum.PrfServer
import Sylvanite.Proof.Math.Uc.QMixPassCopy
import Sylvanite.Spec.Math.Quantum.PrfTop
import Sylvanite.Proof.Math.Quantum.PrfExtCost
import Sylvanite.Proof.Math.Quantum.PrfOuter
import Sylvanite.Proof.Math.Uc.QDefs
import Sylvanite.Proof.Math.Quantum.PrfGateAt
/-! The peeled simulator is the simulator against an adversary that splits its queries. -/
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace Sylvanite.Final
open Quantum Model Uc Uc.Wrap
open Sylvanite.Comp hiding pure
variable {Q Q' G Leak α β σ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

/-- The part of a query that reads nothing. -/
noncomputable abbrev idle (q : Query R M) : Instr M.W :=
  Instr.perm (q.onB Option.isNone fun _ => Classical.arbitrary _)

noncomputable def peelStep : ∀ x : (Op R M ⊕ Q) ⊕ G,
    Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) (SumR (SumR OpR R) RG x)
  | .inl (.inl (.query q)) =>
    ask (Q := (Op R M ⊕ Q) ⊕ G) (R := SumR (SumR OpR R) RG) (.inl (.inl (.act (idle q)))) >>= fun _ =>
    ask (Q := (Op R M ⊕ Q) ⊕ G) (R := SumR (SumR OpR R) RG) (.inl (.inl (.query (q.part fun _ => true))))
  | x => ask x

/-- The adversary that applies this part itself. -/
noncomputable def peel (A : (qrom R M).Adv G RG α) : (qrom R M).Adv G RG α := Comp.subst peelStep A

theorem peel_hashes {A : (qrom R M).Adv G RG α} {n} (h : Model.Hashes A n) : Model.Hashes (peel A) n :=
  Cost.subst (by
    rintro (((I | q) | q) | g)
    exacts [Cost.ask _, Cost.query _ _ 1 fun _ => Cost.ask _, Cost.ask _, Cost.ask _]) h

theorem peel_calls {A : (qrom R M).Adv G RG α} {w n} (h : Calls A w n) : Calls (peel A) w n :=
  Cost.subst (by
    rintro (((I | q) | q) | g)
    exacts [Cost.ask _, Cost.query _ _ 0 fun _ => Cost.ask _, Cost.ask _, Cost.ask _]) h

theorem _root_.Sylvanite.Final.Uc.Wrap.SrvBound.peel {A : (qrom R M).Adv Srv (Srv.Ans Leak) α}
    {qH u qU qE qV qC} (h : SrvBound A qH u qU qE qV qC) : SrvBound (peel A) qH u qU qE qV qC :=
  ⟨peel_hashes h.hash, peel_calls h.key, peel_calls h.upkeep, peel_calls h.eval, peel_calls h.value,
    peel_calls h.check, peel_calls h.session⟩

theorem perm_split (q : Query R M) (H) (ψ : Ket M.W) :
    (ψ.perm (q.onB Option.isNone fun _ => Classical.arbitrary _)).perm ((q.part fun _ => true).σ H) =
      ψ.perm (q.σ H) := by
  have : (q.onB Option.isNone fun _ => Classical.arbitrary _).trans ((q.part fun _ => true).σ H) = q.σ H :=
    Equiv.ext fun w => by
      simp only [Equiv.trans_apply, Query.part]
      rw [q.onB_apply (·.any _), q.at_onB, q.onB_apply]
      cases e : q.at' w with
      | none => simpa using q.reads _ _ w (by simp [e])
      | some c => simp
  rw [← this]; rfl

theorem serve_peel (h : ∀ g, σ → Comp Q R (RG g × σ)) (A : (qrom R M).Adv G RG α) (s : σ) :
    (qrom R M).run (serve h (peel A) s) = (qrom R M).run (serve h A s) := by
  rw [Local.serve_eq, Local.serve_eq]
  refine qrom_congr fun H => ?_
  erw [evalAt_serve, evalAt_serve, peel, run_subst]
  congr 2
  funext x t
  rcases x with ((I | q) | q) | g
  case inl.inl.query =>
    simp only [peelStep, run_bind, run_ask, Local.both, opAt, idle, born_perm, PMF.pure_map,
      PMF.pure_bind, perm_split]
  all_goals exact run_ask ..

theorem Scheme.real_peel (S : Scheme Q R Leak) (A : (qrom R M).Adv Srv (Srv.Ans Leak) α) :
    S.real (peel A) = S.real A := by
  unfold Scheme.real
  rw [run_map', run_map', serve_peel]

theorem _root_.Sylvanite.Comp.Leaves.congr {X : Type} {RX : X → Type} {p : α → Prop} {c : Comp X RX α}
    (h : c.Leaves p) {k k' : α → Comp X RX β} (e : ∀ a, p a → k a = k' a) : c >>= k = c >>= k' := by
  induction h with
  | pure a => exact e _ a
  | query _ ih => exact congrArg (Comp.query _) (funext ih)
  | sample _ ih => exact congrArg (Comp.sample _) (funext ih)

theorem _root_.Sylvanite.Comp.Leaves.substP {X Y : Type} {RX : X → Type} {RY : Y → Type} {p : α → Prop}
    {c : Comp X RX α} (h : c.Leaves p) (g : ∀ x, Comp Y RY (RX x)) : (c.subst g).Leaves p := by
  induction h with
  | pure a => exact .pure a
  | query _ ih => exact .bind _ ih
  | sample _ ih => exact .sample ih

section
variable [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)] {X : QSim R R' M Leak}

theorem exec_bind' (cs) (c : Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') α)
    (k : α → Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') β) (ψ) :
    X.exec cs (c >>= k) ψ = X.exec cs c ψ >>= fun o => X.exec cs (k o.1) o.2 :=
  (congrArg (Comp.subst simAsk) (sim_bind ..)).trans (subst_bind ..)

theorem peel_query (hw : Left.Calm X) (q : Query R M) (s) :
    X.peel.simulator.step (.inl (.inl (.query q))) s =
      X.simulator.step (.inl (.inl (.act (idle q)))) s >>= fun o =>
        X.simulator.step (.inl (.inl (.query (q.part fun _ => true)))) o.2 := by
  refine (congrArg _ (exec_bind' (X := X) ..)).trans ((map_bind ..).trans
    (Eq.trans ?_ (bind_assoc' ..).symm))
  refine (((hw s.1).sim _ s.2).substP simAsk).congr fun o e => ?_
  refine (congrArg _ (exec_bind' (X := X) ..)).trans ((map_bind ..).trans
    (Eq.trans ?_ (bind_map_left ..).symm))
  rw [show X.peel.corrupt s.1 = X.corrupt o.1 from e.symm]
  rfl

theorem Scheme.ideal_peel (hw : Left.Calm X) (S : Scheme Q R Leak) (A : (qrom R M).Adv Srv (Srv.Ans Leak) α) :
    S.ideal X.simulator (peel A) = S.ideal X.peel.simulator A := by
  unfold Scheme.ideal
  refine congrArg (fun c => (rom Q' R').run (Prod.fst <$> c)) ((sim_subst ..).trans ?_)
  congr 1
  funext x s
  rcases x with ((I | q) | q) | g
  · exact sim_ask ..
  · refine (sim_bind ..).trans ?_
    simp only [sim_ask, Scheme.idealStep, Scheme.simStep, peel_query hw, serve]
    generalize X.simulator.step (.inl (.inl (.act (idle q)))) s.2.1 = c
    erw [sim_bind]
    simp only [map_bind, bind_map_left]
    rfl
  · exact sim_ask ..
  · exact (sim_ask ..).trans (by cases g <;> rfl)

end

end Sylvanite.Final
