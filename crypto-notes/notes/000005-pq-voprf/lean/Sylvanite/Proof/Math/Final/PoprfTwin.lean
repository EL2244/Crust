import Sylvanite.Proof.Math.Final.World
import Sylvanite.Proof.Math.Final.Early
import Sylvanite.Proof.Math.Final.Played
import Sylvanite.Proof.Math.Final.TransferVia
import Sylvanite.Spec.Final.Sylvanite
/-!
Rewritten hash queries: their query bounds and costs, and the real world, the ideal world and the POPRF advantage
under rewriting.
-/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}

section rewrite
variable {G : Type} {RG : G → Type} (n : ∀ q, Comp Q R (R q)) {A : M.Adv G RG α}

theorem Model.Hashes.rewrite (hn : ∀ q, (n q).QBound 1) {m} (h : Hashes A m) :
    Hashes (rewrite n A) m := by
  refine Cost.subst ?_ h
  rintro ((e | q) | q)
  exacts [Cost.ask .., Hashes.hon (hn q), Cost.ask ..]

theorem Model.Calls.rewrite {w m} (h : Calls A w m) : Calls (rewrite n A) w m := by
  refine Cost.subst ?_ h
  rintro ((e | q) | q)
  exacts [Cost.ask .., Calls.alone .., Cost.ask ..]

/-- A weight on the classical hash queries of an adversary. -/
abbrev onHash (M : Model Q R) (G : Type) (w : Q → ℕ) : (M.E ⊕ Q) ⊕ G → ℕ :=
  Sum.elim (Sum.elim (fun _ => 0) w) fun _ => 0

theorem cost_alone_hon {w : Q → ℕ} {c : Comp Q R α} {m} (h : c.Cost w m) :
    (alone (hon c) : M.Adv G RG α).Cost (onHash M G w) m :=
  Cost.subst (w := Sum.elim (fun _ => 0) w)
    (fun q => Cost.ask (R := SumR (SumR M.RE R) RG) (w := onHash M G w) (.inl q))
    (Cost.subst (fun q => Cost.ask (R := SumR M.RE R) (w := Sum.elim (fun _ => 0) w) (.inr q)) h)

theorem rewrite_avoids {w : Q → ℕ} (hn : ∀ q, (n q).Cost w 0) (A : M.Adv G RG α) :
    (rewrite n A).Cost (onHash M G w) 0 := by
  refine Cost.subst (w := fun _ => 0) ?_ (Cost.zero A)
  rintro ((e | q) | q)
  exacts [Cost.ask .., cost_alone_hon (hn q), Cost.ask ..]

theorem serve_rewrite {ok σ} (hM : M.Pointwise ok) (hn : ∀ H, ok H → ∀ q, Gives H (n q) (H q))
    (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG α) (s : σ) :
    M.run (serve h (rewrite n A) s) = M.run (serve h A s) := by
  refine hM.run_eq fun H hH τ e t => ?_
  rw [at_run, at_run, serve, serve, rewrite, sim_subst, run_sim, run_sim]
  congr 3; funext q s
  rcases q with (e' | q) | q
  · exact congrArg (fun c => (Comp.run _ c _).map _) (sim_ask ..)
  · refine congrArg (PMF.map _) ?_
    refine (congrArg (Comp.run _ · _) (serve_alone (M := M) h _ s.1)).trans ?_
    refine (run_map ..).trans (Eq.trans ?_ (run_map ..).symm)
    rw [at_hon, show (n q).eval H = _ from hn H hH q, PMF.pure_map]
    exact congrArg _ (run_ask (M.at H e t).step (.inr q) s.2).symm
  · exact congrArg (fun c => (Comp.run _ c _).map _) (sim_ask ..)
end rewrite

namespace Scheme
variable {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim}
  {A : M.Adv Srv (Srv.Ans Leak) α} {qH qK qU qE qF qV qS qN : ℕ}

theorem SrvBound.rewrite {n : ∀ q, Comp Q R (R q)} (hn : ∀ q, (n q).QBound 1)
    (h : SrvBound A qH qK qU qE qF qV qS qN) : SrvBound (rewrite n A) qH qK qU qE qF qV qS qN :=
  ⟨h.hash.rewrite n hn, h.key.rewrite n, h.upkeep.rewrite n, h.eval.rewrite n, h.value.rewrite n,
    h.check.rewrite n, h.session.rewrite n, h.finish.rewrite n⟩

theorem real_rewrite {ok} (hM : M.Pointwise ok) {n : ∀ q, Comp Q R (R q)}
    (hn : ∀ H, ok H → ∀ q, Gives H (n q) (H q)) (A : M.Adv Srv (Srv.Ans Leak) α) :
    S.real (rewrite n A) = S.real A := by
  rw [real, real, run_map', run_map', serve_rewrite n hM hn]

theorem ideal_after {Q' R'} {M' : Model Q' R'} (Y : Simulator M M' Leak) (n : ∀ q, Comp Q R (R q))
    (A : M.Adv Srv (Srv.Ans Leak) α) : S.ideal (Y.after n) A = S.ideal Y (rewrite n A) := by
  rw [ideal, ideal, rewrite, sim_subst]; congr 3; funext q s
  rcases q with (e | q) | q
  · exact (sim_ask ..).symm
  · exact (idealStep_hon S Y (n q) s).symm
  · refine Eq.trans ?_ (sim_ask (S.idealStep Y) (.inr q) s).symm
    cases q <;> rfl

theorem poprfAdv_after {ok Q' R'} {M' : Model Q' R'} (hM : M.Pointwise ok)
    (Y : Simulator M M' Leak) {n : ∀ q, Comp Q R (R q)}
    (hn : ∀ H, ok H → ∀ q, Gives H (n q) (H q)) (A : M.Adv Srv (Srv.Ans Leak) Bool) :
    S.poprfAdv (Y.after n) A = S.poprfAdv Y (rewrite n A) := by
  rw [poprfAdv, poprfAdv, ideal_after, real_rewrite hM hn]

end Scheme

end Sylvanite.Final
