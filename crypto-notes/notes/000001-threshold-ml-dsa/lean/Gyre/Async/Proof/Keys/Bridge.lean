import Gyre.Async.Proof.Arith.Calls
import Gyre.Async.Proof.Circuit.Base
import Gyre.Async.Proof.Keys.LevelStep
open Gyre.Async.Arith Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Game.Level
open Gyre.Async.Arith Gyre.Async.Circuit Classical
variable {α β : Type} {H : Bytes → Common.Out}

def Same (s : Circuit.State) (s' : St) : Prop := s.attempts = s'.attempts ∧ s.msgs = s'.msgs ∧ s'.set = fun _ => none

attribute [local irreducible] next gives finish

theorem step_same {s : Circuit.State} {s' : St} (h : Same s s') (i : ℕ) {F : List Fq × Circuit.State → Coin.P β}
    {G : List Fq × St → Coin.P β} (hF : ∀ v s s', Same s s' → distH H (F (v, s)) = distH H (G (v, s'))) :
    distH H (s.step i >>= F) = distH H (s'.step i >>= G) := by
  simp only [State.step, St.step, hash_none h.2.2, bind_map_left, h.1]
  exact distH_bind_right fun r _ => hF _ _ _ ⟨rfl, h.2.1, h.2.2⟩

theorem respond_same (tr : Bytes) (A : Arith.Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (x : Call) {s : Circuit.State} {s' : St}
    (h : Same s s') {F : x.Reply × Circuit.State → Coin.P β} {G : x.Reply × St → Coin.P β}
    (hF : ∀ v s s', Same s s' → distH H (F (v, s)) = distH H (G (v, s'))) :
    distH H (Circuit.respond id tr (realFin A t s1) x s >>= F) =
      distH H (Arith.respond tr (fun s r mu => pure (finish A t s1 r mu, s)) x s' >>= G) := by
  cases x with
  | hash x =>
    simp only [Circuit.respond, Arith.respond, hash_none h.2.2, id, bind_map_left]
    exact distH_bind_right fun r _ => hF _ _ _ h
  | step i => exact step_same h i hF
  | message i m =>
    simp only [Circuit.respond, Arith.respond, hash_none h.2.2, id, h.1]
    rcases s'.attempts i with (_ | r) | _ | _
    case ret.some =>
      simp only [bind_assoc, pure_bind, realFin]
      refine distH_bind_right fun o _ => ?_
      refine Eq.trans (distH_bind_right fun l _ => ?_) (distH_drop _ _)
      refine step_same ?_ i hF
      exact ⟨rfl, congrArg _ h.2.1, h.2.2⟩
    all_goals exact hF _ _ _ h

theorem bridge (tr : Bytes) (A : Arith.Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (K : α → List Bytes → Coin.P β)
    (z : Coin.Prog Call Call.Reply α) : ∀ s s', Same s s' →
    distH H (z.serve (Circuit.respond id tr (realFin A t s1)) s >>= fun r => K r.1 r.2.msgs) =
      distH H (z.serve (Arith.respond tr fun s r mu => pure (finish A t s1 r mu, s)) s' >>= fun r => K r.1 r.2.msgs) := by
  induction z with
  | ret a => intro s s' h; simp only [serve_ret, ret_bind, h.2.1]
  | coin n k ih => intro s s' h; exact congrArg (PMF.bind _) (funext fun i => ih i s s' h)
  | ask x k ih =>
    intro s s' h
    simp only [serve_ask, bind_assoc]
    exact respond_same tr A t s1 x h fun v s s' h => ih v s s' h

open Top Gyre.Async.Arith.Top in
theorem noHash_prepare (A : Arith.Mat) : NoHash (prepare A) := by
  unfold prepare
  generalize @passing = pass
  revert pass
  as_aux_lemma =>
  intro pass
  have hp (b : ℕ → Vec 6 Fq) : ∀ n, NoHash (pairs b n) := fun n => by
    induction n with
    | zero => exact NoHash.pure _
    | succ n ih => exact ih.bind fun _ => (NoHash.product ..).bind fun _ => NoHash.pure _
  have hc (d : Vec 6 Fq) (u r4 : Vec 6 Fq) (ub b : ℕ → Vec 6 Fq) : NoHash (rounding d u r4 ub b) := by
    unfold rounding
    exact (NoHash.differ ..).bind fun _ => (NoHash.differ ..).bind fun _ => (NoHash.differ ..).bind fun _ =>
      (hp _ _).bind fun _ =>
      (NoHash.product ..).bind fun _ => (NoHash.product ..).bind fun _ => (NoHash.product ..).bind fun _ =>
      (NoHash.product ..).bind fun _ => (NoHash.product ..).bind fun _ => (NoHash.product ..).bind fun _ =>
      (NoHash.product ..).bind fun _ => (NoHash.product ..).bind fun _ => (NoHash.product ..).bind fun _ =>
      (NoHash.product ..).bind fun _ => (NoHash.product ..).bind fun _ => (NoHash.product ..).bind fun _ =>
      (NoHash.product ..).bind fun _ => (NoHash.product ..).bind fun _ => NoHash.pure _
  refine (NoHash.fresh _).bind fun a => (NoHash.fresh _).bind fun t => (NoHash.fresh _).bind fun l =>
    (NoHash.multiply ..).bind fun one => ?_
  dsimp only
  split
  swap
  · exact NoHash.pure _
  refine (NoHash.fresh _).bind fun _ => (NoHash.fresh _).bind fun _ => (NoHash.multiply ..).bind fun two => ?_
  split
  swap
  · exact NoHash.pure _
  refine (NoHash.multiply ..).bind fun test => ?_
  split
  swap
  · exact NoHash.pure _
  exact (NoHash.reveal _).bind fun d => (hc ..).bind fun _ => NoHash.pure _
end Gyre.Async.Game.Level
