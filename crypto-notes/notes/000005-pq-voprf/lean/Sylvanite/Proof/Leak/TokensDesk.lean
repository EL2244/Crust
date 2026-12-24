import Sylvanite.Spec.Traced.TokensDesk
import Sylvanite.Proof.Leak.TokensCoins
/-! The client object of desk.rs, through which untranslated code runs the token client. -/
open sylvanite_tokens sylvanite_core.Shipped Aeneas Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sylvanite.Leak
theorem NI.core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual {α ε : Type} {R : Rel α} {a b : core.result.Result core.convert.Infallible ε} (h : RRes Top Eq a b) :
    J (RRes R Eq) (Std.core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame ε) a)
      (Prim.core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame ε) a)
      (Std.core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame ε) b)
      (Prim.core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame ε) b) := by
  rcases a with ⟨⟨⟩⟩ | a; rcases b with ⟨⟨⟩⟩ | b
  simp only [Std.core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok]
  exact J.ok rfl h
theorem OK.core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual {α ε : Type} {a b : core.result.Result core.convert.Infallible ε} :
    Ok (Std.core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame ε) a) (Std.core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame ε) b) :=
  Ok.ofTotal _ (by rcases b with ⟨⟨⟩⟩ | b; exact ⟨.Err b, by simp [Std.core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]⟩)
end Sylvanite.Leak
namespace Sylvanite.Leak.Plain.Tokens
open Sylvanite.Leak.Tokens
sim_theorem desk_open : SimulatesTo (X := accept.Config × Array U8 32#usize × U8 × Bytes)
  (fun (c, k, op, s) => (c, op, s))
  (okView desk)
  (fun (c, k, op, s) => desk.open inst c k op s)
  (fun (c, k, op, s) => Of.sylvanite_tokens.desk.open.tr inst traces c k op s)
  (fun (c, k, op, s) => Of.sylvanite_tokens.desk.open.sim inst traces sims c k op s)
sim_theorem desk_answers : SimulatesTo (X := desk.Desk Key State × U64 × Bool × Slice U8 × Slice U8 × Slice U8)
  (fun (d, st, r, u, n, s) => (desk d, st, r, u, n, s))
  (id)
  (fun (d, st, r, u, n, s) => desk.answers d st r u n s)
  (fun (d, st, r, u, n, s) => Of.sylvanite_tokens.desk.answers.tr d st r u n s)
  (fun (d, st, r, u, n, s) => Of.sylvanite_tokens.desk.answers.sim d st r u n s)
sim_theorem desk_start : SimulatesTo (X := desk.Desk Key State × Slice U8 × U64)
  (fun (d, f, now) => (desk d, f, now))
  (turn)
  (fun (d, f, now) => desk.start inst d f now)
  (fun (d, f, now) => Of.sylvanite_tokens.desk.start.tr inst traces d f now)
  (fun (d, f, now) => Of.sylvanite_tokens.desk.start.sim inst traces sims d f now)
sim_theorem desk_nonces : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × Usize × Option Bytes × U64)
  (fun (c, m, t, e, s, k, p, d, n, x, now) => (c, m, t, engine e, s, k, plan p, d, n, x.map lenV, now))
  (turn)
  (fun (c, m, t, e, s, k, p, d, n, x, now) => desk.inner inst ⟨⟨c, m, .Nonces p d, t, e⟩, s, k, .Random n⟩ x now)
  (fun (c, m, t, e, s, k, p, d, n, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .Nonces p d, t, e⟩, s, k, .Random n⟩ x now)
  (fun (c, m, t, e, s, k, p, d, n, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .Nonces p d, t, e⟩, s, k, .Random n⟩ x now)
sim_theorem desk_blind : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec Bytes × alloc.vec.Vec Bytes × Bytes × Option Bytes × U64)
  (fun (c, m, t, e, s, k, p, d, ns, rs, xs, i, x, now) => (c, m, t, engine e, s, k, plan p, d, lenV ns, lens rs, lens xs, i, x.map lenV, now))
  (turn)
  (fun (c, m, t, e, s, k, p, d, ns, rs, xs, i, x, now) => desk.inner inst ⟨⟨c, m, .Blind p d ns rs, t, e⟩, s, k, .Blind xs i⟩ x now)
  (fun (c, m, t, e, s, k, p, d, ns, rs, xs, i, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .Blind p d ns rs, t, e⟩, s, k, .Blind xs i⟩ x now)
  (fun (c, m, t, e, s, k, p, d, ns, rs, xs, i, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .Blind p d ns rs, t, e⟩, s, k, .Blind xs i⟩ x now)
sim_theorem desk_finalize : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 num(digestBytes)#usize) × alloc.vec.Vec Bytes × Usize × Bytes × Option Bytes × U64)
  (fun (c, m, t, e, s, k, p, d, ns, ys, rs, i, r, x, now) => (c, m, t, engine e, s, k, plan p, d, lenV ns, lenV ys, rs, i, r, x.map lenV, now))
  (turn)
  (fun (c, m, t, e, s, k, p, d, ns, ys, rs, i, r, x, now) => desk.inner inst ⟨⟨c, m, .Finalize p d ns ys rs i, t, e⟩, s, k, .Finalize r⟩ x now)
  (fun (c, m, t, e, s, k, p, d, ns, ys, rs, i, r, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .Finalize p d ns ys rs i, t, e⟩, s, k, .Finalize r⟩ x now)
  (fun (c, m, t, e, s, k, p, d, ns, ys, rs, i, r, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .Finalize p d ns ys rs i, t, e⟩, s, k, .Finalize r⟩ x now)
sim_theorem desk_key_check : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × Bytes × Bytes × Bytes × Option Bytes × U64)
  (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => (c, m, t, engine e, s, k, plan p, d, l, lenV y, lenV z, x.map lenV, now))
  (turn)
  (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => desk.inner inst ⟨⟨c, m, .KeyCheck p d l, t, e⟩, s, k, .Check y z⟩ x now)
  (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .KeyCheck p d l, t, e⟩, s, k, .Check y z⟩ x now)
  (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .KeyCheck p d l, t, e⟩, s, k, .Check y z⟩ x now)
sim_theorem desk_key_seal : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × Bytes × Bytes × Bytes × Option Bytes × U64)
  (fun (c, m, t, e, s, k, p, d, l, u, y, x, now) => (c, m, t, engine e, s, k, plan p, d, l, u, lenV y, x.map lenV, now))
  (turn)
  (fun (c, m, t, e, s, k, p, d, l, u, y, x, now) => desk.inner inst ⟨⟨c, m, .KeySeal p d l u, t, e⟩, s, k, .Seal y⟩ x now)
  (fun (c, m, t, e, s, k, p, d, l, u, y, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .KeySeal p d l u, t, e⟩, s, k, .Seal y⟩ x now)
  (fun (c, m, t, e, s, k, p, d, l, u, y, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .KeySeal p d l u, t, e⟩, s, k, .Seal y⟩ x now)
sim_theorem desk_key_load : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × Bytes × Bytes × Bytes × Option Bytes × U64)
  (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => (c, m, t, engine e, s, k, plan p, d, l, y, z, x.map lenV, now))
  (turn)
  (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => desk.inner inst ⟨⟨c, m, .KeyOld p d l, t, e⟩, s, k, .Load y z⟩ x now)
  (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .KeyOld p d l, t, e⟩, s, k, .Load y z⟩ x now)
  (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .KeyOld p d l, t, e⟩, s, k, .Load y z⟩ x now)
sim_theorem desk_key_again : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × Bytes × Bytes × Bytes × Option Bytes × U64)
  (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => (c, m, t, engine e, s, k, plan p, d, l, y, z, x.map lenV, now))
  (turn)
  (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => desk.inner inst ⟨⟨c, m, .KeyOld p d l, t, e⟩, s, k, .Validate y z⟩ x now)
  (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .KeyOld p d l, t, e⟩, s, k, .Validate y z⟩ x now)
  (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .KeyOld p d l, t, e⟩, s, k, .Validate y z⟩ x now)
sim_theorem desk_key_new : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × Bytes × Bytes × Bytes × Bytes × Option Bytes × U64)
  (fun (c, m, t, e, s, k, p, d, l, u, y, z, x, now) => (c, m, t, engine e, s, k, plan p, d, l, u, y, z, x.map lenV, now))
  (turn)
  (fun (c, m, t, e, s, k, p, d, l, u, y, z, x, now) => desk.inner inst ⟨⟨c, m, .KeyNew p d l u, t, e⟩, s, k, .Validate y z⟩ x now)
  (fun (c, m, t, e, s, k, p, d, l, u, y, z, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .KeyNew p d l u, t, e⟩, s, k, .Validate y z⟩ x now)
  (fun (c, m, t, e, s, k, p, d, l, u, y, z, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .KeyNew p d l u, t, e⟩, s, k, .Validate y z⟩ x now)
/-! The caller's results: any state with a public event, and the states that read a wallet. -/
sim_theorem desk_resume : SimulatesTo (X := desk.Desk Key State × machine.Event × U64)
  (fun (d, ev, now) => (desk d, ev, now))
  (turn)
  (fun (d, ev, now) => desk.resume inst d ev now)
  (fun (d, ev, now) => Of.sylvanite_tokens.desk.resume.tr inst traces d ev now)
  (fun (d, ev, now) => Of.sylvanite_tokens.desk.resume.sim inst traces sims d ev now)
theorem mapV_some (g : alloc.vec.Vec record.Held) : mapV (fun x => some (stored x)) g = (mapV stored g).map some := by simp [mapV]
/-- In the stage PASS the event goes to the engine, unless it comes late. -/
theorem pass {X V : Type} {view : X → V} (d : X → desk.Desk Key State) (ev : X → machine.Event) (now : X → U64)
    (hs : ∀ x, (d x).clerk.stage = desk.PASS) (hv : ∀ x y, view x = view y → desk (d x) = desk (d y) ∧ now x = now y)
    (give : SimulatesTo view turn (fun x => desk.follow inst (d x) (.Give (ev x)) (now x))
      (fun x => Of.sylvanite_tokens.desk.follow.tr inst traces (d x) (.Give (ev x)) (now x))
      (fun x => Of.sylvanite_tokens.desk.follow.sim inst traces sims (d x) (.Give (ev x)) (now x))) :
    SimulatesTo view turn (fun x => desk.resume inst (d x) (ev x) (now x))
      (fun x => Of.sylvanite_tokens.desk.resume.tr inst traces (d x) (ev x) (now x))
      (fun x => Of.sylvanite_tokens.desk.resume.sim inst traces sims (d x) (ev x) (now x)) := by
  intro x y a e r
  obtain ⟨h, hn⟩ := hv x y e
  have g := give x y a e
  have hs := hs x
  beta_reduce at g r ⊢
  generalize d x = p, d y = q, now x = n, now y = n' at *
  obtain ⟨c, s, k, u⟩ := p; obtain ⟨c', s', k', u'⟩ := q
  simp only [desk, Prod.mk.injEq] at h hs
  obtain ⟨hc, rfl, rfl, hw⟩ := h; subst hn
  have i : desk.PASS ≠ desk.IDLE := by unfold desk.PASS desk.IDLE; decide
  have w : desk.PASS ≠ desk.WORK := by unfold desk.PASS desk.WORK; decide
  simp only [desk.resume, desk.heard, Of.sylvanite_tokens.desk.resume.tr, Of.sylvanite_tokens.desk.resume.sim, Of.sylvanite_tokens.desk.heard.tr,
    Of.sylvanite_tokens.desk.heard.sim, hs, i, w, if_false, if_true] at r ⊢
  split at r <;> rename_i l <;> simp only [l, if_false, if_true, bind_tc_ok, uncurry] at r ⊢
  · obtain rfl := Result.ok_injective r
    refine ⟨(.Fail .Store, ⟨c', s, { k with stage := desk.IDLE }, u'⟩), ?_, by simp [turn, desk, hc, hw]⟩
    simp [Of.sylvanite_tokens.desk.follow.tr, Of.sylvanite_tokens.desk.follow.sim, Tr.seq, Tr.after, Tr.call, Tr.arm, pubs, Sim.bind, Sim.call, Sim.arm,
      Sim.onTrace, Sim.prim, uncurry]
  · obtain ⟨b, hb, o⟩ := g r
    refine ⟨b, ?_, o⟩
    simp only [pubs] at hb
    simp [Tr.seq, Tr.after, Tr.call, Tr.arm, pubs, Sim.bind, Sim.call, Sim.arm, Sim.onTrace, Sim.prim, uncurry, hb]
sim_theorem desk_take_read_arm : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Action × machine.Plan × Bytes × U64)
  (fun (c, m, t, e, s, k, w, p, b, now) => (c, m, t, engine e, s, k, waits w, plan p, lenV b, now))
  (turn)
  (fun (c, m, t, e, s, k, w, p, b, now) => desk.follow inst ⟨⟨c, m, .TakeRead p, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Give (.Bytes b)) now)
  (fun (c, m, t, e, s, k, w, p, b, now) => Of.sylvanite_tokens.desk.follow.tr inst traces ⟨⟨c, m, .TakeRead p, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Give (.Bytes b)) now)
  (fun (c, m, t, e, s, k, w, p, b, now) => Of.sylvanite_tokens.desk.follow.sim inst traces sims ⟨⟨c, m, .TakeRead p, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Give (.Bytes b)) now)
theorem desk_take_read : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Action × machine.Plan × Bytes × U64)
  (fun (c, m, t, e, s, k, w, p, b, now) => (c, m, t, engine e, s, k, waits w, plan p, lenV b, now))
  (turn)
  (fun (c, m, t, e, s, k, w, p, b, now) => desk.resume inst ⟨⟨c, m, .TakeRead p, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
  (fun (c, m, t, e, s, k, w, p, b, now) => Of.sylvanite_tokens.desk.resume.tr inst traces ⟨⟨c, m, .TakeRead p, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
  (fun (c, m, t, e, s, k, w, p, b, now) => Of.sylvanite_tokens.desk.resume.sim inst traces sims ⟨⟨c, m, .TakeRead p, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now) :=
  pass (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Action × machine.Plan × Bytes × U64)
    (fun (c, m, t, e, s, k, w, p, b, now) => ⟨⟨c, m, .TakeRead p, t, e⟩, s, { k with stage := desk.PASS }, w⟩) (fun (c, m, t, e, s, k, w, p, b, now) => .Bytes b)
    (fun (c, m, t, e, s, k, w, p, b, now) => now) (fun _ => rfl) (fun _ _ h => by
      simp only [Prod.mk.injEq] at h; simp only [desk, client, Tokens.state, h, and_self]) desk_take_read_arm
sim_theorem desk_add_read_arm : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Action × machine.Plan × alloc.vec.Vec record.Held × Bytes × U64)
  (fun (c, m, t, e, s, k, w, p, g, b, now) => (c, m, t, engine e, s, k, waits w, plan p, mapV stored g, lenV b, now))
  (turn)
  (fun (c, m, t, e, s, k, w, p, g, b, now) => desk.follow inst ⟨⟨c, m, .AddRead p g, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Give (.Bytes b)) now)
  (fun (c, m, t, e, s, k, w, p, g, b, now) => Of.sylvanite_tokens.desk.follow.tr inst traces ⟨⟨c, m, .AddRead p g, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Give (.Bytes b)) now)
  (fun (c, m, t, e, s, k, w, p, g, b, now) => Of.sylvanite_tokens.desk.follow.sim inst traces sims ⟨⟨c, m, .AddRead p g, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Give (.Bytes b)) now)
theorem desk_add_read : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Action × machine.Plan × alloc.vec.Vec record.Held × Bytes × U64)
  (fun (c, m, t, e, s, k, w, p, g, b, now) => (c, m, t, engine e, s, k, waits w, plan p, mapV stored g, lenV b, now))
  (turn)
  (fun (c, m, t, e, s, k, w, p, g, b, now) => desk.resume inst ⟨⟨c, m, .AddRead p g, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
  (fun (c, m, t, e, s, k, w, p, g, b, now) => Of.sylvanite_tokens.desk.resume.tr inst traces ⟨⟨c, m, .AddRead p g, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
  (fun (c, m, t, e, s, k, w, p, g, b, now) => Of.sylvanite_tokens.desk.resume.sim inst traces sims ⟨⟨c, m, .AddRead p g, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now) :=
  pass (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Action × machine.Plan × alloc.vec.Vec record.Held × Bytes × U64)
    (fun (c, m, t, e, s, k, w, p, g, b, now) => ⟨⟨c, m, .AddRead p g, t, e⟩, s, { k with stage := desk.PASS }, w⟩) (fun (c, m, t, e, s, k, w, p, g, b, now) => .Bytes b)
    (fun (c, m, t, e, s, k, w, p, g, b, now) => now) (fun _ => rfl) (fun _ _ h => by
      simp only [Prod.mk.injEq] at h; simp only [desk, client, Tokens.state, mapV_some, h, and_self]) desk_add_read_arm
-- follow at ForgetRead, written out.
sim_theorem desk_forget_read_arm : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Action × Bytes × U64)
  (fun (c, m, t, e, s, k, w, b, now) => (c, m, t, engine e, s, k, waits w, lenV b, now))
  (turn)
  (fun (c, m, t, e, s, k, w, b, now) => (((do let p ← machine.forget_read (.Bytes b); Result.ok (p, m)) >>= uncurry fun x n => uncurry (fun p a => engine.enter ⟨c, n, .Idle, t, e⟩ p a) x) >>=
    uncurry fun a c1 => do
      let b ← engine.stale c1.began now
      if b = true then do
        let b1 ← engine.timed a c1.engine.drawn
        if b1 = true then engine.enter c1 .Idle (.Fail .Network) else Result.ok (a, c1)
      else Result.ok (a, c1)) >>=
    uncurry fun a2 c2 => desk.enter inst ⟨c2, s, { k with stage := desk.PASS }, w⟩ a2 now)
  (fun (c, m, t, e, s, k, w, b, now) => Tr.arm 1 (Tr.seq (Tr.call (Tr.seq (Tr.call (Tr.seq (Tr.call (Tr.arm 23 (Tr.seq (Tr.call (Of.sylvanite_tokens.machine.forget_read.tr (.Bytes b)))
      (machine.forget_read (.Bytes b)) fun p => [Ev.op]))) (do let p ← machine.forget_read (.Bytes b); Result.ok (p, m))
      (uncurry fun x n => uncurry (fun p a => Tr.call (Of.sylvanite_tokens.engine.enter.tr ⟨c, n, .Idle, t, e⟩ p a)) x)))
    ((do let p ← machine.forget_read (.Bytes b); Result.ok (p, m)) >>= uncurry fun x n => uncurry (fun p a => engine.enter ⟨c, n, .Idle, t, e⟩ p a) x)
    (uncurry fun a c1 => Tr.seq (Tr.call (Of.sylvanite_tokens.engine.stale.tr c1.began now)) (engine.stale c1.began now) fun b =>
      if b = true then Tr.arm 0 (Tr.seq (Tr.call (Of.sylvanite_tokens.engine.timed.tr a c1.engine.drawn)) (engine.timed a c1.engine.drawn)
        fun b1 => if b1 = true then Tr.arm 0 (Tr.call (Of.sylvanite_tokens.engine.enter.tr c1 .Idle (.Fail .Network))) else Tr.arm 1 [Ev.op])
      else Tr.arm 1 [Ev.op])))
    (((do let p ← machine.forget_read (.Bytes b); Result.ok (p, m)) >>= uncurry fun x n => uncurry (fun p a => engine.enter ⟨c, n, .Idle, t, e⟩ p a) x) >>=
    uncurry fun a c1 => do
      let b ← engine.stale c1.began now
      if b = true then do
        let b1 ← engine.timed a c1.engine.drawn
        if b1 = true then engine.enter c1 .Idle (.Fail .Network) else Result.ok (a, c1)
      else Result.ok (a, c1))
    (uncurry fun a2 c2 => Tr.call (Of.sylvanite_tokens.desk.enter.tr inst traces ⟨c2, s, { k with stage := desk.PASS }, w⟩ a2 now))))
  (fun (c, m, t, e, s, k, w, b, now) => Sim.arm 1 ((((Sim.arm 23 ((Of.sylvanite_tokens.machine.forget_read.sim (.Bytes b)).call.bind fun p =>
      Sim.prim (Result.ok (p, m)) [Ev.op])).call.bind
      (uncurry fun x n => uncurry (fun p a => (Of.sylvanite_tokens.engine.enter.sim ⟨c, n, .Idle, t, e⟩ p a).call) x)).call.bind
    (uncurry fun a c1 => (Of.sylvanite_tokens.engine.stale.sim c1.began now).call.bind fun b =>
      if b = true then Sim.arm 0 ((Of.sylvanite_tokens.engine.timed.sim a c1.engine.drawn).call.bind fun b1 =>
        if b1 = true then Sim.arm 0 (Of.sylvanite_tokens.engine.enter.sim c1 .Idle (.Fail .Network)).call
        else Sim.arm 1 (Sim.prim (Result.ok (a, c1)) [Ev.op]))
      else Sim.arm 1 (Sim.prim (Result.ok (a, c1)) [Ev.op]))).call.bind
    (uncurry fun a2 c2 => (Of.sylvanite_tokens.desk.enter.sim inst traces sims ⟨c2, s, { k with stage := desk.PASS }, w⟩ a2 now).call)))
theorem desk_forget_read : SimulatesTo (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Action × Bytes × U64)
  (fun (c, m, t, e, s, k, w, b, now) => (c, m, t, engine e, s, k, waits w, lenV b, now))
  (turn)
  (fun (c, m, t, e, s, k, w, b, now) => desk.resume inst ⟨⟨c, m, .ForgetRead, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
  (fun (c, m, t, e, s, k, w, b, now) => Of.sylvanite_tokens.desk.resume.tr inst traces ⟨⟨c, m, .ForgetRead, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
  (fun (c, m, t, e, s, k, w, b, now) => Of.sylvanite_tokens.desk.resume.sim inst traces sims ⟨⟨c, m, .ForgetRead, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now) :=
  pass (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Action × Bytes × U64)
    (fun (c, m, t, e, s, k, w, b, now) => ⟨⟨c, m, .ForgetRead, t, e⟩, s, { k with stage := desk.PASS }, w⟩) (fun (c, m, t, e, s, k, w, b, now) => .Bytes b)
    (fun (c, m, t, e, s, k, w, b, now) => now) (fun _ => rfl) (fun _ _ h => by
      simp only [Prod.mk.injEq] at h; simp only [desk, client, Tokens.state, h, and_self]) desk_forget_read_arm
/-! Helpers that untranslated code calls directly. -/
sim_theorem ct_eq : SimulatesTo (X := Slice U8 × Slice U8)
  (fun (a, b) => (lenS a, lenS b))
  (id)
  (fun (a, b) => bytes.ct_eq a b)
  (fun (a, b) => Of.sylvanite_tokens.bytes.ct_eq.tr a b)
  (fun (a, b) => Of.sylvanite_tokens.bytes.ct_eq.sim a b)
sim_theorem token_input : SimulatesTo (X := message.Token)
  (fun t => (t.kind, t.key_id))
  (lenV)
  (fun t => message.token_input t)
  (fun t => Of.sylvanite_tokens.message.token_input.tr t)
  (fun t => Of.sylvanite_tokens.message.token_input.sim t)
sim_theorem write_request : SimulatesTo (X := U16 × U8 × Slice U8 × Slice U8)
  (fun (k, i, b, x) => (k, i, lenS b, x))
  (lenV)
  (fun (k, i, b, x) => message.write_request k i b x)
  (fun (k, i, b, x) => Of.sylvanite_tokens.message.write_request.tr k i b x)
  (fun (k, i, b, x) => Of.sylvanite_tokens.message.write_request.sim k i b x)
end Sylvanite.Leak.Plain.Tokens
