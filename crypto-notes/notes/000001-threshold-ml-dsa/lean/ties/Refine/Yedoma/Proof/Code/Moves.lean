import Refine.Yedoma.Proof.Code.View
import Refine.SeedEngine.Proof.Guarded
import Refine.SeedEngine.Proof.Safe
import Refine.SeedEngine.Proof.After
/-! # The calls that start a run or move it on -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open _root_.seed_engine (keys.Keys)
open _root_.seed_engine.program (Plan)
open Common (Bytes)
variable {aes : Cipher} {x : Seen} {k : keys.Keys} {P : Plan} {n : Net} {R : ℕ}

theorem At.moved {y y' : Party} (a : At y x) (plan : y'.plan = y.plan) (me : y'.me = y.me) {s d} (st : y'.stage = stage s) (dn : y'.done = d) :
    At y' { x with stage := s, done := d } :=
  ⟨plan ▸ a.1, by rw [Party.Prepares, plan, me]; exact a.2.1, me.trans a.2.2.1, st, dn⟩
theorem At.ready {y : Party} (a : At y x) (s : y.stage = .Ready ∨ y.stage = .Prepared) : x.stage = .ready :=
  (a.is .ready).1 (s.resolve_right a.live.2)

theorem guarded [seed_engine.Ext] {s q held a} (h : Planned P n R) (e : Play.start k s q held P = some (.ok a)) (g : n.guards.isSome) :
    k.«seal».isSome := by
  unfold Play.start at e
  split at e
  swap
  · cases e
  obtain ⟨o, eo, e⟩ := Option.map_eq_some_iff.1 e
  cases o <;> cases e
  have a := ((Guarded.onlyServed_holds k P).1 _ _ _ _ (returns_eq_some.1 eo)).1.2.2.2
  rw [← h.plan.1.guards] at g
  unfold GuardedAs at a
  cases e : P.seals <;> simp only [e] at a g
  · cases g
  · exact a.1

variable [X : seed_engine.Ext] (W : Words64) (F : Either k)
include F
theorem admits {s q held a} (h : Planned P n R) (e : Play.start k s q held P = some (.ok a)) :
    SeedEngine.Admits q k s ∧ q.preparers = n.parties.preparers ∧ q.outsiders = n.parties.outsiders := by
  unfold Play.start at e
  split at e
  swap
  · cases e
  obtain ⟨o, eo, e⟩ := Option.map_eq_some_iff.1 e
  cases o <;> cases e
  obtain ⟨a, b, c⟩ := start_admits F h.plain.whole.1 (returns_eq_some.1 eo)
  exact ⟨a, h.plan.1.fixed.2.1 ▸ b.symm, h.plan.1.fixed.2.1 ▸ c.symm⟩
include W
theorem starts {s q} {held : Bytes} (hq : q.body.val.length < 2 ^ 32) (hl : held.length < lanes) (h : Planned P n R) (b : n.run = false)
    (out : n.parties.outsiders = 0#u32) : ∃ o ∈ Play.start k s q held P, ∀ a ∈ o.toOption, (sight aes).Runs a.1 ⟨n, R, k.me.val, .joined, 0⟩ := by
  obtain ⟨ok, flow, -⟩ := h.batch b
  obtain ⟨o, e, m⟩ := returned (joins_holds W k s q (slice (unbytes held)) P F ok hq)
  refine ⟨_, (if_pos hl).trans (congrArg (Option.map _) e), fun a ha => ?_⟩
  obtain ⟨u, ⟨y, msg⟩, -, ey, ⟨run, -⟩, rfl⟩ := matched m ha
  obtain ⟨-, -, plan, me, st, dn, -⟩ := Dry.start_ok ey
  refine in_batch b (.start k s q _ P y msg F ok flow hq ey) run ⟨plan ▸ h, ?_, me, st, dn⟩
  have := (mem_listed.1 run.bounds.1).2
  rwa [plan, h.plan.1.fixed.2.1, out, show (0#u32).val = 0 from rfl, Nat.or_zero, ← plan] at this
omit F in
theorem finishes (A : Aes X aes) (L : Aligns X) (reply) : (sight aes).Plays x (Play.finish reply) fun o r =>
    o.toOption ≠ none → x.stage = .verdict ∧ (sight aes).Runs r { x with stage := .passed } := by
  intro r h
  rcases runs_cases h with ⟨b, y, h, run, a⟩ | ⟨b, y, h, run, a⟩
  · obtain ⟨o, r', e, m, run'⟩ := answers_of (f := (_root_.seed_engine.run.Run.finish · reply)) (outcome id) ((finishes_holds W r y (a.1.batch b).1 run).2.2 reply)
    refine ⟨_, r', e, fun t => ?_⟩
    obtain ⟨u, eu⟩ := passed m t
    obtain ⟨s, e'⟩ := (Dry.finish_ok (x := y) _).resolve_left fun c => c.2 u eu
    exact ⟨(a.is .verdict).1 s, in_batch b (.finish y reply h) run' (by rw [e']; exact ⟨a.1, a.2.1, a.2.2.1, rfl, a.2.2.2.2⟩)⟩
  · obtain ⟨k, F⟩ := SafeRun.some_key h
    obtain ⟨ok, settled, -⟩ := After.safeRuns_holds W X aes A L y h
    obtain ⟨o, r', e, m, -⟩ := answers_of (f := (_root_.seed_engine.run.Run.finish · reply)) (outcome id)
      ((After.runsRounds_holds W X aes A L k r y F ok run settled).2.2.2.2 reply)
    exact ⟨_, r', e, fun t => absurd (m ▸ rfl) t⟩
variable (A : Aes X aes) (L : Aligns X)
include A L
theorem opens {g} {names : List Digest} (hl : names.length < lanes) (h : Planned P n R) (b : n.run) :
    ∃ o ∈ Play.open k g names P, ∀ r ∈ o.toOption, (sight aes).Runs r ⟨n, R, k.me.val, .ready, 0⟩ := by
  obtain ⟨ok, flow, -⟩ := h.run b
  obtain ⟨o, e, m⟩ := returned ((After.startsRuns_holds W X aes A L k P F ok).1 g (slice names))
  refine ⟨_, (if_pos hl).trans (congrArg (Option.map _) e), fun a ha => ?_⟩
  obtain ⟨u, y, -, ey, run, rfl⟩ := matched m ha
  obtain ⟨plan, me, st, dn, -⟩ := Dry.InRun.started ey
  exact in_run b (.start k g _ P y F ok flow ey) run ⟨plan ▸ h, (mem_listed.1 run.bounds.1).2, me, st, dn⟩
theorem grows (h' : Planned P n R) : (sight aes).Plays x (Play.grow k P) fun o r =>
    o = .ok () → x.stage = .ready ∧ (sight aes).Runs r { x with net := n, rounds := R } := by
  intro r h
  have refused (f : r.firm = none) (c : r.plan.run = false ∨ P.run = false) : ∃ o r', Play.grow k P r = some (o, r') ∧
      (o = .ok () → x.stage = .ready ∧ (sight aes).Runs r' { x with net := n, rounds := R }) := by
    obtain ⟨o, r', e, rfl⟩ := answers_of (f := (_root_.seed_engine.run.after.Run.grow · k P)) (outcome id) (grow_refuses r k P f c)
    exact ⟨_, r', e, nofun⟩
  rcases runs_cases h with ⟨b, y, h, run, a⟩ | ⟨b, y, h, run, a⟩
  · exact refused run.seals.1 (.inl (run.fixed.1 ▸ a.1.plan.1.fixed.2.2.trans b))
  cases b' : n.run
  · exact refused run.seals.1 (.inr (h'.plan.1.fixed.2.2.trans b'))
  obtain ⟨ok, flow, -⟩ := h'.run b'
  obtain ⟨o, r', e, m, run'⟩ := answers_of (f := (_root_.seed_engine.run.after.Run.grow · k P)) (outcome id)
    ((After.startsRuns_holds W X aes A L k P F ok).2 r y (a.1.run b).1 run)
  refine ⟨_, r', e, fun t => ?_⟩
  obtain ⟨s, -, plan, me, dn, st⟩ := (Dry.InRun.grown P).2 (done_ok m t)
  have s' := a.ready (.inl s)
  exact ⟨s', in_run b' (.grow y k P h F ok flow) run' ⟨plan.symm ▸ h', (mem_listed.1 run'.bounds.1).2, me.trans a.2.2.1, s' ▸ st, dn.trans a.2.2.2.2⟩⟩
variable (D : Dense)
include D
theorem takes (reply) : (sight aes).Plays x (Play.take k reply) fun o r => o = .ok () →
    x.stage = .joined ∧ (sight aes).Runs r { x with stage := .ready } ∨
      x.stage = .sent ∧ (sight aes).Runs r { x with stage := .ready, done := x.done + 1 } := by
  intro r h
  rcases runs_cases h with ⟨b, y, h, run, a⟩ | ⟨b, y, h, run, a⟩
  · obtain ⟨ok, -, light, -⟩ := a.1.batch b
    obtain ⟨z, ez, plan, -, took⟩ := Dry.takes W D h light k (bytes reply.val)
    obtain ⟨o, r', e, m, run'⟩ := answers_of (f := (_root_.seed_engine.run.Run.take · k reply)) (outcome id)
      (takesReplies_holds W X aes A L r y k reply z.1 z.2 ok run F ez)
    refine ⟨_, r', e, fun t => ?_⟩
    obtain ⟨me, st, c⟩ := took.resolve_left fun c => c.2 (done_ok m t)
    have h' := Reached.take y k reply z h F ez
    exact c.imp (fun c => ⟨(a.is .joined).1 c.1, in_batch b h' run' (a.moved plan me st (c.2.trans a.2.2.2.2))⟩)
      fun c => ⟨(a.is .sent).1 c.1, in_batch b h' run' (a.moved plan me st (a.2.2.2.2 ▸ c.2))⟩
  · obtain ⟨ok, settled, -⟩ := After.safeRuns_holds W X aes A L y h
    obtain ⟨z, ez, plan, -, took⟩ := Dry.InRun.takes D h k (bytes reply.val)
    obtain ⟨o, r', e, m, run', -⟩ := answers_of (f := (_root_.seed_engine.run.Run.take · k reply)) (outcome id)
      ((After.runsRounds_holds W X aes A L k r y F ok run settled).1 reply z ez)
    refine ⟨_, r', e, fun t => ?_⟩
    obtain ⟨me, st, s, dn⟩ := took (done_ok m t)
    exact .inr ⟨(a.is .sent).1 s, in_run b (.take y k reply z h F ez) run' (a.moved plan me st (a.2.2.2.2 ▸ dn))⟩
theorem sends : (sight aes).Plays x (Play.send k) fun o r => o.toOption ≠ none →
    x.stage = .ready ∧ (sight aes).Runs r { x with stage := if x.done = x.rounds then .verdict else .sent } := by
  intro r h
  rcases runs_cases h with ⟨b, y, h, run, a⟩ | ⟨b, y, h, run, a⟩
  · obtain ⟨z, ez, ⟨plan, me, dn, -⟩, gave⟩ := Dry.sends W D h k
    obtain ⟨o, r', e, m, run'⟩ := answers_of (f := (_root_.seed_engine.run.Run.send · k)) (outcome Play.bytesOf)
      (sendsMessages_holds W X aes A L r y k z.1 z.2 (a.1.batch b).1 run F ez)
    refine ⟨_, r', e, fun t => ?_⟩
    obtain ⟨u, eu⟩ := passed m t
    obtain ⟨s, st⟩ := gave.resolve_left fun c => c.2 u eu
    refine ⟨a.ready s, in_batch b (.send y k z h F ez) run' (a.moved plan me (st.trans ?_) (dn.trans a.2.2.2.2))⟩
    rw [a.2.2.2.2, ← a.1.plan.2.1]
    split <;> rfl
  · obtain ⟨ok, settled, -⟩ := After.safeRuns_holds W X aes A L y h
    obtain ⟨z, ez, ⟨plan, me, dn, -⟩, gave⟩ := Dry.InRun.sends D h k
    obtain ⟨o, r', e, m, run', -⟩ := answers_of (f := (_root_.seed_engine.run.Run.send · k)) (outcome Play.bytesOf)
      ((After.runsRounds_holds W X aes A L k r y F ok run settled).2.1 z ez)
    refine ⟨_, r', e, fun t => ?_⟩
    obtain ⟨u, eu⟩ := passed m t
    obtain ⟨s, ne, st⟩ := gave u eu
    refine ⟨a.ready s, in_run b (.send y k z h F ez) run' (a.moved plan me (st.trans ?_) (dn.trans a.2.2.2.2))⟩
    rw [if_neg (by rw [← a.2.2.2.2, a.1.plan.2.1]; exact ne)]; rfl

end Refine.Yedoma.Joined
