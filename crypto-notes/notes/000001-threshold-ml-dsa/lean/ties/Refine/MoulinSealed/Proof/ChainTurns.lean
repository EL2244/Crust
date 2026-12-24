import Refine.MoulinSealed.Statement.Chain
import Refine.MoulinSealed.Proof.Close
/-! # The coordinator's wrappers around the inner calls -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (R : Reading G)

theorem group_eq {P : Type} (I : prepare.Program P) (s : coordinator.Preparing P) : coordinator.Preparing.group I s = ok s.follower.early.ch.group := by
  simp [coordinator.Preparing.group, prepare.Prepare.impl.early]
theorem channel_eq {P : Type} (I : prepare.Program P) (s : coordinator.Preparing P) : coordinator.Preparing.channel I s = ok s.follower.early.ch := by
  simp [coordinator.Preparing.channel, prepare.Prepare.impl.early]
theorem encrypts_eq (c : sealed.chain.Chain) : c.encrypts = ok (decide (c.on = true ∧ 3 ≤ c.round.val)) := by
  unfold sealed.chain.Chain.encrypts
  cases c.on <;> simp
theorem none_eq : sealed.chain.Opened.Insts.CoreDefaultDefault.default = ok none' := by
  simp [sealed.chain.Opened.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, none']
theorem back {T E : Type} (e : E) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem leaving_claim (P : Type) (I) (s : sealed.chain.Preparing P) (olds news) : let g := s.inner.follower.early.ch.group; Lists R g olds news →
    sealed.chain.Preparing.leaving I s ⦃ r => nats r.val = if s.inner.follower.stage matches .Early _ then [] else
      (List.range (olds ++ news).length).filter (· ∉ nats g.holders.val) ⦄ := by
  intro g h
  have gr : Grouped R g olds news := ⟨h.rising, h.few, h.old, h.new, h.number⟩
  have few := h.few
  have go (n : Usize) (hn : n.val ≤ 256) : sealed.chain.Preparing.leaving_loop ⟨0#usize, n⟩ g (alloc.vec.Vec.new Usize) ⦃ r =>
      nats r.val = (List.range n.val).filter (· ∉ nats g.holders.val) ⦄ := by
    unfold sealed.chain.Preparing.leaving_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = (List.range k).filter (· ∉ nats g.holders.val)) _ 0#usize n _ (by simp) rfl ?_ ?_
    · intro k it it' r hk e h2
      have lr : r.val.length ≤ k.val := by have := congrArg List.length h2; simp at this; exact this ▸ (List.length_filter_le ..).trans (by simp)
      simp only [sealed.chain.Preparing.leaving_loop.body, e, bind_tc_ok]
      step as ⟨b, hb⟩
      rw [show g.holders.deref.val = g.holders.val from Slice.from_val ..] at hb
      split
      · exact (spec_ok _).2 ⟨_, rfl, by rw [h2, List.range_succ, List.filter_append]; simp [hb.1 ‹_›]⟩
      · step as ⟨o, ho⟩
        exact ⟨_, rfl, by rw [ho, nats_append, h2, List.range_succ, List.filter_append]; rw [List.filter_singleton, decide_eq_true (mt hb.2 ‹_›)]; rfl⟩
    · intro it it' r e h2
      simp only [sealed.chain.Preparing.leaving_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h2⟩
  unfold sealed.chain.Preparing.leaving prepare.Prepare.is_early
  simp only [group_eq, bind_tc_ok]
  cases s.inner.follower.stage <;> simp only [bind_tc_ok, if_true, Bool.false_eq_true, if_false] <;>
    first | exact go 0#usize (by simp) | exact spec_bind gr.size_spec fun n hn => hn ▸ go n (by omega)
theorem batch_claim' (P : Type) (I) (s : sealed.chain.Preparing P) (ms) : letI := R.X.ext; let r := sealed.chain.Preparing.round I s ms
    (s.ended = true → r = .ok (.Err (.Failed (.Abort .OutOfTurn)), s)) ∧ (s.ended = false →
      if s.chain.on = true ∧ 3 ≤ s.chain.round.val then ∀ last o, sealed.chain.Preparing.leaving I s = .ok last →
        s.chain.open s.inner.follower.early.ch.group s.inner.task.group.old.deref last.deref ms = .ok o → match o with
          | .Err stop => r = .ok (.Err stop, { s with ended := true })
          | .Ok o => ∀ q, coordinator.Preparing.round I s.inner o.messages.deref = .ok q → Turns R s o q r
      else ∀ q, coordinator.Preparing.round I s.inner ms = .ok q → Turns R s none' q r) := by
  refine ⟨fun e => by simp only [sealed.chain.Preparing.round, e, if_true], fun e => ?_⟩
  simp only [sealed.chain.Preparing.round, sealed.chain.Preparing.turn, e, Bool.false_eq_true, if_false, none_eq, encrypts_eq, bind_tc_ok, decide_eq_true_eq, group_eq]
  split
  · rintro last (o | stop) e1 e2
    · rintro ⟨(⟨y⟩ | ⟨b, y⟩) | f, p⟩ e3 <;> simp only [Turns] <;> try intro ⟨z1, z2⟩ e4
      all_goals simp only [e1, e2, e3, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, channel_eq]
      · simp [e4]
      · cases h : z2.on <;> simp [e4, h]
      · simp
    · simp only [e1, e2, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, back]; simp
  · rintro ⟨(⟨y⟩ | ⟨b, y⟩) | f, p⟩ e3 <;> simp only [Turns] <;> try intro ⟨z1, z2⟩ e4
    all_goals simp only [e3, bind_tc_ok, uncurry_apply_pair, channel_eq]
    · simp [e4]
    · cases h : z2.on <;> simp [e4, h]
    · simp
theorem identify_claim (P : Type) (I) (s : sealed.chain.Preparing P) (ms o) : letI := R.X.ext
    s.chain.open_failed s.inner.task.group s.inner.follower.early.ch.session ms = .ok o →
    sealed.chain.Preparing.identify I s ms = match o with | .Ok v => identify.Preparing.identify I s.inner v.deref | .Err f => .ok f := fun e => by
  simp only [sealed.chain.Preparing.identify, channel_eq, bind_tc_ok, e]
  cases o <;> rfl
theorem keys_claim (s : sealed.chain.Keying) (ms) : letI := R.X.ext; let r := s.round ms
    if s.chain.on = true ∧ 3 ≤ s.chain.round.val then ∀ o, s.chain.open_keying s.group ms = .ok o → match o with
      | .Err a => r = .ok (.Err a, { s with inner := .Ended })
      | .Ok o => ∀ q, s.inner.round o.messages.deref = .ok q → Keys R s o q r
    else ∀ q, s.inner.round ms = .ok q → Keys R s none' q r := by
  obtain ⟨inner, g, id, ⟨on, view, round⟩⟩ := s
  simp only [sealed.chain.Keying.round, none_eq, encrypts_eq, bind_tc_ok, decide_eq_true_eq, core.mem.replace]
  split
  · rintro (o | a) e1
    · rintro ⟨(⟨y⟩ | ⟨b, y⟩) | f, p⟩ e3 <;> simp only [Keys] <;> (try intro ⟨z1, z2⟩ e4) <;> cases p <;> cases on <;>
        simp only [e1, e3, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, Bool.false_eq_true, if_false, if_true] at * <;>
        first | simp [e4] | simp [back]
    · simp only [e1, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, back]; simp
  · rintro ⟨(⟨y⟩ | ⟨b, y⟩) | f, p⟩ e3 <;> simp only [Keys] <;> (try intro ⟨z1, z2⟩ e4) <;> cases p <;> cases on <;>
      simp only [e3, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, Bool.false_eq_true, if_false, if_true] at * <;>
      first | simp [e4] | simp [back]
theorem last_claim (P : Type) (I) (s : sealed.chain.Preparing P) (ms olds o) : letI := R.X.ext; let g := s.inner.follower.early.ch.group
    s.chain.on = true → g.olds = .ok olds → s.chain.open g s.inner.task.group.old.deref olds.deref ms = .ok o →
    sealed.chain.Preparing.open_last I s ms ⦃ r => match o with
      | .Ok x => r = .Ok x.messages | .Err (.Failed (.Found f)) => r = .Err f | _ => ∃ f, r = .Err f ∧ FoundIs f {} ⦄ := by
  intro g on e1 e2
  simp only [sealed.chain.Preparing.open_last, on, if_true, group_eq, bind_tc_ok, g] at *
  rw [e1, bind_tc_ok, e2, bind_tc_ok]
  rcases o with x | (f | _ | _) | _ <;> simp [select.Findings.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, FoundIs, nats,
    core.option.Option.Insts.CoreDefaultDefault.default]
theorem starts_claim (on : Bool) : letI := R.X.ext; let form (t t' : committee.Task) := if on then sealed.sealed_task t = .ok t' else t' = t
    let fresh (c : sealed.chain.Chain) := c.on = on ∧ c.round.val = 1
    (∀ (P : Type) (I : prepare.Program P) x t t' z q, form t t' → coordinator.Preparing.start_on I x t' z = .ok q →
      sealed.chain.Preparing.start I x t z on ⦃ r => r.1.inner = q.1 ∧ r.2 = q.2 ∧ fresh r.1.chain ∧ r.1.ended = false ⦄) ∧
    (∀ c f t t' y, keygen.KeyGen.follow c = .ok f → committee.Task.keygen c = .ok t → (if on then sealed.sealed_task t = .ok t' else t' = f.task) → t'.write = .ok y →
      sealed.chain.Keying.keygen c on ⦃ r => r.1.inner = .KeyGen { f with task := t' } ∧ r.1.group = f.ch.group ∧ r.2 = y ∧ fresh r.1.chain ⦄) ∧
    ∀ x set c t t' f y, committee.Task.reshare x set c = .ok (some t) → form t t' → reshare.Reshare.follow t' x c = .ok f → t'.write = .ok y →
      sealed.chain.Keying.reshare x set c on ⦃ r => ∃ s, r = some (s, y) ∧ s.inner = .Reshare f ∧ s.group = t'.group ∧ fresh s.chain ⦄ := by
  refine ⟨fun P I x t t' z ⟨q1, q2⟩ a b => ?_, fun c f t t' y a b d e => ?_, fun x set c t t' f y a b d e => ?_⟩ <;> cases on <;>
    simp_all [sealed.chain.Preparing.start, sealed.chain.Keying.keygen, sealed.chain.follow_keygen, sealed.chain.Keying.reshare, sealed.chain.Chain.new, group_clone,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch]
end Refine.MoulinSealed
