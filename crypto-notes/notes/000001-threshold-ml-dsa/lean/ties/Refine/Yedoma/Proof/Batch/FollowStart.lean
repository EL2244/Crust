import Refine.Yedoma.Proof.Batch.Carried
import Refine.SeedEngine.Proof.Name
/-! # The code follows the start of a batch, and the coordinator's steps -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

open Classical
omit X in
theorem small_of {o : Order} (h : o.Formed) : o.Small := by
  have := h.counts; simp only [Order.Small, lanes]; omega
omit X in
theorem tagOf_bytes (a : Tag) : tagOf (bytes a.val) = a := by
  apply Std.Array.ext
  simp only [tagOf, arr]
  change unbytes (List.ofFn (fix 64 (bytes a.val))) = a.val
  rw [ofFn_fix _ _ (by simp), unbytes_bytes]

theorem no_lists {x L} (h : IsLayout x L) (v) (hv : v.val = []) : IsLayout { x with lists := v } { L with lists := [] } := by
  obtain ⟨hd, e⟩ := h
  refine ⟨hd, ?_⟩
  dsimp only
  rw [e]; simp [hv]
theorem new_order {p t U o c L P} (e : Layout.new p t U o c = some (.ok (L, P))) : L.order = o := by
  unfold Layout.new at e
  split at e
  swap
  · cases e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨b, -, ⟨l, b'⟩, ew, e⟩ := e
  cases l with
  | none => cases e
  | some l =>
    obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 e
    cases x <;> cases e
    simp only [Program.whole, run_bind] at ew
    obtain ⟨_, _, -, _, _, -, _, _, -, _, _, -, _, _, -, ew⟩ := ew
    rw [run_ite] at ew
    split at ew
    · simp only [run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at ew
      obtain ⟨_, _, -, _, _, -, _, _, -, _, _, -, _, _, -, rfl, -⟩ := ew
      rfl
    · cases ew

theorem begin_follows (B : Below) {g G} (hg : IsGroup g G) (k salt r) (o : items.Order) (ho : (Order.of o).Formed) {c l} (h : Carries c l)
    (hl : l.length < 2 ^ 16) : Tells (batch.Batch.begin g k salt r o c 0#u64) (Batch.start G k salt r (.of o) l)
      (SeedEngine.Matches fun a b => IsBatch a.1 b.1 ∧ bytes a.2.val = b.2) := by
  intro res e
  obtain ⟨-, rfl⟩ := hg
  have hp := (B.profiles B.words).2.2 g.profile
  have hk := congrArg List.length h.1
  simp only [List.length_map] at hk
  unfold batch.Batch.begin
  unfold Batch.start at e
  apply spec_bind hp.1; intro v hv
  by_cases valid : (Profile.of g.profile).Valid
  swap
  · rw [if_pos (.inl valid)] at e; cases e
    cases v <;> simp_all [SeedEngine.Matches]
  obtain rfl : v = true := hv.2 valid
  simp only [if_true, array_ne, bind_tc_ok]
  by_cases kid : r.kid = g.kid
  swap
  · rw [if_pos (.inr (.inl kid))] at e; cases e; simp [kid, SeedEngine.Matches]
  by_cases out : r.outsiders = 0#u32
  swap
  · rw [if_pos (.inr (.inr out))] at e; cases e; simp [kid, out, SeedEngine.Matches]
  rw [if_neg (by simp [Group.of, valid, kid, out])] at e
  simp only [kid, out, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false, bne_self_eq_false]
  apply spec_bind (hp.2.2.2 valid).1; intro code ⟨hc, known⟩
  apply spec_bind (B.codes.2.2 code _ hc known).2.2.1; intro n hn
  apply spec_bind (serve_spec B h o (small_of ho) n); rintro _ rfl
  rw [show n.val = (Group.of g).profile.leaders from hn]
  split
  · next hh => rw [if_pos hh] at e; cases e; simp [SeedEngine.Matches]
  next hh =>
  rw [if_neg hh] at e
  split
  · next hh => rw [if_pos hh] at e; cases e; simp [SeedEngine.Matches]
  next hh =>
  rw [if_neg hh] at e
  simp only [branch_ok, bind_tc_ok]
  apply spec_bind (news_spec c); intro news hnews
  obtain ⟨x, ex, e⟩ := Option.bind_eq_some_iff.1 e
  have en : news.deref.val.map New.of = l.map (·.new) := by
    have := congrArg (List.map Prod.snd) h.1
    simpa [hnews, Function.comp_def] using this
  apply spec_bind (B.layout B.words g.profile k.terms r.preparers o news.deref 0#u64 ho x (en ▸ ex)); intro y hy
  match y, x, hy with
  | .Err _, .error _, hy => cases e; cases hy; simp [SeedEngine.Matches]
  | .Ok (L, P), .ok (L', P'), ⟨hL, hP⟩ =>
    obtain rfl : P = P' := hP
    simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (((B.orders B.words).2.2 o (small_of ho)).2.2.2.2.2.2 c.known.deref (by simp [hk, lanes]; omega)); intro held hheld
    obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [deref_val, h.1] at hheld
    rw [← hheld] at ez
    simp only [Play.start] at ez
    split at ez <;> simp only [reduceCtorEq, Option.map_eq_some_iff, returns_eq_some, unbytes_bytes] at ez
    obtain ⟨w, ew, rfl⟩ := ez
    rw [show slice held.val = held.deref from slice_ext (by simp [slice_val held.property])] at ew
    simp only [yedoma.seed_engine.run.Run.start, ew, bind_tc_ok]
    cases w with
    | Err _ => simp [SeedEngine.Matches, outcome, Except.map]
    | Ok w =>
      obtain ⟨run, msg⟩ := w
      simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
      apply spec_bind (empty_spec _); intro v2 e2
      apply spec_bind (empty_spec _); intro v3 e3
      apply spec_bind (named_spec o (small_of ho)); intro named hnamed
      step as ⟨z, hz⟩
      have eo : L'.order = .of o := new_order ex
      simp [SeedEngine.Matches, outcome, Except.map, IsBatch, hL, e2, e3, h.2.2, hnamed, Mind.o, eo, hz, Deal.secret, nats, Play.bytesOf, heldOf]
      simp [Order.of]

theorem start_follows (B : Below) {g G} (hg : IsGroup g G) (k salt r) (o : items.Order) (parts : Slice (pool.Held items.Part))
    (places : Slice Usize) (l) (ho : (Order.of o).Formed) (hp : places.val.length < 2 ^ 16)
    (e : places.val.mapM (fun i => parts.val[i.val]?.map (Part.of ·.item)) = some l) :
    Tells (batch.Batch.start g k salt r o parts places) (Batch.start G k salt r (.of o) l)
      (SeedEngine.Matches fun a b => IsBatch a.1 b.1 ∧ bytes a.2.val = b.2) := by
  intro res e'
  unfold batch.Batch.start batch.Carried.new
  simp only [bind_tc_ok]
  apply spec_bind (start_loop_spec parts places hp e _ (by simp [Carries, alloc.vec.Vec.with_capacity])); intro c hc
  exact begin_follows B hg k salt r o ho hc ((forall₂_of_mapM e).length_eq ▸ hp) res e'

theorem watchFollows (B : Below) : WatchFollows := by
  intro W X
  refine ⟨fun g t r o carried ho hc h1 h2 res e => ?_, fun c w hw => ⟨fun res e => ?_, fun m res w' e => ?_⟩⟩
  · unfold batch.Watch.new batch.Watch.begin
    apply spec_bind (watch_loop_spec carried _ (by simp [alloc.vec.Vec.with_capacity])); intro news hnews
    obtain ⟨x, ex, e⟩ := Option.bind_eq_some_iff.1 e
    apply spec_bind (B.layout B.words g.profile t r.preparers o news.deref 0#u64 ho x (by simpa [hnews, Function.comp_def, Group.of] using ex))
    intro y hy
    match y, x, hy with
    | .Err _, .error _, hy => cases e; cases hy; simp [SeedEngine.Matches]
    | .Ok (L, P), .ok (L', P'), ⟨hL, hP⟩ =>
      obtain rfl : P = P' := hP
      simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
      apply spec_bind (((B.orders B.words).2.2 o (small_of ho)).2.2.2.2.2.2 carried hc); intro held hheld
      apply spec_bind ((SeedEngine.Proof.requests_holds W).1 r held.deref h1 h2).2; intro rid hrid
      obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 e
      simp only [deref_val, hheld] at hrid
      simp only [← hrid, tagOf_bytes, Pass.new, returns_eq_some] at ez ⊢
      simp only [alloc.vec.Vec.clear, bind_tc_ok, yedoma.seed_engine.relay.Relay.new, ez, spec_ok, SeedEngine.Matches, IsWatch, true_and, and_true]
      exact no_lists hL _ rfl
  · obtain ⟨⟨b, c'⟩, eb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b', eb', hb, -⟩ := run_reads.1 eb
    obtain rfl : b' = b := Option.some.inj hb
    unfold batch.Watch.seen
    simp only [yedoma.seed_engine.relay.Relay.ended, hw.1, eb', bind_tc_ok]
    cases b'
    · cases e; simp
    simp only [if_true, Option.bind_eq_bind, Option.bind_eq_some_iff, given_eq, Option.pure_def, Option.some.injEq] at e ⊢
    obtain ⟨_, ⟨hf, -⟩, good, eg, ⟨d, c''⟩, ed, rfl⟩ := e
    obtain ⟨d', ed', hd, -⟩ := run_reads.1 ed
    obtain rfl : d' = d := Option.some.inj hd
    apply spec_bind (((B.replies W).2.2.2.2.2 _ seed_engine.relay.Relay.Insts.YedomaSignShown w.relay).2 _ _ hw.2.1 hf good eg)
    intro whole hwhole
    have len : whole.val.length = 3 := whole.property
    obtain ⟨a0, a1, a2, ea⟩ : ∃ a0 a1 a2, whole.val = [a0, a1, a2] := List.length_eq_three.1 len
    simp only [columnsOf, ea, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hwhole
    step as ⟨v, back, hv, hback⟩
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v2, back2, hv2, hback2⟩
    step as ⟨v4, back4, hv4, hback4⟩
    simp [yedoma.seed_engine.relay.Relay.digest, ed', Outcomes.of, hw.2.2, hv, hv2, hv4, hback, hback2, ea, hwhole]
  · obtain ⟨⟨o, r⟩, e1, e'⟩ := Option.map_eq_some_iff.1 e
    clear e
    cases e'
    simp only [Pass.round, run_bind, run_map, run_answers, run_need, run_pure, Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨_, _, ⟨x, y, ⟨-, ex⟩, rfl, rfl⟩, _, _, ⟨-, -, rfl⟩, rfl, rfl⟩ := e1
    unfold batch.Watch.round
    simp only [yedoma.seed_engine.relay.Relay.round, hw.1, ex, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨by cases x <;> simp [SeedEngine.Matches, outcome], rfl, hw.2⟩

end Refine.Yedoma.Proof.Batch
