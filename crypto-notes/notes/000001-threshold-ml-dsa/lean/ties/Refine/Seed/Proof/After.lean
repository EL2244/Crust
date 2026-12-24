import Refine.Seed.Statement.After
import Refine.Seed.Proof.Session.Steps

/-! # A member after its carry is taken, after an abort and after the end -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Refine.Seed.Proof Rust Result ControlFlow

/-! ## Without the carry -/

/-- The reply, and the state less its carry. -/
def less {α : Type} (o : α × session.Member) : Result (α × session.Member) := ok (o.1, bare o.2)

theorem unc {α β γ : Type} (f : α → β → γ) (x : α × β) : uncurry f x = f x.1 x.2 := rfl
theorem take_eq {T : Type} (o : Option T) : core.option.Option.take o = (o, none) := rfl

theorem via {α β : Type} {x y : Result (α × session.Member)} {f g : α × session.Member → Result β}
    (e : y >>= less = x) (h : ∀ o, f (o.1, bare o.2) = g o) : x >>= f = y >>= g := by
  rw [← e, bind_assoc]
  exact bind_congr fun o => by rw [less, bind_tc_ok, h]

section Taken
variable [varve.Ext] (r : session.Member) (st : setup.Setup) (id : setup.Identity) (ps : Slice log.Post) (b : Slice U8)

theorem post_bare (s c x y) : session.Member.post r id s c x y >>= less = session.Member.post (bare r) id s c x y := by
  unfold session.Member.post
  symm
  cases r
  dsimp only [bare]
  repeat' first
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem keep_bare : session.Member.keep_tails r st >>= less = session.Member.keep_tails (bare r) st := by
  unfold session.Member.keep_tails
  symm
  cases r
  dsimp only [bare]
  repeat' first
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem file_bare : session.Member.file r st id >>= less = session.Member.file (bare r) st id := by
  unfold session.Member.file session.Member.erase
  symm
  cases r
  dsimp only [bare]
  repeat' first
    | (symm; exact post_bare _ _ _ _ _ _)
    | (refine via (post_bare _ _ _ _ _ _) ?_; rintro ⟨_, m⟩; cases m; dsimp only [bare])
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem join_bare : session.Member.impl.join r st id >>= less = session.Member.impl.join (bare r) st id := by
  unfold session.Member.impl.join
  symm
  cases r
  dsimp only [bare]
  repeat' first
    | (symm; exact post_bare _ _ _ _ _ _)
    | (refine via (post_bare _ _ _ _ _ _) ?_; rintro ⟨_, m⟩; cases m; dsimp only [bare])
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem state_bare : session.Member.state r id ps b >>= less = session.Member.state (bare r) id ps b := by
  unfold session.Member.state
  symm
  cases r
  dsimp only [bare]
  repeat' first
    | (symm; exact post_bare _ _ _ _ _ _)
    | (refine via (post_bare _ _ _ _ _ _) ?_; rintro ⟨_, m⟩; cases m; dsimp only [bare])
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem answer_bare : session.Member.answer r st id ps b >>= less = session.Member.answer (bare r) st id ps b := by
  unfold session.Member.answer
  symm
  cases r
  dsimp only [bare]
  repeat' first
    | (symm; exact post_bare _ _ _ _ _ _)
    | (refine via (post_bare _ _ _ _ _ _) ?_; rintro ⟨_, m⟩; cases m; dsimp only [bare])
    | (symm; exact file_bare _ _ _)
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem settle_bare : session.Member.settle r st id ps b >>= less = session.Member.settle (bare r) st id ps b := by
  unfold session.Member.settle
  symm
  cases r
  dsimp only [bare]
  repeat' first
    | (symm; exact post_bare _ _ _ _ _ _)
    | (refine via (post_bare _ _ _ _ _ _) ?_; rintro ⟨_, m⟩; cases m; dsimp only [bare])
    | (symm; exact file_bare _ _ _)
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem echo_bare : session.Member.echo r st id ps b >>= less = session.Member.echo (bare r) st id ps b := by
  unfold session.Member.echo
  symm
  cases r
  dsimp only [bare]
  repeat' first
    | (symm; exact post_bare _ _ _ _ _ _)
    | (refine via (post_bare _ _ _ _ _ _) ?_; rintro ⟨_, m⟩; cases m; dsimp only [bare])
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem coin_bare : session.Member.coin r st id ps b >>= less = session.Member.coin (bare r) st id ps b := by
  unfold session.Member.coin
  symm
  cases r
  dsimp only [bare]
  repeat' first
    | (symm; exact post_bare _ _ _ _ _ _)
    | (refine via (post_bare _ _ _ _ _ _) ?_; rintro ⟨_, m⟩; cases m; dsimp only [bare])
    | (refine via (keep_bare _ _) ?_; rintro ⟨_, m⟩; cases m; dsimp only [bare])
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem spread_bare : session.Member.spread r st id ps b >>= less = session.Member.spread (bare r) st id ps b := by
  unfold session.Member.spread session.Member.erase
  symm
  cases r
  dsimp only [bare]
  repeat' first
    | (symm; exact post_bare _ _ _ _ _ _)
    | (refine via (post_bare _ _ _ _ _ _) ?_; rintro ⟨_, m⟩; cases m; dsimp only [bare])
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem gather_bare : session.Member.gather r st id ps b >>= less = session.Member.gather (bare r) st id ps b := by
  unfold session.Member.gather
  symm
  cases r
  dsimp only [bare]
  repeat' first
    | (symm; exact post_bare _ _ _ _ _ _)
    | (refine via (post_bare _ _ _ _ _ _) ?_; rintro ⟨_, m⟩; cases m; dsimp only [bare])
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem show_bare : session.Member.show r st id ps b >>= less = session.Member.show (bare r) st id ps b := by
  unfold session.Member.show
  symm
  cases r
  dsimp only [bare]
  repeat' first
    | (symm; exact post_bare _ _ _ _ _ _)
    | (refine via (post_bare _ _ _ _ _ _) ?_; rintro ⟨_, m⟩; cases m; dsimp only [bare])
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem round_bare (h : r.last ≠ some .Join) :
    session.Member.step r st id b >>= less = session.Member.step (bare r) st id b := by
  unfold session.Member.step
  rw [name_test, name_test, show (bare r).sid = r.sid from rfl]
  by_cases c : r.sid = st.sid
  swap
  · rw [if_neg (by simpa using c), if_neg (by simpa using c)]; exact bind_tc_ok _ _
  rw [if_pos (decide_eq_true c), if_pos (decide_eq_true c)]
  simp only [show (bare r).last = r.last from rfl]
  rcases e : r.last with _ | s
  · exact join_bare r st id
  simp only [bind_assoc]
  refine bind_congr fun _ => bind_congr fun c => ?_
  rcases c with v | v
  · cases s
    · exact absurd e h
    · exact state_bare r id _ b
    · exact answer_bare r st id _ b
    · exact settle_bare r st id _ b
    · exact echo_bare r st id _ b
    · exact coin_bare r st id _ b
    · exact spread_bare r st id _ b
    · exact gather_bare r st id _ b
    · exact show_bare r st id _ b
    · exact bind_tc_ok _ _
  · simp only [bind_assoc, bind_tc_ok]
    rfl

theorem from_err {T : Type} (x : core.result.Result core.convert.Infallible Abort) : ∃ a,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort) x =
      ok (.Err a) := by
  rcases x with ⟨⟨⟩⟩ | a
  exact ⟨a, by simp only [wraps]⟩

theorem finish_bare : session.Member.finish (bare r) st b = session.Member.finish r st b >>= fun o =>
    .ok (match o.1 with | .Ok d => .Ok { d with carry := none } | .Err a => .Err a, bare o.2) := by
  unfold session.Member.finish
  cases r
  dsimp only [bare]
  repeat' first
    | simp only [bind_assoc, bind_tc_ok, unc, take_eq]
    | (rename_i x; obtain ⟨_, e⟩ := from_err (T := session.Done) x; rw [e])
    | (refine bind_congr fun _ => ?_)
    | split
    | rfl

theorem taken : Taken := by
  refine ⟨fun r st id b h => (round_bare r st id b h).symm, fun r st b => finish_bare r st b, fun _ => rfl, ?_⟩
  intro H st π m r hh e
  have h2 := hh.2.1
  have hc := hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [e] at h2
  rw [if_neg (by rw [← h2]; simp [stepNumber])] at hc
  rw [bare, ← hc]
end Taken

/-! ## After an end -/

section Ends
variable [varve.Ext] {H : Calls} {st : setup.Setup} {π : Process} {id : setup.Identity}
  {m : _root_.Seed.Session.Member (model st) (types st)} {r : session.Member}

/-- The posts of a delivery are read, or its framing breaks. -/
theorem posts_is (hH : CallsAre H) (hL : Laws H) (hr : Ready H st π id) (hh : Holds H st π m r) {s} (e : r.last = some s)
    (b : Slice U8) :
    session.Member.posts r st s b ⦃ o => match o with
      | .Ok _ => (delivered H st π m r (nats b.val)).isSome
      | .Err a => a = .Malformed ∧ delivered H st π m r (nats b.val) = none ⦄ := by
  have a1 := (setup_sizes hr.2.1).1
  have m1 := hh.1
  have m2 := hr.2.2.2.2.2.1
  have m3 := hr.2.2.2.2.2.2.1
  have h2 := hh.2.1
  rw [e] at h2
  have n0 : number m.last ≠ 0 := by rw [← h2]; cases s <;> simp [stepNumber]
  have ks : (if number m.last = 1 then st.keys else r.keys) = if s = .Join then st.keys else r.keys := by
    rw [← h2]; cases s <;> simp [stepNumber]
  have ko : Log.KeysOk (if s = .Join then st.keys else r.keys) := by
    split
    · exact hr.2.2.1
    · have := hh.2.2.2.2.2.2.2.2.1
      have l1 := congrArg List.length this.1
      have l2 := congrArg List.length this.2
      simp only [words, Rust.nats_length, List.length_map] at l1 l2
      refine ⟨l1.trans l2.symm, fun k hk => ?_⟩
      rw [this.2] at hk
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
      obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hj
      obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.1 hz
      exact hL.2.2.2.2.2 _ _ hx
  have rd : session.Member.posts r st s b = log.read st.n (if s = .Join then st.keys else r.keys) r.context
      (IScalar.hcast .U8 (read_discriminant s : Isize)) r.me b := by
    unfold session.Member.posts
    simp only [step_eq]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    by_cases c : s = .Join <;> simp [c]
  rw [rd]
  refine spec_mono ((log_claim.2.1.2.2.2.1 H.toCalls st.n _ r.context _ r.me b (CallsAre.log_is hH) ko).2 (by omega)) ?_
  rintro o ⟨ho, -⟩
  rw [if_pos (by omega), step8, h2, m1] at ho
  rw [delivered, if_neg n0, ks]
  cases hp : Log.posts H.toCalls st.n.val (if s = .Join then st.keys else r.keys) (dig r.context) (number m.last) π.me
    (nats b.val) <;> rw [hp] at ho <;> rcases o with v | a
  · cases ho
  · exact ⟨Sum.inr.inj ho, rfl⟩
  · rfl
  · cases ho

omit [varve.Ext] in
theorem tally_nil (fr : deal.Frame) (held : Slice count.Held) (ps : Slice log.Post) (b : Slice U8) (h : held.val = []) :
    count.tally fr held ps b ⦃ o => o = (false, held) ⦄ := by
  unfold count.tally count.tally_loop
  refine range_loop _ 0 (fun _ (x : Slice count.Held × Bool) => x = (held, false)) _ _ _ (by simp [h]) (by simp) rfl ?_ ?_
  · intro k _ _ _ hk; omega
  · rintro it _ e rfl
    unfold count.tally_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, rfl⟩

theorem settle_nil (fr : deal.Frame) (held : Slice count.Held) (ps : Slice log.Post) (b : Slice U8) (h : held.val = []) :
    count.settle fr held ps b ⦃ o => o = held ⦄ := by
  unfold count.settle count.settle_loop
  refine range_loop _ 0 (fun _ (x : Slice count.Held) => x = held) _ _ _ (by simp [h]) (by simp) rfl ?_ ?_
  · intro k _ _ _ hk; omega
  · rintro it _ e rfl
    unfold count.settle_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, rfl⟩

theorem file_nil (ht : 1 ≤ st.t.val) (h : r.held.val = []) :
    session.Member.file r st id ⦃ o => o = (.Err .TooFew, dropped r) ⦄ := by
  unfold session.Member.file
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (counted_spec _ st.t) fun c hc => ?_
  have : c.val.length = 0 := by rw [hc, h]; rfl
  rw [if_pos (by scalar_tac)]
  exact ret rfl

omit [varve.Ext] in
/-- A member that holds its seed is not erased. -/
theorem not_erased (h : r.seed.owner.val ≠ 0) : session.Member.erased r ⦃ y => y = false ⦄ := by
  have : ¬ r.seed.owner = 0#u16 := fun e => h (e ▸ rfl)
  unfold session.Member.erased source.Source.is_spent
  simp only [wraps, bind_tc_ok, uncurry_apply_pair, this, decide_false]
  split_ifs <;> simp_all

theorem no_table (hm : Reached H st π m) (hh : Holds H st π m r) (hn : number m.last ≠ 10) : r.table = none := by
  have t := (Reached.inv hm).table
  have := hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases e : m.table with _ | x
  · rwa [e] at this
  · simp [e, hn] at t

theorem finish_order (b : Slice U8) (h : r.table = none) : session.Member.finish r st b ⦃ o => o = (.Err .Order, r) ⦄ := by
  unfold session.Member.finish
  rw [name_test]
  simp only [h, ite_self]
  exact ret rfl

theorem dropped_claim : Dropped := by
  intro H st π id m r b hH hL hr hm hh hn
  have a := setup_sizes hr.2.1
  have m2 := hr.2.2.2.2.2.1
  have h2 := hh.2.1
  have h4 := hh.2.2.2.1
  have h10 := hh.2.2.2.2.2.2.2.2.2.1
  rw [if_pos (by omega)] at h4 h10
  obtain ⟨fr, hf, -⟩ := Option.map_eq_some_iff.1 h10
  refine ⟨?_, finish_order b (no_table (r := r) hm hh (by omega)), not_erased ?_⟩
  swap
  · have : r.seed.owner.val = π.me := congrArg (·.2.1) h4
    show r.seed.owner.val ≠ 0
    omega
  have hs : r.last = some .State ∨ r.last = some .Answer := by
    rcases e : r.last with _ | s <;> rw [e] at h2
    · simp [stepNumber] at h2; omega
    · cases s <;> simp [stepNumber] at h2 ⊢ <;> omega
  unfold session.Member.step
  rw [name_test, if_pos (decide_eq_true (show (dropped r).sid = st.sid from hh.2.2.2.2.2.1.2.1))]
  simp only [show (dropped r).last = r.last from rfl]
  rcases hs with e | e <;> simp only [e] <;> refine spec_bind (posts_is hH hL hr hh e b) fun o ho => ?_ <;> rcases o with v | x
  · simp only [wraps, bind_tc_ok, orMalformed, show _ = true from ho, if_true]
    unfold session.Member.answer
    simp only [wraps, bind_tc_ok, uncurry_apply_pair, show (dropped r).frame = some fr from hf]
    refine spec_bind (tally_nil fr _ _ b rfl) ?_
    rintro _ rfl
    simp only [uncurry_apply_pair, Bool.false_eq_true, if_false]
    exact spec_mono (file_nil (by omega) rfl) fun o e => e.trans (by simp only [dropped, hf])
  · obtain ⟨rfl, h⟩ := ho
    simp only [wraps, bind_tc_ok, orMalformed, h]
    exact ret rfl
  · simp only [wraps, bind_tc_ok, orMalformed, show _ = true from ho, if_true]
    unfold session.Member.settle
    simp only [wraps, bind_tc_ok, uncurry_apply_pair, show (dropped r).frame = some fr from hf]
    refine spec_bind (settle_nil fr _ _ b rfl) ?_
    rintro _ rfl
    exact spec_mono (file_nil (by omega) rfl) fun o e => e.trans (by simp only [dropped, hf])
  · obtain ⟨rfl, h⟩ := ho
    simp only [wraps, bind_tc_ok, orMalformed, h]
    exact ret rfl

theorem finished_claim : Finished := by
  intro H st π id m r b hH hL hr hm hh ht
  have t := (Reached.inv hm).table
  have hn : number m.last = 10 := by
    rcases e : m.table with _ | x
    · exact absurd e ht
    · simpa [e] using t
  have h2 := hh.2.1
  have e : r.last = some .Show := by
    rcases e : r.last with _ | s <;> rw [e, hn] at h2
    · cases h2
    · cases s <;> first | rfl | cases h2
  refine ⟨?_, finish_order b rfl, ?_⟩
  · unfold session.Member.step
    rw [name_test, if_pos (decide_eq_true (show (finished r).sid = st.sid from hh.2.2.2.2.2.1.2.1))]
    simp only [show (finished r).last = r.last from rfl, e]
    refine spec_bind (posts_is hH hL hr hh e b) fun o ho => ?_
    rcases o with v | x
    · simp only [wraps, bind_tc_ok, orMalformed, show _ = true from ho, if_true]
      exact ret rfl
    · obtain ⟨rfl, h⟩ := ho
      simp only [wraps, bind_tc_ok, orMalformed, h]
      exact ret rfl
  · obtain ⟨-, -, -, h4, h5, -, -, h8, -, -, h11, h12, h13, -⟩ := hh
    rw [if_neg (by omega)] at h4 h5 h8 h11 h12 h13
    have s1 : r.seed.owner = 0#u16 := UScalar.eq_of_val_eq (congrArg (·.2.1) h4)
    have s2 : r.bound.owner = 0#u16 := UScalar.eq_of_val_eq (congrArg (·.2.1) h5)
    show session.Member.erased r ⦃ _ ⦄
    unfold session.Member.erased source.Source.is_spent
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    simp [Option.map_eq_none_iff.1 h11, List.map_eq_nil_iff.1 h12, List.map_eq_nil_iff.1 h13, h8, s1, s2]

/-- A join whose keys cannot be made keeps the session's signing key, if that one was made. -/
theorem join_pinned {H : Calls} {st : setup.Setup} {π : Process} {id : setup.Identity} {r : session.Member}
    (hH : CallsAre H) (hL : Laws H) (hs : sourceOf r.seed = (π.seed, π.me, dig st.sid)) (hm : r.me.val = π.me)
    (lt : π.me < 256) (hk : phaseKeys H st π = none) :
    session.Member.impl.join r st id ⦃ o => o = (.Err .TooFew, { r with signer :=
      ((H.phasePair (H.drawKey π.seed π.me (dig st.sid) 6 0)).map (·.1)).or r.signer }) ⦄ := by
  have big := usize_big
  have ho : r.seed.owner.val = π.me := congrArg (·.2.1) hs
  unfold session.Member.impl.join count.kem_seed
  (try dsimp only); refine spec_bind (source_wide_spec H hH r.seed 0#u8 0#u16 (by omega)) ?_; rintro z hz
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (CallsAre.kemKey_is hH _) ?_; rintro body hb
  have eb : nats body.val = H.kemKey (env H st π).seed := by
    rw [hb, hz]
    exact congrArg (fun s : Key × ℕ × Dig => H.kemKey (H.drawWide s.1 s.2.1 s.2.2 0 0)) hs
  have lb : body.val.length = 1568 := by rw [← Rust.nats_length, eb]; exact (hL.1 _).1
  (try dsimp only); refine spec_bind (signer_is hH r.seed (by omega)) ?_; rintro o ho'
  rw [hs] at ho'
  unfold phaseKeys at hk
  dsimp only at ho'
  rw [← ho'] at hk ⊢
  rcases o with _ | ⟨s, k⟩
  · simp only [wraps, bind_tc_ok, uncurry_apply_pair]; exact ret rfl
  have lk : k.val.length = 2592 := by rw [← Rust.nats_length]; exact hL.2.2.1 _ _ ho'.symm
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (extend_spec body _ (by simp; omega)) ?_; rintro b1 hb1
  split
  · rename_i c
    have c : st.plan.count.val ≠ 0 := by scalar_tac
    simp only [Option.map_some, Option.bind_some, if_neg c] at hk
    (try dsimp only); refine spec_bind (phase_seed_is hH r.seed r.me st.sid (by omega)) ?_; rintro s1 hs1
    rw [hs, hm] at hs1
    (try dsimp only); refine spec_bind (signer_is hH s1 (by rw [show s1.owner.val = π.me from congrArg (·.2.1) hs1]; exact lt)) ?_; rintro o1 ho1
    rw [hs1] at ho1
    unfold phaseSeed at hk
    rw [← ho1] at hk
    rcases o1 with _ | ⟨s', k'⟩
    · simp only [wraps, bind_tc_ok, uncurry_apply_pair]; exact ret rfl
    · simp at hk
  · rename_i c
    have c : st.plan.count.val = 0 := by scalar_tac
    simp [c] at hk

theorem unjoined : Unjoined := by
  intro H st π id r s b hH hL hr hk hh
  have ht := hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨h1, h2, -, h4, -, h6, -⟩ := hh
  have m2 := hr.2.2.2.2.2.1
  have hl : r.last = none := by
    rcases e : r.last with _ | s
    · rfl
    · rw [e] at h2; cases s <;> cases h2
  refine ⟨?_, finish_order b ht, not_erased ?_⟩
  · unfold session.Member.step
    rw [name_test, if_pos (decide_eq_true (show ({ r with signer := s } : session.Member).sid = st.sid from h6.2.1))]
    simp only [hl]
    exact join_pinned (π := π) hH hL (by exact h4) (by exact h1)
      (by have := hr.2.2.2.2.2.2.1; have := hr.2.1.2.1; omega) hk
  · have : r.seed.owner.val = π.me := congrArg (·.2.1) h4
    show r.seed.owner.val ≠ 0
    omega
end Ends

theorem other [varve.Ext] : Other := fun r st id b ne => by
  unfold session.Member.step session.Member.finish
  rw [name_test, name_test, if_neg (by simpa using ne), if_neg (by simpa using ne)]
  exact ⟨rfl, rfl⟩

theorem after : After := fun {_} => ⟨taken, dropped_claim, finished_claim, unjoined, other⟩

end Refine.Seed.Session.Proof
