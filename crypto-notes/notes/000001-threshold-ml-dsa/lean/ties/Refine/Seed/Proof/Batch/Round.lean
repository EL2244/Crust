import Refine.Seed.Proof.Batch.Follow
import Refine.Seed.Proof.Batch.Early
import Refine.Seed.Proof.Batch.Late
import Refine.Seed.Proof.Batch.Last
import Refine.Seed.Proof.Batch.Record

/-! # One round of a batch -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising
attribute [local irreducible] keysWidth ranks squaresList

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}

open _root_.Seed.Phase (Lacking joinsIn note)

theorem noted_parts {bs s k j x} (hn : 4 ≤ st.n.val) (h : Noted H st bs s k j x) :
    1 < x.parts.length ↔ x.parts.length = st.n.val := by
  obtain ⟨hd, -, -, -, -, e, -⟩ := h
  rw [e]
  split
  · rename_i f; rw [digestsIn_length]; have := f.2.1; omega
  · simp; omega

theorem Outcome.abort {id k out e e' o} (h : Outcome H st γ π c t r id k out e o) (he : ∀ m', out = some (m', none) → e = e') :
    Outcome H st γ π c t r id k out e' o := by
  rcases out with _ | ⟨m', _ | y⟩
  · exact h
  · exact he m' rfl ▸ h
  · exact h

theorem Holds.trail {t' : Trail} (h : Holds H st γ π m c t r) (h1 : t'.posted = t.posted) (h2 : t'.first = t.first) :
    Holds H st γ π m c t' r := by
  obtain ⟨p, f, d⟩ := t
  obtain ⟨p', f', d'⟩ := t'
  cases h1; cases h2; exact h

/-- A post, or the part or slice that it names, did not come. -/
def LackAt (q : _root_.Seed.Phase.Plan F (types st)) (me : F) : Option (Got F (types st)) → Prop
  | none => True | some (.deal d, y, _) => q.part y ≠ d.1 me
  | some (.spread y, a, c) => ¬ _root_.Seed.Phase.Came q (y me) a c
  | some (.malformed t _, a, _) => (t = .deal ∨ t = .spread) ∧ a = none | _ => False
theorem lacking_at (q e X s) : Lacking q e m X s ↔ ∃ j ∈ active q m, LackAt (st := st) q e.me (X s j) := by
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rcases X s j with _ | ⟨y, a, z⟩
  · rfl
  · cases y <;> rfl

theorem stepOf_some {s : Step} (hs : s.noted) (q T e X X') : stepOf q T e m X X' s ≠ none := by
  have f : _root_.Seed.Phase.follow q e m X ≠ none := by
    unfold _root_.Seed.Phase.follow; split
    · nofun
    · split
      · split <;> nofun
      · nofun
  unfold stepOf
  split
  · exact f
  cases s <;> first | exact absurd hs (by decide) | dsimp only
  · unfold _root_.Seed.Phase.deal; split_ifs <;> nofun
  · nofun
  · unfold _root_.Seed.Phase.spread; split <;> nofun
  · nofun
  · unfold _root_.Seed.Phase.decide; split
    · nofun
    · split
      · exact f
      · nofun
  · exact f

/-- The abort where the machine posts nothing, on the posts X. -/
noncomputable def refuse (H : Calls) (γ : Ground) (m : Member F (types st)) (X : Step → F → Option (Got F (types st))) : Abort :=
  if m.last = some .join ∧ ∀ j ∈ activeOf st m, (joinsIn (planOf H st γ m) m X j).isSome then .Order else .TooFew

variable [varve_keys.Ext] {id : setup.Identity} {k : ext.SigningKey} {b : Slice U8} {ps : Slice log.Post}
  (w : World H st γ π c m t r)
include w

/-- A post or a part is lacking for the code exactly if it is for the machine. -/
theorem lacking_iff {s} (hl : m.last = some s) (hs : s.early)
    (h : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) (context (planOf H st γ m) m s) s))
    (f : number s ∈ [18, 20, 25] → Fitted H st π.me (postOf H st π m c (nats b.val) (context (planOf H st γ m) m s) s)) :
    (ps.val.length < #(activeOf st m) ∨ number s ∈ [18, 20, 25] ∧ ∃ p ∈ ps.val, 1 < p.parts.val.length ∧ p.part = none) ↔
      Lacking (planOf H st γ m) (env H st π) m (heard H st γ π c m (nats b.val)) s := by
  have hn := w.ok.2.1
  have hX : heard H st γ π c m (nats b.val) s = fun j =>
    (postOf H st π m c (nats b.val) (context (planOf H st γ m) m s) s j).map (bodyOf H st π m s j) := rfl
  have nt := fun j y => postOf_noted (H := H) (π := π) (m := m) (c := c) (k := context (planOf H st γ m) m s)
    (s := s) (j := j) (x := y) (nats_lt b.val)
  have hw : m.went = false := by rw [w.inv.went, last_some hl]; cases s <;> first | rfl | cases hs
  rw [lacking_at, hX, active_planOf, h.short hn]
  generalize postOf H st π m c (nats b.val) (context (planOf H st γ m) m s) s = x at *
  obtain ⟨_, _, _, _, g⟩ := h.reads
  have one : ∀ j y, x j = some y → (LackAt (planOf H st γ m) π.me (some (bodyOf H st π m s j y)) ↔
      number s ∈ [18, 20, 25] ∧ 1 < y.parts.length ∧ y.part = none) := fun j y e => by
    rw [noted_parts w.ok.1 (nt j y e).2]
    cases s <;> first | exact absurd hs (by decide) | skip
    · simp only [bodyOf]; split_ifs <;> simp [number, LackAt]
    · obtain ⟨f1, f2⟩ := f (by decide)
      simp only [bodyOf]
      split
      · rename_i l el
        have a : y.parts.length = st.n.val := by by_contra d; rw [if_neg d] at el; cases el
        show H.S.part (partBytes _ _) ≠ digestsOf H st y.parts π.me ↔ _
        cases ep : y.part with
        | none =>
          simp only [Option.elim_none, a, number, and_true, List.mem_cons, true_or, iff_true]
          split
          · rename_i d; rw [d]; exact w.ready.2.2.2.2.2.1.symm
          · rename_i d; exact fun u => d u.symm
        | some z =>
          rw [Option.elim_some, partBytes_partOf _ _ ((h.bytes hn e).2.2 z ep), digest_mine w (f1 j y e z ep)]
          simp
      · split_ifs with d <;> simp [number, d, LackAt]
    · simp [bodyOf, number, LackAt]
    · obtain ⟨f1, f2⟩ := f (by decide)
      by_cases a : y.parts.length = st.n.val
      · obtain ⟨z, u, v, e1, e2, -⟩ := came_iff w hw j a fun z hz => ⟨f1 j y e z hz, (h.bytes hn e).2.2 z hz⟩
        rw [e1]
        exact (not_congr e2).trans (by simp [a, number])
      · simp [bodyOf, a, LackAt]
  constructor
  · rintro (⟨j, a, e⟩ | ⟨a, p, hp, d⟩)
    · exact ⟨j, a, by simp only [e, Option.map_none]; trivial⟩
    · refine ⟨_, h.active p hp, ?_⟩
      simp only [g.at hn hp, Option.map_some]
      exact (one _ _ (g.at hn hp)).2 ⟨a, by simpa [msgOf] using d⟩
  · rintro ⟨j, a, d⟩
    cases e : x j with
    | none => exact .inl ⟨j, a, e⟩
    | some y =>
      simp only [e, Option.map_some] at d
      obtain ⟨d1, d2⟩ := (one j y e).1 d
      obtain ⟨p, hp, -, rfl⟩ := (g.inbox _ _).1 e
      exact .inr ⟨d1, p, hp, by simpa [msgOf] using d2⟩

omit w in
/-- The step that follows the post s. -/
def run (r : varve_keys.batch.Member) (st : setup.Setup) (id : setup.Identity) (ps : Slice log.Post) (b : Slice U8) :
    varve_keys.batch.Step → Result (core.result.Result (alloc.vec.Vec U8) Abort × varve_keys.batch.Member)
  | .Join => r.deal st id ps b | .Deal => r.state id ps b | .State => r.spread st id ps b | .Spread => r.gather st id ps b
  | .Gather => r.decide st id ps b | .Decide => r.follow st id ps b | .Digits => r.spread_keys st id ps b
  | .SpreadKeys => r.gather_keys st id ps b | .GatherKeys => r.show st id ps b | _ => ok (.Err .Order, r)

theorem run_spec (hk : signer H st π = some k) (s : varve_keys.batch.Step) (hl : m.last = some (toStep s))
    (h1 : toStep s ≠ .reveal) (h2 : toStep s ≠ .show) (hd : 25 ≤ last st m → m.digits.isSome)
    (hid : Log.SigningOk id.signing)
    (hb : Log.entriesFrom (nats b.val) 0 ≠ none)
    (h : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) (context (planOf H st γ m) m (toStep s)) (toStep s)))
    (x') : run r st id ps b s ⦃ o => (number (toStep s) ∈ [18, 20, 25] → Fitted H st π.me
      (postOf H st π m c (nats b.val) (context (planOf H st γ m) m (toStep s)) (toStep s))) →
      ¬ (¬ (planOf H st γ m).timely ∧ (toStep s).early ∧
        Lacking (planOf H st γ m) (env H st π) m (heard H st γ π c m (nats b.val)) (toStep s)) →
      Outcome H st γ π c t r id k (stepOf (planOf H st γ m) (tables H st) (env H st π) m (heard H st γ π c m (nats b.val)) x'
        (toStep s)) (refuse H γ m (heard H st γ π c m (nats b.val))) o ⦄ := by
  have other : toStep s ≠ .join → refuse H γ m (heard H st γ π c m (nats b.val)) = .TooFew := fun a =>
    if_neg fun d => a (Option.some.inj (hl.symm.trans d.1))
  have n := last_some hl
  cases s
  · refine spec_mono (deal_step w hk hl h) fun o ho _ d => ?_
    unfold stepOf
    rw [if_neg d]
    refine ho.abort fun m' e => (if_pos ⟨hl, fun j hj => ?_⟩).symm
    unfold _root_.Seed.Phase.deal at e
    split_ifs at e with a
    · cases e
    · by_contra u; exact a ⟨j, (active_planOf ..).symm ▸ hj, by simpa using u⟩
    · cases e
  · exact spec_mono (state_step w hk hl h) fun o ho f d => by unfold stepOf; rw [if_neg d, other nofun]; exact ho (f (by decide)).1
  · exact spec_mono (spread_step w hk hl h) fun o ho f d => by unfold stepOf; rw [if_neg d, other nofun]; exact ho
  · exact spec_mono (gather_step w hk hl h) fun o ho f d => by unfold stepOf; rw [if_neg d, other nofun]; exact ho (f (by decide))
  · exact spec_mono (decide_step w hk hl hb h) fun o ho f d => by unfold stepOf; rw [if_neg d, other nofun]; exact ho
  · exact spec_mono (follow_step w hk (n.le.trans (by decide)) hb h) fun o ho f d => by
      unfold stepOf; rw [if_neg d, other nofun]; exact ho
  · exact absurd rfl h1
  · exact spec_mono (spread_keys_step w hk hl h) fun o ho f d => by unfold stepOf; rw [if_neg d, other nofun]; exact ho
  · exact spec_mono (gather_keys_step w hk hl h) fun o ho f d => by
      unfold stepOf; rw [if_neg d, other nofun]; exact ho (f (by decide)).1
  · exact spec_mono (show_step w hk hl (hd (n.ge.trans' (by decide))) hid h) fun o ho f d => by unfold stepOf; rw [if_neg d, other nofun]; exact ho
  · exact absurd rfl h2

/-- After the notes: the member waits if a post is lacking, and else takes the step. -/
theorem step_spec (hk : signer H st π = some k) (s : varve_keys.batch.Step) (hl : m.last = some (toStep s))
    (h1 : toStep s ≠ .reveal) (h2 : toStep s ≠ .show) (hd : 25 ≤ last st m → m.digits.isSome)
    (hid : Log.SigningOk id.signing)
    (hb : Log.entriesFrom (nats b.val) 0 ≠ none)
    (h : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) (context (planOf H st γ m) m (toStep s)) (toStep s)))
    (x') : (if st.plan.timely then run r st id ps b s else do
        let i4 ← 17#isize + 4#isize
        if IScalar.hcast .U8 (read_discriminant s : Isize) < IScalar.hcast .U8 i4 then do
          let y ← varve_keys.batch.lacking r.active.slice s ps
          if y then r.wait st id b else run r st id ps b s
        else run r st id ps b s) ⦃ o => (number (toStep s) ∈ [18, 20, 25] → Fitted H st π.me
      (postOf H st π m c (nats b.val) (context (planOf H st γ m) m (toStep s)) (toStep s))) →
      Outcome H st γ π c t r id k (stepOf (planOf H st γ m) (tables H st) (env H st π) m (heard H st γ π c m (nats b.val)) x'
        (toStep s)) (refuse H γ m (heard H st γ π c m (nats b.val))) o ⦄ := by
  have go := run_spec (id := id) w hk s hl h1 h2 hd hid hb h x'
  have n := last_some hl
  have s8 := bstep8 s
  split
  · rename_i a; exact spec_mono go fun o ho f => ho f fun d => d.1 a
  rename_i a
  (try dsimp only); refine spec_bind (step_add 4#isize (by simp)) ?_; rintro i hi
  have e : (toStep s).early ↔ number (toStep s) < 21 := by cases s <;> simp [toStep, number, Step.early]
  split
  swap
  · exact spec_mono go fun o ho f => ho f fun d => by have := e.1 d.2.1; scalar_tac
  have ea := e.2 (by scalar_tac)
  (try dsimp only); refine spec_bind (lacking_spec r.active.slice s ps) ?_; rintro y hy
  rw [show r.active.slice.val.length = _ from w.active_length] at hy
  split
  · rename_i d
    refine spec_mono (wait_step w hk (by have := e.1 ea; omega) hb) fun o ho f => ?_
    have la := (lacking_iff w hl ea h f).1 (hy.1 d)
    unfold stepOf
    rw [if_pos ⟨a, ea, la⟩, refuse, if_neg]
    · exact ho
    rintro ⟨u, v⟩
    have es : toStep s = .join := Option.some.inj (hl.symm.trans u)
    rw [es] at la
    obtain ⟨j, hj, la⟩ := la
    have := v j (active_planOf (γ := γ) m m ▸ hj)
    unfold joinsIn at this
    rw [if_pos hj] at this
    split at this
    · rename_i u; rw [u] at la; exact la
    · cases this
  · rename_i d
    exact spec_mono go fun o ho f => ho f fun u => d (hy.2 ((lacking_iff w hl ea h f).2 u.2.2))

/-- The world of the state that has noted the posts of the last step, with the marks tw. -/
theorem World.noted {s} (hl : m.last = some s) (hs : s ≠ .reveal) {b : List ℕ} (hb : ∀ y ∈ b, y < 256) {tw x}
    (ht : tw ⊆ activeOf st m)
    (hx : Rec st (trailTo H st γ π m c t b (noted (planOf H st γ m) m (inboxOf H st γ π m c t b) s)).first tw x) :
    let n := noted (planOf H st γ m) m (inboxOf H st γ π m c t b) s
    World H st γ π c { n with twice := tw } (trailTo H st γ π m c t b n) { r with record := x } := by
  intro n
  obtain ⟨a, d, e⟩ : ∃ a d, n = { m with seen := a, twice := d } := by
    unfold n Proof.noted; split <;> exact ⟨_, _, rfl⟩
  have k := (w.inv.toCore.noted (planOf H st γ m) (inboxOf H st γ π m c t b) s).stay
  have i : Inv H st γ π c n (trailTo H st γ π m c t b n) := by
    refine w.inv.grow (n' := n) hb ?_ rfl rfl (fun _ => by rw [e]) k.core
    unfold n Proof.noted; split
    · exact grows_note (active_planOf ..) ((under_context w.inv.toCore hl ‹_› w.inv.toCore.stay).keep rfl rfl fun _ => rfl)
    · exact .refl
  have p : (trailTo H st γ π m c t b n).posted = t.posted := by
    have : m.last ≠ some .reveal := by rw [hl]; simpa using hs
    rw [w.inv.posted this, e]; exact if_neg this
  refine ⟨w.calls, w.ready, w.fits, w.admits, ⟨⟨i.batch, i.out, i.joins, i.posted, i.early, i.framed, i.went,
    i.unvalued, i.valued, i.values, i.squares, i.squared, i.held⟩, i.first, i.unseen, e ▸ ht⟩, ?_⟩
  have h := w.holds
  generalize trailTo H st γ π m c t b n = u at p hx ⊢
  rw [e]
  rw [holds_iff] at h ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, -,
    a26⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, p ▸ a11, p ▸ a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    hx, a26⟩

omit w in
/-- The step of a round, on any state that keeps the invariant. -/
theorem round_of (w : World H st γ π c m t r) {id : setup.Identity} (b : Slice U8) {k : ext.SigningKey}
    (hk : signer H st π = some k) (hid : Log.SigningOk id.signing) (hd : 25 ≤ last st m → m.digits.isSome)
    (h1 : m.last ≠ some .reveal) (h2 : m.last ≠ some .show) :
    varve_keys.batch.Member.step r st id b ⦃ o =>
      let b := Rust.nats b.val
      Clashes H st γ π m c t b ∨ Repeats H st γ π m c t b ∨
      if m.last ≠ none ∧ Log.entriesFrom b 0 = none then o = (.Err .Malformed, r) else
      match next H st γ π m c t b with
      | none => o = (.Err .TooFew, r)
      | some (m', y) => Holds H st γ π m' c (trailTo H st γ π m c t b m') o.2 ∧ match y with
        | none => o.1 = .Err (refusal H st γ π m c t b)
        | some y => Log.outcome octets o.1 = (reply H st γ π m' id.signing k y).elim (.inr .Signing) .inl ⦄ := by
  have hH := w.calls; have hr := w.ready; have hf := w.fits; have ha := w.admits; have hh := w.holds
  have hb := nats_lt b.val
  have el := last_of hh.2.1
  rcases hl : r.last with _ | s
  · rw [hl] at el
    refine spec_mono (join_step w hk el.symm b) fun o ho => .inr (.inr ?_)
    rw [if_neg fun a => a.1 el.symm]
    have en : next H st γ π m c t (nats b.val) = _root_.Seed.Phase.join (planOf H st γ m) (tables H st) (env H st π) m := by
      unfold next _root_.Seed.Phase.round; rw [← el]; rfl
    rw [en]
    unfold _root_.Seed.Phase.join at ho ⊢
    split at ho
    · rename_i a
      rw [if_pos a]
      exact ⟨Holds.trail ho.1 rfl (before_start w.inv _ .join).2, ho.2⟩
    · rename_i a
      rw [if_neg a]; exact ho
  rw [hl] at el
  replace el : m.last = some (toStep s) := el.symm
  have s1 : toStep s ≠ .reveal := fun a => h1 (a ▸ el)
  have s2 : toStep s ≠ .show := fun a => h2 (a ▸ el)
  have ck : contexts H st γ π m c t (nats b.val) (toStep s) = context (planOf H st γ m) m (toStep s) := if_pos h1
  unfold varve_keys.batch.Member.step
  rw [session.Carry.impl.sid, bind_tc_ok, array_ne, bind_tc_ok, if_neg (by simp [w.own])]
  simp only [hl]
  (try dsimp only); refine spec_bind (w.read r rfl rfl rfl r.context (w.context_is el) s b) ?_; rintro o ho
  split at ho
  · rename_i e
    subst ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret (.inr (.inr (by rw [if_pos ⟨by simp [el], e⟩])))
  rename_i e
  obtain ⟨ps, rfl, q1, q2⟩ := ho
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (step_add 5#isize (by simp)) ?_; rintro i hi
  have s8 := bstep8 s
  have no : (toStep s).noted ↔ number (toStep s) ≤ 22 := by cases s <;> simp [toStep, number, Step.noted]
  obtain ⟨b1, b2⟩ := before_start w.inv (nats b.val) (toStep s)
  refine spec_bind (Pₘ := fun x => let n := noted (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)) (toStep s)
    ∃ tw ⊆ activeOf st m, Rec st (trailTo H st γ π m c t (nats b.val) n).first tw x ∧
      (¬ Repeats H st γ π m c t (nats b.val) → tw = n.twice) ∧ (¬ (toStep s).noted → x = r.record)) ?_ ?_
  · split
    · have a := no.2 (by scalar_tac)
      refine spec_mono (note_model w.ok w.inv s a b1 ck ps.slice q1 (b2 ▸ rec_iff.1 hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        w.inv.twice) fun x ⟨_, tw, c1, c2, c3⟩ => ?_
      simp only [noted, a, if_true]
      exact ⟨tw, c1, c2, fun d => c3 rfl fun ⟨j, g⟩ => d ⟨_, j, .inl el, g⟩, fun d => absurd trivial d⟩
    · have a : ¬ (toStep s).noted := fun a => by have := no.1 a; scalar_tac
      simp only [noted, a, Bool.false_eq_true, if_false]
      exact ret ⟨_, w.inv.twice, b2 ▸ rec_iff.1 hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun _ => rfl, fun _ => rfl⟩
  rintro x ⟨tw, c1, c2, c3, c4⟩
  have w1 := w.noted el s1 hb c1 c2
  have en := round_eq el (planOf H st γ m) (tables H st) (env H st π) (inboxOf H st γ π m c t (nats b.val))
  rw [view_heard h1] at en
  generalize hn : noted (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)) (toStep s) = n at *
  obtain ⟨a, d, rfl⟩ : ∃ a d, n = { m with seen := a, twice := d } := by
    rw [← hn]; unfold noted; split <;> exact ⟨_, _, rfl⟩
  have go := step_spec (id := id) (ps := ps.slice) w1 hk s el s1 s2 hd hid e q1 (inboxOf H st γ π m c t (nats b.val))
  refine spec_mono (Eq.mp (congrArg (fun z => spec z _) (by rw [hl]; cases s <;> rfl)) go) fun o ho => ?_
  by_cases R : Repeats H st γ π m c t (nats b.val)
  · exact .inr (.inl R)
  obtain rfl : tw = d := c3 R
  by_cases C : Clashes H st γ π m c t (nats b.val)
  · exact .inl C
  replace ho := ho fun p => q2.resolve_right fun ⟨j, y, g⟩ => C ⟨_, el, p, j, y, ck ▸ g⟩
  refine .inr (.inr ?_)
  rw [if_neg fun u => e u.2, next, en]
  have er : refusal H st γ π m c t (nats b.val) = refuse H γ m (heard H st γ π c m (nats b.val)) := by
    rw [refusal, view_heard h1]; rfl
  change Outcome H st γ π c _ _ id k (stepOf (planOf H st γ m) (tables H st) (env H st π) { m with seen := a, twice := tw }
    (heard H st γ π c m (nats b.val)) (inboxOf H st γ π m c t (nats b.val)) (toStep s))
    (refuse H γ m (heard H st γ π c m (nats b.val))) o at ho
  cases es : stepOf (planOf H st γ m) (tables H st) (env H st π) { m with seen := a, twice := tw }
    (heard H st γ π c m (nats b.val)) (inboxOf H st γ π m c t (nats b.val)) (toStep s) with
  | none =>
    rw [es, c4 fun u => stepOf_some u _ _ _ _ _ es] at ho
    exact ho
  | some z =>
    obtain ⟨m', y⟩ := z
    rw [es] at ho
    have mv := w1.inv.toCore.step (π := π) (t := t) (m₀ := m) el s1 rfl _ rfl (view_heard h1 _).symm es
    refine ⟨Holds.trail ho.1 ?_ ?_, by rw [er]; exact ho.2⟩
    · show (if _ then t.posted else _) = if _ then (if _ then _ else _) else _
      rw [if_neg h1, w.inv.posted h1]
    · funext u j; simp only [trailTo, after, mv.seen]

omit w in
theorem early_is (w : World H st γ π c m t r) (b : Slice U8) :
    varve_keys.batch.Member.early r st b ⦃ y => y = true ↔ Early H st γ π m c (nats b.val) ⦄ := by
  have el := last_of w.holds.2.1
  have hn := w.ok.2.1
  unfold varve_keys.batch.Member.early Early
  rcases hl : r.last with _ | s <;> rw [hl] at el
  · exact ret (iff_of_false nofun fun ⟨_, ⟨_, a, _⟩, _⟩ => by rw [← el] at a; cases a)
  replace el : m.last = some (toStep s) := el.symm
  have no (h : toStep s = .decide ∨ toStep s = .reveal ∨ toStep s = .show) : ¬ ∃ u ∈ m.last, u ≠ .decide ∧ u ≠ .reveal ∧ u ≠ .show ∧
      postOf H st π m c (nats b.val) (context (planOf H st γ m) m u) u π.me = none := fun ⟨u, a, b1, b2, b3, _⟩ => by
    obtain rfl := Option.some.inj (el.symm.trans a)
    tauto
  simp only [bstep_eq, bind_tc_ok, decide_eq_true_eq]
  split
  swap
  · exact ret (iff_of_false nofun fun a => ‹¬ _› a.1)
  split
  · subst_vars; exact ret (iff_of_false nofun fun a => no (.inl rfl) a.2.1)
  split
  · subst_vars; exact ret (iff_of_false nofun fun a => no (.inr (.inl rfl)) a.2.1)
  split
  · subst_vars; exact ret (iff_of_false nofun fun a => no (.inr (.inr rfl)) a.2.1)
  rename_i ti s1 s2 s3
  refine spec_bind (w.read r rfl rfl rfl r.context (w.context_is el) s b) fun o ho => ?_
  refine spec_bind (w.read r rfl rfl rfl r.base (k := .name (nameOf (planOf H st γ m) m)) w.base .Decide b) fun o' ho' => ?_
  split_ifs at ho ho' with e
  · subst ho
    exact ret (iff_of_false nofun fun a => a.2.2.1 e)
  obtain ⟨ps, rfl, q, -⟩ := ho
  obtain ⟨vs, rfl, q', -⟩ := ho'
  obtain ⟨_, _, _, _, k⟩ := q.reads
  obtain ⟨_, _, _, _, k'⟩ := q'.reads
  refine spec_bind (Log.Proof.by_spec ps.deref r.me) fun u hu => ?_
  have own : u = none ↔ postOf H st π m c (nats b.val) (context (planOf H st γ m) m (toStep s)) (toStep s) π.me = none := by
    rw [← Option.map_eq_none_iff (f := (·.val)), hu, List.idxOf?_eq_none_iff, Rust.deref_val, Option.eq_none_iff_forall_ne_some]
    refine ⟨fun a y c => ?_, fun a c => ?_⟩
    · obtain ⟨p, hp, e1, -⟩ := (k.inbox _ _).1 c
      have := k.range p hp
      have := w.me
      have : p.sender.val = r.me.val := by have := congrArg ZMod.val e1; rw [w.me_val, pt, fv, val_cast (by omega)] at this; omega
      exact a (List.mem_map.2 ⟨p, hp, UScalar.eq_of_val_eq this⟩)
    · obtain ⟨p, hp, e1⟩ := List.mem_map.1 c
      exact a _ ((k.inbox _ _).2 ⟨p, hp, e1 ▸ w.pt_me, rfl⟩)
  have mine : (∃ u ∈ m.last, u ≠ .decide ∧ u ≠ .reveal ∧ u ≠ .show ∧
      postOf H st π m c (nats b.val) (context (planOf H st γ m) m u) u π.me = none) ↔ u = none := by
    rw [el, own]
    refine ⟨fun ⟨_, a, h⟩ => Option.some.inj a ▸ h.2.2.2, fun a => ⟨_, rfl, ?_, ?_, ?_, a⟩⟩ <;> cases s <;> simp_all [toStep]
  split
  swap
  · rename_i c
    exact ret (iff_of_false nofun fun a => c (by rw [mine.1 a.2.1]; rfl))
  rename_i c
  simp only [lift, bind_tc_ok]
  refine spec_bind (Log.Proof.count_spec vs.deref b _ fun p hp => (k'.within p (Rust.deref_val vs ▸ hp)).1) fun i hi => ret ?_
  have n := Sees.count (ps := vs.slice) q' hn fun y => y.parts = [] ∧ y.body = []
  rw [decide_eq_true_iff, mine, show toStep .Decide = .decide from rfl] at *
  have e' : i.val = vs.slice.val.countP fun p => decide ((msgOf b.val p).parts = [] ∧ (msgOf b.val p).body = []) :=
    by rw [hi, Rust.deref_val]; exact List.countP_congr fun p _ => by simp [msgOf, Std.Array.empty, nats]
  exact ⟨fun a => ⟨ti, by cases u <;> simp_all [core.option.Option.is_none], e,
    lt_of_eq_of_lt (by rw [e']; convert n) (show i.val < st.t.val from a)⟩,
    fun a => show i.val < st.t.val from lt_of_eq_of_lt (by rw [e']; convert n.symm) a.2.2.2⟩

omit w in
theorem round : Round := fun _ _ _ _ _ _ _ _ r b _ hH hr hf ha hk hid hR hh h1 h2 =>
  have w := World.mk hH hr hf ha (Reached.inv hR) hh
  ⟨round_of w b hk hid (Reached.digits hR) h1 h2, by
    obtain ⟨y, e, hy⟩ := spec_imp_exists (early_is w b)
    unfold varve_keys.batch.Member.round wire.wipe_stack
    simp only [bind_tc_ok, e, hy]⟩

end Refine.Seed.Batch.Proof
