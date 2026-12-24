import Refine.Seed.Proof.Batch.Inv

/-! # Steps, reading a delivery and posting -/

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

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}

/-! ## Steps -/

/-- The machine's step of a step of the code. -/
def toStep : varve_keys.batch.Step → Step
  | .Join => .join | .Deal => .deal | .State => .state | .Spread => .spread | .Gather => .gather | .Decide => .decide
  | .Reveal => .reveal | .Digits => .digits | .SpreadKeys => .spreadKeys | .GatherKeys => .gatherKeys | .Show => .show
theorem number_toStep (s : varve_keys.batch.Step) : number (toStep s) = stepNumber (some s) := by cases s <;> rfl
theorem number_inj {s s' : Step} (h : number s = number s') : s = s' := by
  cases s <;> cases s' <;> first | rfl | exact absurd h (by decide)
theorem bstep8 (s : varve_keys.batch.Step) : (IScalar.hcast .U8 (read_discriminant s : Isize)).val = number (toStep s) := by
  cases s <;> simp [read_discriminant, varve_keys.batch.Step.read_discriminant, number, toStep, IScalar.hcast_val_eq]
theorem bstep16 (s : varve_keys.batch.Step) : (IScalar.hcast .U16 (read_discriminant s : Isize)).val = number (toStep s) := by
  cases s <;> simp [read_discriminant, varve_keys.batch.Step.read_discriminant, number, toStep, IScalar.hcast_val_eq]
theorem bstep_eq (s u : varve_keys.batch.Step) :
    varve_keys.batch.Step.Insts.CoreCmpPartialEqStep.eq s u = ok (decide (s = u)) := by
  cases s <;> cases u <;>
    simp [varve_keys.batch.Step.Insts.CoreCmpPartialEqStep.eq, read_discriminant, varve_keys.batch.Step.read_discriminant]
theorem last_of {r : Option varve_keys.batch.Step} (h : stepNumber r = last st m) : r.map toStep = m.last := by
  unfold last at h
  rcases r with _ | s <;> rcases e : m.last with _ | u <;> rw [e] at h
  · rfl
  · cases u <;> cases h
  · cases s <;> cases h
  · exact congrArg some (number_inj ((number_toStep s).trans h))
theorem parted_eq (s : varve_keys.batch.Step) :
    varve_keys.batch.parted s = ok (decide (number (toStep s) ∈ [18, 20, 25])) := by
  unfold varve_keys.batch.parted
  cases s <;> simp [bstep_eq, toStep, number]
/-- The number of a step, as the code adds it up. -/
theorem step_add (k : Isize) (h : 0 ≤ k.val ∧ k.val ≤ 10) :
    (17#isize + k : Result Isize) ⦃ i => ((IScalar.hcast .U8 i).val : ℤ) = 17 + k.val ⦄ := by
  step as ⟨i, hi⟩
  rw [IScalar.hcast_val_eq]
  simp only [UScalarTy.numBits] at *
  omega

/-! ## Posts -/

/-- The code's posts ps are the posts x of parties of A in the delivery b. -/
structure Sees (st : setup.Setup) (A : Finset F) (b : Slice U8) (ps : List log.Post) (x : F → Option Log.Message) : Prop where
  reads : ∃ H run step keys, Session.Proof.Reads H st run step keys b ps x
  active : ∀ p ∈ ps, pt p.sender ∈ A

/-- A post that names parts at a step that has none loses its body. -/
def strip (n : ℕ) (p : log.Post) : log.Post :=
  if n ∉ [18, 20, 25] ∧ p.parts.val ≠ [] then { p with body := { p.body with «from» := p.body.«to» } } else p

theorem post_clone (p : log.Post) : log.Post.Insts.CoreCloneClone.clone p = ok p := by
  obtain ⟨a, b, c, d, e, f, g⟩ := p
  unfold log.Post.Insts.CoreCloneClone.clone
  rw [parts_clone]
  cases f <;> simp [lift, array_clone, log.Span.Insts.CoreCloneClone.clone, core.option.Option.Insts.CoreCloneClone.clone]

theorem place_isSome {l : List U16} {x : U16} {o : Option Usize} (h : o.map (·.val) = l.idxOf? x) :
    o.isSome = decide (x.val ∈ nats l) := by
  have := place_none h
  cases o <;> simpa using this

theorem of_parties_spec (ps : Slice U16) (s : varve_keys.batch.Step) (posts : Slice log.Post) :
    varve_keys.batch.of_parties ps s posts ⦃ r =>
      r.val = (posts.val.filter fun p => p.sender.val ∈ nats ps.val).map (strip (number (toStep s))) ⦄ := by
  unfold varve_keys.batch.of_parties varve_keys.batch.of_parties_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec log.Post) => v.val.length ≤ k ∧
    v.val = ((posts.val.take k).filter fun p => p.sender.val ∈ nats ps.val).map (strip (number (toStep s)))) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro j it it' v hj e ⟨a1, a2⟩
    have hj : j.val < posts.val.length := by simpa using hj
    unfold varve_keys.batch.of_parties_loop.body
    simp only [e, bind_tc_ok, parted_eq]
    step as ⟨p, hp⟩
    rw [post_clone]
    simp only [bind_tc_ok]
    refine spec_bind (Pₘ := fun z => z = (it', strip (number (toStep s)) p)) ?_ ?_
    · unfold strip
      split
      · rename_i k; exact ret (by rw [if_neg fun a => a.1 (of_decide_eq_true k)])
      · rename_i k
        simp only [wraps, bind_tc_ok, uncurry_apply_pair]
        by_cases d : p.parts.val = []
        · simp [d]
        · simp [d, show number (toStep s) ∉ [18, 20, 25] by simpa using k]
    rintro _ rfl
    have es : (strip (number (toStep s)) p).sender = p.sender := by unfold strip; split <;> rfl
    (try dsimp only); refine spec_bind (place_spec ps _) ?_; rintro o ho
    have eo := place_isSome ho
    rw [es] at eo
    rw [take_succ _ hj, List.filter_append, List.map_append, ← a2, ← hp]
    cases o with
    | some a =>
      simp only [Option.isSome_some, if_true]
      step as ⟨v1, hv1⟩
      exact ⟨_, rfl, by simp [hv1]; omega, by simp [hv1, of_decide_eq_true eo.symm]⟩
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      exact ret ⟨_, rfl, by omega, by simp [of_decide_eq_false eo.symm]⟩
  · rintro it it' v e ⟨-, a2⟩
    unfold varve_keys.batch.of_parties_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a2⟩

theorem sees_strip {H' : Session.Calls} {run step keys b ps x} (h : Session.Proof.Reads H' st run step keys b ps x) (hn : st.n.val ≤ 128)
    (A : Finset F) (n : ℕ) :
    Sees st A b ((ps.filter fun p => p.sender.val ∈ numbers A).map (strip n)) fun j => if j ∈ A then
      (x j).map fun y => if n ∉ [18, 20, 25] ∧ y.parts ≠ [] then { y with body := [] } else y else none := by
  have es : ∀ p, (strip n p).sender = p.sender := fun p => by unfold strip; split <;> rfl
  have em : ∀ p, msgOf b.val (strip n p) = if n ∉ [18, 20, 25] ∧ (msgOf b.val p).parts ≠ [] then
      { msgOf b.val p with body := [] } else msgOf b.val p := fun p => by
    have : (msgOf b.val p).parts ≠ [] ↔ p.parts.val ≠ [] := by simp [msgOf]
    unfold strip
    simp only [this]
    split
    · simp [msgOf, spanOf, nats]
    · rfl
  have mem : ∀ p ∈ ps, (p.sender.val ∈ numbers A ↔ pt p.sender ∈ A) := fun p hp =>
    mem_numbers (by have := h.range p hp; omega)
  have all : ∀ {P : log.Post → Prop}, (∀ p ∈ ps, pt p.sender ∈ A → P (strip n p)) →
      ∀ p ∈ (ps.filter fun p => p.sender.val ∈ numbers A).map (strip n), P p := fun g p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨a1, a2⟩ := List.mem_filter.1 hq
    exact g q a1 ((mem q a1).1 (of_decide_eq_true a2))
  refine ⟨⟨{ H' with post := fun _ j _ => ((x j).map (·.id)).getD 0 }, run, step, keys, ?_, all fun p hp _ => es p ▸ h.range p hp,
    all fun p hp _ => ?_, fun j y => ?_, all fun p hp _ => ?_, all fun p hp _ => ?_⟩, all fun p _ a => es p ▸ a⟩
  · rw [List.pairwise_map]; simp only [es]; exact h.rise.filter _
  · have := h.within p hp
    unfold strip; split
    · exact ⟨⟨le_rfl, this.1.2⟩, this.2⟩
    · exact this
  · simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, h.inbox, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨a, _, ⟨p, hp, rfl, rfl⟩, rfl⟩
      exact ⟨_, ⟨p, ⟨hp, decide_eq_true ((mem p hp).2 a)⟩, rfl⟩, by rw [es], (em p).symm⟩
    · rintro ⟨_, ⟨p, ⟨hp, a⟩, rfl⟩, rfl, rfl⟩
      rw [es]
      exact ⟨(mem p hp).1 (of_decide_eq_true a), _, ⟨p, hp, rfl, rfl⟩, (em p).symm⟩
  · have e1 : (msgOf b.val (strip n p)).id = ((x (strip n p).sender.val).map (·.id)).getD 0 := by
      rw [es, show ((p.sender.val : ℕ) : F) = pt p.sender from rfl, h.at hn hp, em]; split <;> rfl
    have e2 : (msgOf b.val (strip n p)).parts = (msgOf b.val p).parts := by rw [em]; split <;> rfl
    rcases h.shape p hp with a | a
    · exact .inl ⟨e1, e2 ▸ a.2⟩
    · exact .inr ⟨e2 ▸ a.1, by rw [em]; split; exacts [rfl, a.2]⟩
  · have := h.signed p hp
    unfold strip; split <;> exact this

/-- Each part that came has its digest among n. -/
def Fitted (H : Calls) (st : setup.Setup) (me : ℕ) (x : F → Option Log.Message) : Prop :=
  Session.Proof.Fits H.S me x ∧ ∀ j, ∀ y ∈ x j, y.part.isSome → y.parts.length = st.n.val
/-- At a step that reads parts, each part that came has its digest, or two heads clash. -/
def Fit (H : Calls) (st : setup.Setup) (me : ℕ) (k : Ctx (types st)) (b : List ℕ) (x : F → Option Log.Message) : Prop :=
  Fitted H st me x ∨ ∃ j, ∃ y ∈ x j, y.part.isSome ∧ Log.Clash H.S.toCalls (contextOf st k) j.val b y.id

variable [varve_keys.Ext]

theorem read_spec (hH : Session.CallsAre H.S) (hs : SetupOk st) (r : varve_keys.batch.Member) (h1 : r.me.val = π.me)
    (h2 : 1 ≤ π.me ∧ π.me ≤ st.n.val) (h3 : words r.active = numbers (activeOf st m)) (h4 : r.carry.keys = c.keys)
    (h5 : Log.KeysOk c.keys) (ctx : Std.Array U8 48#usize) {k : Ctx (types st)} (h6 : dig ctx = contextOf st k)
    (s : varve_keys.batch.Step) (b : Slice U8) :
    varve_keys.batch.Member.read r st ctx s b ⦃ o => if Log.entriesFrom (nats b.val) 0 = none then o = .Err .Malformed else
      ∃ ps, o = .Ok ps ∧ Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) k (toStep s)) ∧
        Fit H st π.me k (nats b.val) (postOf H st π m c (nats b.val) k (toStep s)) ⦄ := by
  have hn := hs.2.1
  unfold varve_keys.batch.Member.read session.Carry.impl.keys
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind ((log_claim.2.1.2.2.2.1 H.S.toCalls st.n r.carry.keys ctx _ r.me b (CallsAre.log_is hH) (h4 ▸ h5)).2 (by omega)) ?_; rintro o ⟨a1, a2⟩
  rw [if_pos (h1 ▸ h2), bstep8, h6, h4, h1] at a1
  cases e : Log.posts H.S.toCalls st.n.val c.keys (contextOf st k) (number (toStep s)) π.me (nats b.val) with
  | none =>
    rw [e] at a1
    have : Log.entriesFrom (nats b.val) 0 = none := by simpa [Log.posts] using e
    cases o <;> cases a1
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret (by rw [if_pos this])
  | some ps =>
    rw [e] at a1
    have : Log.entriesFrom (nats b.val) 0 ≠ none := fun a => by simp [Log.posts, a] at e
    cases o <;> cases a1
    rename_i v
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (of_parties_spec _ s _) ?_; rintro w hw
    obtain ⟨b1, b2⟩ := reads_of e hn (a2 v rfl)
    have := sees_strip b1 hn (activeOf st m) (number (toStep s))
    have ex : postOf H st π m c (nats b.val) k (toStep s) = fun j => if j ∈ activeOf st m then
        (Log.inbox (nats b.val) (v.val.map Log.posted) j).map fun y =>
          if number (toStep s) ∉ [18, 20, 25] ∧ y.parts ≠ [] then { y with body := [] } else y else none :=
      funext fun j => by unfold postOf; rw [e]; rfl
    refine ret ?_
    rw [if_neg ‹_›, ex]
    refine ⟨w, rfl, by rw [hw, slice_val, slice_val, show nats r.active.val = _ from h3]; exact this, ?_⟩
    by_contra g
    rw [Fit, not_or] at g
    have key : ∀ j y, Log.inbox (nats b.val) (v.val.map Log.posted) j = some y → j ∈ activeOf st m →
        ∀ z ∈ y.part, y.parts[π.me - 1]? = some (H.S.part z) ∧ y.parts.length = st.n.val := fun j y hy a z hz => by
      obtain ⟨-, -, c1, -, c2, -⟩ := (log_claim.2.2.2.1 H.S.toCalls _ c.keys _ _ π.me _ (nats_lt b.val) _ e).2.2 j y hy
      have no : ¬ Log.Clash H.S.toCalls (contextOf st k) j.val (nats b.val) y.id := fun d => by
        refine g.2 ⟨j, _, by rw [Option.mem_def, if_pos a, hy]; rfl, ?_, ?_⟩
        all_goals dsimp only
        · split <;> simp [Option.mem_def.1 hz]
        · split <;> exact d
      have f := (c2 z hz).resolve_right no
      refine ⟨f, ?_⟩
      rcases c1 with c1 | c1
      · exact c1.2.resolve_left fun l => by simp [List.length_eq_zero_iff.1 l] at f
      · rw [c1.2.2.1.resolve_right no] at hz; cases hz
    refine g.1 ⟨fun j y hy z hz => ?_, fun j y hy hz => ?_⟩
    all_goals
      simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at hy
      obtain ⟨a, u, hu, rfl⟩ := hy
      revert hz
    · split <;> exact fun hz => (key j u hu a z hz).1
    · split <;> exact fun hz => (Option.isSome_iff_exists.1 hz).elim fun z hz => (key j u hu a z hz).2

/-- A post: the member notes the step and the context, and seals the body and the parts. -/
theorem bpost_spec (hH : Session.CallsAre H.S) (hL : Session.Laws H.S) (big : 2 ^ 63 ≤ Usize.max)
    (r : varve_keys.batch.Member) (id : setup.Identity) (step : varve_keys.batch.Step) (ctx : Std.Array U8 48#usize)
    (body : Slice U8) (parts : Slice (alloc.vec.Vec U8)) (signer : ext.SigningKey) (ho : r.hedge.owner.val < 256)
    (hs : step ≠ .Show → r.signer = some signer) (h1 : Log.SigningOk signer) (h2 : step = .Show → Log.SigningOk id.signing) (hb : body.val.length ≤ 2 ^ 50)
    (hp : parts.val.length ≤ 128) (hq : ∀ p ∈ parts.val, p.val.length ≤ 2 ^ 50) :
    varve_keys.batch.Member.post r id step ctx body parts ⦃ o => o.2 = { r with last := some step, context := ctx } ∧
      let n := number (toStep step)
      Log.outcome octets o.1 = (Log.written H.S.toCalls (if n = 27 then id.signing else signer) r.me.val (dig ctx) n
        (nats body.val) (parts.val.map octets)
        (H.S.drawKey (sourceOf r.hedge).1 (sourceOf r.hedge).2.1 (sourceOf r.hedge).2.2 9 n)).elim (.inr .Signing) .inl ⦄ := by
  have sl : ∀ k (s : U8) rnd, Log.SigningOk k → log.seal k r.me ctx s body parts rnd ⦃ o => Log.outcome octets o =
      (Log.written H.S.toCalls k r.me.val (dig ctx) s.val (nats body.val) (parts.val.map octets) (key rnd)).elim
        (.inr .Signing) .inl ⦄ := fun k s rnd ok => by
    refine ((log_claim.2.1.2.1 H.S.toCalls (CallsAre.log_is hH)).2 ctx r.me s body parts (by
      simp only [Slice.length]; omega)).2 k rnd ok fun x hx => ?_
    obtain ⟨sig, h1, rfl⟩ := Option.map_eq_some_iff.1 hx
    have := hL.2.2.2.1 _ _ _ _ _ h1
    have := frames_length (Log.strings parts) (2 ^ 50) fun p hp => by
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp; simpa using hq q hq'
    have l : (Log.strings parts).length = parts.val.length := List.length_map _
    have : ((Log.strings parts).flatMap fun p => Log.bytesOf (H.S.part p)).length = parts.val.length * 48 := by
      rw [List.length_flatMap]; simp [bytesOf_length, l]
    simp only [Log.replyOf, Log.headOf, Log.frame, List.length_append, List.length_cons, List.length_nil, Rust.nats_length] at *
    nlinarith
  unfold varve_keys.batch.Member.post
  simp only [bstep_eq]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (source_key_spec H.S hH r.hedge 9#u8 _ ho) ?_; rintro rnd hr
  rw [bstep16] at hr
  split
  · rename_i c
    simp only [setup.Identity.signing_key, bind_tc_ok]
    (try dsimp only); refine spec_bind (sl _ _ _ (h2 (of_decide_eq_true c))) ?_; rintro o h
    exact ret ⟨rfl, by rw [h, hr, bstep8, of_decide_eq_true c]; rfl⟩
  rename_i d
  have := hs (by simpa using d)
  split
  · simp_all
  · rename_i k e
    obtain rfl : k = signer := Option.some.inj (e.symm.trans this)
    (try dsimp only); refine spec_bind (sl _ _ _ h1) ?_; rintro o h
    exact ret ⟨rfl, by rw [h, hr, bstep8, if_neg (by cases step <;> simp_all [number, toStep])]; rfl⟩

end Refine.Seed.Batch.Proof
