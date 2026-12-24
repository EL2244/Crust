import Refine.OgiveGame.Proof.Lists.Step
/-! # List and help: the front on the model's answers -/
noncomputable section
namespace Refine.Ogive.Play.Lists
open Classical Finset Common
open Common.Hop (eval)
open _root_.Ogive (Ora Code Hash H Admits eval_halfOf eval_stream)
variable {f : Shape} {Y : Setup f} {Q σ : Type} {R : Q → Type}

/-- List or help. -/
def Opens (r : Request) : Prop := (∃ b did gid j S ctx msg, r = .list b did gid j S ctx msg) ∨ ∃ b, r = .help b
/-- Both requests are lists behind a test on public values. -/
theorem both [Shake] (w : Wire Y R) (k after) (φ : ℕ → Fns) {K : Keeper} {i : Y.Party} {r : Request} (hr : Opens r) (hg : K.s.g.gid = Y.gid)
    (hi : K.s.i = i + 1) : (shared w k (bare K) after r = pure (none, bare K) ∧ r.run φ K = (none, K)) ∨ ∃ x : Asked, x.Fits ∧
      (∃ own b, readList b = .ok x ∧ (has x.approvers (i + 1) → own = true) ∧ ∀ y, r.answered y = logged own b y) ∧ shared w k (bare K) after r = lists w k (bare K) x ∧
      r.run φ K = said (K.unlessRefused (K.listed (φ 0) x)) := by
  rcases hr with ⟨b, did, gid, j, S, ctx, msg, rfl⟩ | ⟨b, rfl⟩ <;> rcases e : readList b with _ | x
  · exact .inl ⟨by simp only [shared, e]; rfl, by simp only [Request.run, Keeper.list, e]; rfl⟩
  · have d : (bare K).s.g = K.s.g ∧ (bare K).s.i = K.s.i := ⟨rfl, rfl⟩
    by_cases c : did = K.s.g.did ∧ gid = Y.gid ∧ j = K.s.i ∧ x.set = S ∧ x.ctx = ctx ∧ x.msg = msg
    · refine .inr ⟨x, (readList_fits e).1, ⟨true, b, e, fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
      · simp only [shared, e, need, bind, Except.bind, d, if_pos c]; rfl
      · simp only [Request.run, Keeper.list, e, need, bind, Except.bind, hg, if_pos c]
    · exact .inl ⟨by simp only [shared, e, need, bind, Except.bind, d, if_neg c]; rfl,
        by simp only [Request.run, Keeper.list, e, need, bind, Except.bind, hg, if_neg c]; rfl⟩
  · exact .inl ⟨by simp only [shared, e]; rfl, by simp only [Request.run, Keeper.help, e]; rfl⟩
  · by_cases c : ¬ has x.approvers K.s.i
    · refine .inr ⟨x, (readList_fits e).1, ⟨false, b, e, fun a => absurd (hi ▸ a) c, fun _ => rfl⟩, ?_, ?_⟩
      · simp only [shared, e, need, bind, Except.bind]
        rw [if_pos (show ¬ has x.approvers (bare K).s.i from c)]; rfl
      · simp only [Request.run, Keeper.help, e, need, bind, Except.bind, if_pos c]
    · exact .inl ⟨by simp only [shared, e, need, bind, Except.bind]; rw [if_neg (show ¬ ¬ has x.approvers (bare K).s.i from c)]; rfl,
        by simp only [Request.run, Keeper.help, e, need, bind, Except.bind, if_neg c]; rfl⟩
variable {h : (x : Ora f Y.Γ ⊕ Q) → σ → Code f Y.Γ (Two Ora.Reply R x × σ)} (ora : Answers h)
include ora
set_option maxRecDepth 4000 in
theorem ev_lists (g : Y.Tables) (w : Wire Y R) (k : PK) (K : Keeper) (x : Asked) (s) {pool got S} (e : tests Y K x = .ok (pool, got, S)) :
    let r := ask K x (hashOf pool.pid) S; let mu := eval g (digest _root_.Ogive.fips k r.msg)
    let d : Hash := g (.inr (.inl (.list r.pid S r.approvers r.w mu (got.map fun a => (a.j, hashOf a.ct)))))
    eval g ((lists w k K x).serve h s) = eval g ((if K.lists.length < 16 ∧ ∀ l ∈ K.lists, l.id ≠ nameOf (bits d) then
      onReply K (w.list d r pool.p) fun y => pure (y, opened K x (bits d) mu got [] (noted [] 0)) else pure (none, K)).serve h s) := by
  show eval g ((onPass (K, tests Y K x) _).serve h s) = _
  rw [e, onPass_ok, ev_bind, ev_openly g ora (.digest ..), ev_bind, ev_openly g ora (.H _)]
  rfl
set_option maxRecDepth 4000 in
/-- The front refuses as the text does, or both pass, and the model admits the list. -/
theorem outcome {W : World Y} {i K k} (H : Holds W i K k) (T : Tidy K) (w : Wire Y R) (after) {r : Request} (hr : Opens r) (s : σ) :
    let z := eval W.g ((shared w (.of W.a W.t) (bare K) after r).serve h s); let y := @Request.run (shake W.g) (W.K.φ W.g) K r
    (z = ((none, bare K), s) ∧ y = (none, K)) ∨ ∃ pool rq l P d K', (∃ id q, K.pool id = .ok q) ∧ PoolIs W i pool rq.pid P ∧
      (f = .three ∨ pool.link.isSome) ∧ Admits (k.setList d none) rq (ready f) P l ∧ d = _root_.Ogive.nameOf W.g (.of W.a W.t) rq l ∧
      (∃ own, (i ∈ rq.approvers → own = true) ∧ ∀ v, r.answered (some v, K') = [⟨own, bits d, seats rq.S, rq.msg⟩]) ∧
      Holds W i K' ((k.setList d none).listed rq d (eval W.g (digest _root_.Ogive.fips (.of W.a W.t) rq.msg)) l (started f rq.w d)) ∧
      y = (some (((own f P.p).flatMap fun e => bits (eval W.g (_root_.Ogive.halfOf rq.pid P.S d e P.p))) ++
        pool.link.elim [] (across (W.K.φ W.g 0) (formOf f) · (bits d))), K') ∧
      z = eval W.g ((onReply (bare K) (w.list d rq P.p) fun y => pure (y, bare K')).serve h s) := by
  intro z y
  rcases @both _ _ _ _ (shake W.g) w (.of W.a W.t) after (W.K.φ W.g) K i r hr (by rw [H.signer.1]; rfl) H.signer.2.1 with
    ⟨e, e'⟩ | ⟨x, fits, ap, e, e'⟩
  · exact .inl ⟨by simp only [z, e]; rfl, e'⟩
  have no {u} (q : @Keeper.listed (W.K.φ W.g 0) K (shake W.g) x = .error u) : y = (none, K) := by simp only [y, e', q]; rfl
  rcases c : tests Y (bare K) x with u | ⟨pool', got', S⟩
  · rcases q : @Keeper.listed (W.K.φ W.g 0) K (shake W.g) x with _ | u
    · refine .inl ⟨?_, no q⟩
      simp only [z, e]
      show eval W.g ((onPass (bare K, tests Y (bare K) x) _).serve h s) = _
      rw [c]; rfl
    · obtain ⟨_, b⟩ := @tests_of _ _ _ _ _ _ H _ (shake W.g) _ _ q
      cases c.symm.trans b
  have ez := ev_lists ora W.g w (.of W.a W.t) (bare K) x s c
  obtain ⟨fails, ok⟩ := passes H T fits c
  simp only [bare_lists, List.length_map, List.forall_mem_map, show ∀ l, (bareL l).id = l.id from fun _ => rfl, ← e] at ez
  split at ez
  swap
  · obtain ⟨_, q⟩ := fails ‹_›
    exact .inl ⟨ez, no q⟩
  obtain ⟨pool, got, l, P, rfl, rfl, p, rfl, lk, adm, ed, q, H'⟩ := ok ‹_›
  obtain ⟨own, b, rd, ap, en⟩ := ap
  have set : seats P.S = x.set := by
    simp only [tests, Single.bind_ok, Single.pure_ok, Prod.mk.injEq, seatsOf, Single.must_ok] at c
    obtain ⟨_, -, _, -, _, -, S, e, -, -, rfl⟩ := c
    exact (anyOf_spec e).2
  refine .inr ⟨pool, _, l, P, _, _, ?_, p, lk, adm, ed, ⟨own, fun hm => ap (mem_filter.1 hm).2, fun v => ?_⟩, H', ?_, ?_⟩
  · simp only [Keeper.listed, Single.bind_ok] at q
    exact ⟨_, _, q.choose_spec.1⟩
  · simp only [en, logged, rd, opened, List.getLast?_concat, ← set]; rfl
  · simp only [y, e', q, Keeper.unlessRefused, said, Except.toOption]
    rw [p.links, List.flatMap_map]
    congr 4; funext e
    rw [eval_halfOf, eval_stream, p.set.2.2.2.2]
    exact (W.K.reads W.g 0 W.drawn).1 (.stream _ _ _ (.half _ i))
  · rw [bare_opened, ← show (bareP pool).p = P.p from p.set.2.2.2.1]; exact ez
end Refine.Ogive.Play.Lists
