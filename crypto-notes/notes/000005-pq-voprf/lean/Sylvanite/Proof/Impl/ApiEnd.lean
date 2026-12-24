import Sylvanite.Proof.Impl.ApiClient
/-! Correctness and absence of panics, on API calls alone. -/
open Aeneas Aeneas.Std sylvanite_core Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Api

/-- The parts of the verdict for the suite of `E`. -/
structure Parts (E : Env) (n : Sizes) : Prop where
  ready : Ready E.cx
  refines : E.Refines
  correct : Correct E.cx
  lengths : Lengths E.cx n
  shape : Shape E.cx n
  client : Client E.cx n
  server : Server E.cx
  evaluator : Evaluator E.cx

theorem good_inj {α} {a b : α} (h : good a = good b) : a = b := by
  cases Result.ok_injective h; rfl

theorem bad_ne {α} {e} {a : α} : bad e ≠ good a := fun h => by cases Result.ok_injective h

theorem via_good {α β} {x : Core α} {f : α → Out β} {b} (r : Returns x) (h : via x f = good b) :
    ∃ a, x = .ok (.Ok a) ∧ f a = good b := by
  obtain ⟨a | e, rfl⟩ := r
  · exact ⟨a, rfl, by simpa using h⟩
  · exact (bad_ne (by simpa using h)).elim

theorem via_returns {α β} {x : Core α} {f : α → Out β} (r : Returns x)
    (h : ∀ a, x = .ok (.Ok a) → Returns (f a)) : Returns (via x f) := by
  obtain ⟨a | e, rfl⟩ := r
  · simpa using h a rfl
  · exact ⟨_, via_err ..⟩

theorem named_good {cx r key k} (h : named cx r key = good k) : k = ⟨cx, key⟩ := by
  unfold named at h; split at h
  · exact (good_inj h).symm
  · exact (bad_ne h).elim

theorem named_returns (cx r key) : Returns (named cx r key) := by
  unfold named; split <;> exact ⟨_, rfl⟩

theorem digest_of (b : DigestArr) : ∃ d, Same b d :=
  (WP.spec_imp_exists (from_bytes_spec b)).imp fun _ h => h.2

theorem slice_deref {α} (v : alloc.vec.Vec α) : (⟨v.deref⟩ : alloc.vec.Vec α) = v :=
  alloc.vec.Vec.ext _ _ (deref_val v)

namespace Parts
variable {E : Env} {n : Sizes} (p : Parts E n)
include p

theorem generate {seed srv pk} (h : api.Server.generate E.cx.s.id seed = good (srv, pk)) :
    ∃ d sk key, keygen.generate E.cx d = .ok (.Ok (pk, sk)) ∧
      server.load_sk E.cx sk.deref = .ok (.Ok key) ∧ srv = serverOf E.cx sk.deref key := by
  obtain ⟨d, hd⟩ := digest_of seed
  rw [p.server.generate seed d hd] at h
  obtain ⟨⟨a, sk⟩, e, h⟩ := via_good (p.ready.total.generate d) h
  obtain ⟨key, e', h⟩ := via_good (p.ready.total.loadSk _) h
  cases good_inj h
  exact ⟨d, sk, key, e, e', rfl⟩

theorem generate_returns (seed) : Returns (api.Server.generate E.cx.s.id seed) := by
  obtain ⟨d, hd⟩ := digest_of seed
  rw [p.server.generate seed d hd]
  exact via_returns (p.ready.total.generate d) fun _ _ =>
    via_returns (p.ready.total.loadSk _) fun _ _ => ⟨_, rfl⟩

theorem generated {srv pk} (h : Generated E.cx.s.id srv pk) :
    ∃ seed, api.Server.generate E.cx.s.id seed = good (srv, pk) := by
  obtain ⟨seed, h | h | ⟨r, h⟩⟩ := h
  · exact ⟨seed, h⟩
  · exact ⟨seed, p.server.fromSeed seed ▸ h⟩
  · rw [p.server.fromSeedExpecting] at h
    obtain ⟨k | e, e'⟩ := p.generate_returns seed <;> rw [e', Std.bind_ok] at h
    · dsimp only at h
      split at h
      · cases good_inj h; exact ⟨seed, e'⟩
      · exact (bad_ne h).elim
    · exact (bad_ne h).elim

theorem isKey {k} (h : IsKey E.cx.s.id k) : ∃ key, k = ⟨E.cx, key⟩ ∧ Loaded E.cx key := by
  rcases h with ⟨b, h⟩ | ⟨b, r, h⟩ | ⟨b, r, h⟩
  · rw [p.client.validateAny] at h
    obtain ⟨a, e, h⟩ := via_good (p.ready.total.validate b) h
    exact ⟨a, (good_inj h).symm, .inl ⟨b, e⟩⟩
  · rw [p.client.validate] at h
    obtain ⟨a, e, h⟩ := via_good (p.ready.total.validate b) h
    exact ⟨a, named_good h, .inl ⟨b, e⟩⟩
  · rw [p.client.fromShort] at h
    obtain ⟨a, e, h⟩ := via_good (p.ready.total.loadShort b) h
    exact ⟨a, named_good h, .inr ⟨b, e⟩⟩

theorem isSrv {s} (h : IsSrv E.cx.s.id s) : IsServer E.cx s := by
  obtain ⟨s₀, h, h'⟩ := h
  obtain ⟨sk, key, e, rfl⟩ : ∃ sk key, server.load_sk E.cx sk = .ok (.Ok key) ∧
      s₀ = serverOf E.cx sk key := by
    rcases h with ⟨b, h⟩ | ⟨pk, h⟩
    · rw [p.server.load] at h
      obtain ⟨a, e, h⟩ := via_good (p.ready.total.loadSk b) h
      exact ⟨b, a, e, (good_inj h).symm⟩
    · obtain ⟨_, h⟩ := p.generated h
      obtain ⟨_, _, _, -, e, h⟩ := p.generate h
      exact ⟨_, _, e, h⟩
  rcases h' with rfl | h'
  · exact ⟨sk, key, true, e, rfl⟩
  · cases Result.ok_injective ((p.server.skip _).symm.trans h'); exact ⟨sk, key, false, e, rfl⟩

theorem blind {key xs info rnd req s} (hk : Loaded E.cx key)
    (h : api.PublicKey.blind ⟨E.cx, key⟩ xs info rnd = good (req, s)) :
    ∃ d st, client.blind E.cx key info xs d = .ok (.Ok (req, st)) ∧ s = ⟨E.cx.s.id, false, st⟩ := by
  obtain ⟨d, hd⟩ := digest_of rnd
  rw [p.client.blind _ _ _ _ d hd] at h
  obtain ⟨⟨a, st⟩, e, h⟩ := via_good (p.ready.total.blind _ _ _ _ hk) h
  cases good_inj h
  exact ⟨d, st, e, rfl⟩

theorem total : Total E.cx.s.id where
  validateAny b := p.client.validateAny b ▸ via_returns (p.ready.total.validate b) fun _ _ => ⟨_, rfl⟩
  validate b r := p.client.validate b r ▸ via_returns (p.ready.total.validate b) fun _ _ => named_returns ..
  shorten b := by
    rw [p.client.shorten]; split
    · exact via_returns (p.ready.total.shorten b) fun _ _ => ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  fromShort b r :=
    p.client.fromShort b r ▸ via_returns (p.ready.total.loadShort b) fun _ _ => named_returns ..
  key k h := by
    obtain ⟨key, rfl, hk⟩ := p.isKey h
    refine ⟨returns (p.client.keyRef key), fun a b => returns (p.client.inputsOk key a b),
      fun xs info rnd => ?_, fun xs info rnd req s k' resp e h' => ?_⟩
    · obtain ⟨d, hd⟩ := digest_of rnd
      rw [p.client.blind _ _ _ _ d hd]
      exact via_returns (p.ready.total.blind _ _ _ _ hk) fun _ _ => ⟨_, rfl⟩
    · obtain ⟨key', rfl, -⟩ := p.isKey h'
      obtain ⟨d, st, eb, rfl⟩ := p.blind hk e
      obtain ⟨r, er⟩ := p.ready.total.finalize _ _ _ _ _ _ resp hk eb
      obtain ⟨r', e', -⟩ := p.client.finalize key' st resp r er
      exact ⟨⟨_, e'⟩, _, finalize_one_eq _ _ _ _ _ e'⟩
  generate seed := by
    refine ⟨p.generate_returns seed, p.server.fromSeed seed ▸ p.generate_returns seed, fun r => ?_⟩
    rw [p.server.fromSeedExpecting]
    obtain ⟨k | e, e'⟩ := p.generate_returns seed <;> rw [e', Std.bind_ok]
    · dsimp only; split <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  load b := p.server.load b ▸ via_returns (p.ready.total.loadSk b) fun _ _ => ⟨_, rfl⟩
  server s h := by
    have h := p.isSrv h
    obtain ⟨sk, key, c, e, rfl⟩ := id h
    have ek : LoadedEk E.cx key.ek := .inr ⟨sk, key, e, rfl⟩
    refine ⟨returns (p.server.keyRef _ h), returns (p.server.publicKeyValid _ h), ⟨_, p.server.toBytes _⟩,
      p.ready.total.putEk _ ek, fun b => ?_, fun a b => ⟨?_, ?_⟩⟩
    · rw [p.server.checkPublicKey _ _ h]
      exact via_returns (p.ready.total.validate b) fun _ _ => by split <;> exact ⟨_, rfl⟩
    · rw [p.server.blindEvaluate _ _ _ h]
      exact via_returns (p.ready.total.blindEvaluate _ _ _ _ e) fun _ _ => ⟨_, rfl⟩
    · obtain ⟨r, er⟩ := p.ready.total.evaluate _ b a ek
      exact returns (p.server.evaluate _ a b r rfl er)
  evaluator b := by
    rw [p.evaluator.load]
    refine ⟨via_returns (p.ready.total.loadEk b) fun _ _ => ⟨_, rfl⟩, fun ev h => ?_⟩
    obtain ⟨ek, e, h⟩ := via_good (p.ready.total.loadEk b) h
    cases good_inj h
    refine ⟨returns (p.evaluator.keyRef ek), fun x info => ?_⟩
    obtain ⟨r, er⟩ := p.ready.total.evaluate ek info x (.inl ⟨b, e⟩)
    exact ⟨returns (p.evaluator.evaluate ek x info r er),
      fun out => returns (p.evaluator.verify ek x info out r (.inl ⟨b, e⟩) er)⟩

omit p in
theorem evaluate_good {cx ek x info y} (r : Returns (server.evaluate cx ek info x))
    (h : api.evaluate cx ek x info = good y) :
    ∃ d, server.evaluate cx ek info x = .ok (.Ok d) ∧ Same y d := by
  obtain ⟨r, e⟩ := r
  have := spec_of_ok (evaluate_spec ek x info r e) h
  cases r with
  | Ok d => obtain ⟨_, c, hs⟩ := this; cases c; exact ⟨d, e, hs⟩
  | Err _ => cases this

theorem agree {key srv ek} (hk : Loaded E.cx key) (hs : IsServer E.cx srv) (he : LoadedEk E.cx ek)
    (h : Sessions E.cx key srv.key ek) : Agree ⟨E.cx, key⟩ srv (api.evaluate E.cx ek) := by
  intro xs info rnd req s e outs ho
  obtain ⟨d, st, eb, rfl⟩ := p.blind hk e
  obtain ⟨ds, h1, h2⟩ : ∃ ds, List.Forall₂ (fun (x : Buf) o =>
      server.evaluate E.cx ek info x.deref = .ok (.Ok o)) xs.val ds ∧ List.Forall₂ Same outs ds := by
    generalize xs.val = l at ho
    induction ho with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons a _ ih =>
      obtain ⟨ds, h1, h2⟩ := ih
      obtain ⟨d, a, b⟩ := evaluate_good (p.ready.total.evaluate _ _ _ he) a
      exact ⟨d :: ds, .cons a h1, .cons b h2⟩
  obtain ⟨resp, res, e1, e2, rfl⟩ := h info xs d req st eb ds h1
  obtain ⟨_, e3, bs, rfl, hb⟩ := p.client.finalize key st resp.deref _ e2
  refine ⟨resp, bs, _, by rw [p.server.blindEvaluate _ _ _ hs, e1, via_ok], e3, ?_,
    fun _ => spent _ _ _ (.inl rfl)⟩
  clear ho h1
  generalize bs.val = l, res.val = m at hb h2
  induction hb generalizing outs with
  | nil => cases h2; rfl
  | cons a _ ih => cases h2 with | cons b c => rw [a.left b, ih _ c]

theorem isCorrect : ApiCorrect E.cx.s.id := by
  intro srv pk h
  obtain ⟨seed, hg⟩ := p.generated h
  obtain ⟨d, sk, k, e, ek, rfl⟩ := p.generate hg
  obtain ⟨key, k', short, key', ekb, ek', e1, e2, e3, e4, e5, e6, hs⟩ := p.correct d pk sk e
  cases Result.ok_injective (ek.symm.trans e2)
  have srv : IsServer E.cx (serverOf E.cx sk.deref k) := ⟨_, _, true, ek, rfl⟩
  have srv' : IsServer E.cx { serverOf E.cx sk.deref k with check := false } := ⟨_, _, false, ek, rfl⟩
  have again := p.server.publicKeyAgain seed _ _ hg
  have check := spec_of_ok (p.server.publicKeyValid _ srv) again pk rfl
  have i1 : key.kid = k.key.kid := by
    rw [p.server.checkPublicKey _ _ srv, e1, via_ok] at check
    by_contra c
    exact bad_ne ((if_neg c).symm.trans check)
  have i2 : key'.kid = k.key.kid := by
    obtain ⟨o, key2, ck, a, b, c, c'⟩ := p.refines.shortAgrees _ _ e1
    cases Result.ok_injective (a.symm.trans e3)
    cases Result.ok_injective (b.symm.trans e4)
    exact (digestV_inj (c'.kid.trans c.kid.symm)).trans i1
  have i3 : ek'.kid = k.key.kid := by
    obtain ⟨z, hz, -⟩ := (spec_of_ok (p.refines.loadSk _) ek).1 k rfl
    have := spec_of_ok (p.refines.putEk _ _ _ hz.ek) e5
    obtain ⟨_, c, hr⟩ := (spec_of_ok (p.refines.loadEk _) e6).2 _ _
      ((congrArg bytesV (deref_val ekb)).trans this)
    cases c
    exact digestV_inj (hr.kid.trans hz.key.kid.symm)
  obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (make_ref_spec E.cx.s.id k.key.kid)
  have l0 : LoadedEk E.cx k.ek := .inr ⟨_, _, ek, rfl⟩
  have l1 : LoadedEk E.cx ek' := .inl ⟨_, e6⟩
  refine ⟨r, ⟨E.cx, key⟩, short, ⟨E.cx, key'⟩, sk, ekb, ⟨E.cx, ek'⟩, er, again, check,
    ?_, ?_, ?_, ?_, (congrArg (api.make_ref _) i1).trans er, (congrArg (api.make_ref _) i2).trans er, ?_, ?_, e5, ?_, 
    (congrArg (api.make_ref _) i3).trans er, fun x info out => ?_, ?_⟩
  · rw [p.client.validate, e1, via_ok, named, if_pos (i1 ▸ hr)]
  · rw [p.client.validateAny, e1, via_ok]
  · rw [p.client.shorten, if_pos (p.lengths.validate _ _ e1), e3, via_ok]
  · rw [p.client.fromShort, e4, via_ok, named, if_pos (i2 ▸ hr)]
  · rw [p.server.toBytes]; exact congrArg _ (slice_deref sk)
  · rw [p.server.load, ek, via_ok]
  · rw [p.evaluator.load, e6, via_ok]
  · obtain ⟨o, eo⟩ := p.ready.total.evaluate ek' info x l1
    refine WP.spec_mono (p.evaluator.verify ek' x info out o l1 eo) fun b hb => hb.trans ⟨?_, ?_⟩
    · rintro ⟨d, rfl, hd⟩
      obtain ⟨_, a, y, rfl, hy⟩ := WP.spec_imp_exists (p.evaluator.evaluate ek' x info _ eo)
      exact ⟨y, a, bytesV_inj (hy.trans hd.symm)⟩
    · rintro ⟨y, a, hy⟩
      obtain ⟨d, e', hd⟩ := evaluate_good ⟨_, eo⟩ a
      exact ⟨d, Result.ok_injective (eo.symm.trans e'), hy ▸ hd⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs ⊢
    have a : Loaded E.cx key := .inl ⟨_, e1⟩
    have b : Loaded E.cx key' := .inr ⟨_, e4⟩
    exact ⟨⟨⟨p.agree a srv l0 hs.1.1, p.agree a srv l1 hs.1.2⟩, p.agree a srv' l0 hs.1.1,
        p.agree a srv' l1 hs.1.2⟩,
      ⟨p.agree b srv l0 hs.2.1, p.agree b srv l1 hs.2.2⟩, p.agree b srv' l0 hs.2.1,
        p.agree b srv' l1 hs.2.2⟩

end Parts
end Sylvanite.Impl.Api
