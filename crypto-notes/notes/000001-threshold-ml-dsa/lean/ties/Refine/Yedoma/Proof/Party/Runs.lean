import Refine.Yedoma.Proof.Party.Batches
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]
open Sign (Script)

omit X in
theorem answers_some {σ α β : Type} {f : σ → Result (Outcome α × σ)} {g : α → β} {s o t}
    (h : (outcome g <$> answers True f : Does σ _) s = some (o, t)) : ∃ r, f s = ok (r, t) ∧ Matches (g · = ·) r o := by
  obtain ⟨r, t', e, e'⟩ := run_map.1 h
  cases e'
  refine ⟨r, returns_eq_some.1 (by simpa [answers] using e), ?_⟩
  cases r <;> simp [outcome, Matches]

theorem present_tells (B : Further) {c h} (H : IsHolder c h) (f : party.Flight) :
    Tells (party.Party.present c f) (h.present (.of f)) fun o g => o.map (·.val) = g ∧ ∀ k ∈ o, k.val < c.pool.gates.val.length := by
  intro g run
  unfold party.Party.present
  unfold Holder.present at run
  have eb : (Flight.of f).script.begun = f.script.begun.val := rfl
  rw [eb] at run
  split
  · next pos =>
    have pos : 0 < f.script.begun.val := by scalar_tac
    rw [if_pos pos] at run
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 run
    step with ((B.script B.words).2.2 f.script).1 pos as ⟨i, hi⟩
    simp only [Flight.of, Request.of, List.getElem?_map, Option.map_eq_some_iff] at hy
    obtain ⟨n, hn, rfl⟩ := hy
    obtain ⟨lt, hn⟩ := List.getElem?_eq_some_iff.1 hn
    step as ⟨n', hn'⟩
    have : n' = n := by simp [hn', ← hn, hi]
    subst this
    refine spec_mono ((B.reads B.words).2.1 _ _ Gate.of (alloc.vec.Vec.deref c.pool.gates) n') fun o ho => ⟨?_, ?_⟩
    · rw [← H.run.1]; simpa [Pool.of] using ho
    · rintro k rfl
      obtain ⟨z, hz, -⟩ := lastWith_mem ho.symm
      simpa using (List.getElem?_eq_some_iff.1 hz).1
  · next pos =>
    rw [if_neg (by scalar_tac)] at run
    cases run
    simp

omit X in
theorem held_eq (x : pool.Pool) (places : List (Usize × Usize)) :
    places.mapM (Sign.Held.at x) = (pairs places).mapM (Pool.of x).held := by
  have one (z : Usize × Usize) : Sign.Held.at x z = (Pool.of x).held (z.1.val, z.2.val) := by
    simp only [Sign.Held.at, Pool.held, Pool.of, List.getElem?_map]
    cases x.attempts.val[z.1.val]? <;> cases x.parts.val[z.2.val]? <;> rfl
  induction places with
  | nil => rfl
  | cons z l ih => simp only [pairs, List.map_cons, List.mapM_cons, one] at ih ⊢; rw [ih]

theorem give_tells (B : Further) {c h} (H : IsHolder c h) (F : h.Fixed) (f : party.Flight) (places : Slice (Usize × Usize)) :
    Tells (party.Party.give c f places) (h.give (.of f) (pairs places.val)) fun a y =>
      IsHolder a.1 { h with pool := y.1 } ∧ a.2 = { f with run := y.2 } := by
  rintro ⟨P, r⟩ run
  unfold Holder.give at run
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, given_some] at run
  obtain ⟨g, pres, held, hh, _, ⟨sup, -⟩, ⟨_, r'⟩, gave, rfl, rfl⟩ := run
  unfold party.Party.give
  have valid : SeedEngine.Valid c.keys.terms := by rw [H.fixed.2.2.1]; exact F.2.1.fit.valid
  step with SeedEngine.Proof.small_spec c.keys.terms valid as ⟨s, hs⟩
  have hm : s.m.val = SeedEngine.degreeOf h.keys.terms := by rw [← H.fixed.2.2.1]; exact hs.2.1
  step with present_tells B H f g pres as ⟨o, ho, lt⟩
  have G := B.give B.words c.share s.m f.script
  rw [H.fixed.2.1, hm] at G
  subst ho
  cases o with
  | none =>
    simp only [Option.map_none, Option.elim_none, ite_self, Option.bind_none] at hh sup gave ⊢
    step as ⟨e, he⟩
    have he : nats e.val = [] := by simp [he, nats, Std.Array.empty]
    step with G c.pool places e f.run held H.fixed.1 (by rw [held_eq, H.run.1]; exact hh) (by rw [he]; exact sup) r'
      (by rw [he]; exact gave) as ⟨u, hu⟩
    exact ⟨H, by rw [hu]⟩
  | some k =>
    have lt := lt k rfl
    dsimp only
    refine spec_bind (Pₘ := fun x => Pool.of x.1 = (if f.script.spend_gate then h.pool.spendGate k.val else h.pool) ∧
      x.2 = f.script.spend_gate ∧ k.val < x.1.gates.val.length) ?_ ?_
    · by_cases sg : f.script.spend_gate
      · simp only [sg, if_true]
        have : rule.SPEND_GATE ⦃ _ => True ⦄ := by unfold rule.SPEND_GATE; step
        step with this as ⟨i⟩
        step with (B.sets B.words).1 as ⟨b, hb⟩
        simp only [hb, if_true]
        step as ⟨zb, hz, hback⟩
        obtain ⟨z, back⟩ := zb
        dsimp only at hz hback
        change (do let p1 ← ok ({ c.pool with gates := back { z with state := .Spent } } : pool.Pool); ok (p1, true)) ⦃ _ ⦄
        simp only [bind_tc_ok, spec_ok, true_and]
        refine ⟨?_, by simp [hback, lt]⟩
        rw [← H.run.1]
        simp only [Pool.of, Pool.spendGate, Pool.mark, hback, hz, alloc.vec.Vec.set_val_eq, List.map_set]
        congr 1
        apply List.ext_getElem?
        intro j
        by_cases e : k.val = j
        · subst e; simp [lt, Pool.Held.of, Pool.State.of]
        · simp [List.getElem?_modify, List.getElem?_set, e]
      · simp [sg, H.run.1, lt]
    rintro ⟨y, b⟩ ⟨hy, rfl, len⟩
    dsimp only at hy len ⊢
    step as ⟨z, hz⟩
    have e : (Pool.of y).gates[k.val]? = some (.of .of z) := by simp [Pool.of, hz, len]
    simp only [Option.map_some, Option.elim_some, Option.bind_some] at hh sup gave ⊢
    have sg : (Flight.of f).script.spendGate = f.script.spend_gate := rfl
    rw [sg, ← hy] at hh sup gave ⊢
    rw [e] at sup gave
    step with G y places (alloc.vec.Vec.deref z.item.m) f.run held H.fixed.1 (by rw [held_eq]; exact hh)
      (by rw [deref_val]; exact sup) r' (by rw [deref_val]; exact gave) as ⟨u, hu⟩
    exact ⟨H.pool rfl, by rw [hu]⟩

theorem send_follows (B : Further) {c h} (H : IsHolder c h) (F : h.Fixed) (f : party.Flight) :
    Follows (party.Party.send c f) (h.send (.of f)) (Matches (bytes ·.val = ·)) IsHolder := by
  intro o h' run
  unfold party.Party.send
  unfold Holder.send at run
  step with places_spec B.toBelow c (alloc.vec.Vec.deref f.request.attempts) as ⟨places, hp⟩
  rw [deref_val, H.run.1] at hp
  have lt : ∀ z ∈ (alloc.vec.Vec.deref places).val, z.2.val < c.pool.parts.val.length := by
    intro z hz
    rw [deref_val] at hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have : (h.pool.places (f.request.attempts.val.map .of))[j]? = some ((places.val[j]).1.val, (places.val[j]).2.val) := by
      rw [← hp]; simp [pairs, hj]
    obtain ⟨y, -, e⟩ := places_get this
    obtain ⟨a, -, -, -, z, hz, -⟩ := place_lt e
    rw [← H.run.1] at hz
    simpa [Pool.of] using (List.getElem?_eq_some_iff.1 hz).1
  step with spend_spec B.toBelow c _ (alloc.vec.Vec.deref f.script.spend) lt as ⟨c1, e1, hp1⟩
  rw [deref_val, deref_val, H.run.1, hp] at hp1
  have H1 : IsHolder c1 { h with pool := h.pool.spend (h.pool.places (Flight.of f).request.attempts) (Flight.of f).script.spend } := by
    rw [e1]; exact H.pool hp1
  have len : (h.pool.places (Flight.of f).request.attempts).length = places.val.length := by
    change (h.pool.places (f.request.attempts.val.map .of)).length = _
    rw [← hp]; simp [pairs]
  have len' : (Flight.of f).request.attempts.length = f.request.attempts.val.length := by simp [Flight.of, Request.of]
  dsimp only at run
  rw [len, len'] at run
  split
  · next short =>
    have short : places.val.length < f.request.attempts.val.length := short
    rw [if_pos short] at run
    cases run
    simpa [Matches] using H1
  · next full =>
    have full : ¬ places.val.length < f.request.attempts.val.length := full
    rw [if_neg full] at run
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨⟨P, r⟩, gave, ⟨out, r'⟩, sent, run⟩ := run
    step with give_tells B H1 F f (alloc.vec.Vec.deref places) (P, r) (by rw [deref_val, hp]; exact gave) as ⟨c2, f2, H2, e2⟩
    obtain ⟨x, hx, mx⟩ := answers_some sent
    subst e2
    have : yedoma.seed_engine.run.Run.send r c2.keys = ok (x, r') := by rw [H2.fixed.2.2.1]; exact hx
    simp only [this, bind_tc_ok]
    cases out with
    | error w =>
      obtain rfl := matches_err mx
      cases run
      simpa [Matches, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using H2
    | ok m =>
      obtain ⟨a, rfl, ha⟩ := matches_ok mx
      cases run
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      have st : sign.Stage.Insts.CoreCmpPartialEqStage.eq f.script.stage .Release ⦃ b =>
          (b = true ↔ (Flight.of f).script.stage = .release) ⦄ := by
        change _ ⦃ b => (b = true ↔ Sign.Stage.of f.script.stage = .release) ⦄
        unfold sign.Stage.Insts.CoreCmpPartialEqStage.eq
        cases f.script.stage <;> simp [Sign.Stage.of, read_discriminant, sign.Stage.read_discriminant]
      step with st as ⟨b, hb⟩
      by_cases rel : (Flight.of f).script.stage = .release
      · rw [if_pos (hb.2 rel), if_pos rel]
        have := withdraw_spec B.toBelow H2
        unfold party.Party.withdraw at this
        step with this as ⟨z, Hz⟩
        exact ⟨ha, Hz⟩
      · rw [if_neg (fun e => rel (hb.1 e)), if_neg rel]
        simp only [spec_ok]
        exact ⟨ha, H2.fixed, H2.batch, H2.run.1, rfl, H2.run.2.2⟩

omit X in
theorem mapM_len {α β : Type} {f : α → Option β} {l m} (h : List.mapM f l = some m) : m.length = l.length := by
  induction l generalizing m with
  | nil => cases h; rfl
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, m', e, rfl⟩ := h
    simp [ih e]

theorem fixed_facts {h : Holder} (F : h.Fixed) : h.p.Valid ∧ h.me < 32 ∧ h.keys.me.val = h.me ∧ h.keys.terms.n.val = h.p.n ∧
    SeedEngine.degreeOf h.keys.terms = h.p.degree := by
  obtain ⟨⟨⟨v, -⟩, me, -⟩, -, ⟨fit, -, e, -⟩, -⟩ := F
  have := v.sizes
  exact ⟨v, by unfold Holder.me; omega, e, fit.2.1, by unfold SeedEngine.degreeOf Profile.degree; rw [fit.2.1, fit.2.2.2]⟩

theorem open_tells (B : Further) {c h} (H : IsHolder c h) (F : h.Fixed) (r : sign.Request) (places : Slice Usize)
    (lt : ∀ i ∈ places.val, i.val < c.pool.attempts.val.length) (few : places.val.length ≤ 16) (some : 0 < card r.online)
    (l1 : r.attempts.val.length < lanes) (l2 : r.gates.val.length < lanes) :
    Tells (party.Party.open c r places) (h.open (.of r) (nats places.val)) (Matches (Flight.of · = ·)) := by
  intro o run
  unfold party.Party.open
  unfold Holder.open at run
  step with all_facts_spec B.toBelow c places lt as ⟨x, hx⟩
  rw [H.run.1] at hx
  split at run
  · next e =>
    rw [e] at hx
    obtain rfl := matches_err hx
    cases run
    simp [Matches, core.result.Result.Insts.CoreOpsTry.branch, passed_on]
  · next facts e =>
    rw [e] at hx
    obtain ⟨v, rfl, rfl⟩ := matches_ok hx
    have len : v.val.length = places.val.length := by simpa [nats] using mapM_len e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with streams_spec B.toBelow c (alloc.vec.Vec.deref v) as ⟨names, hn⟩
    step with (((B.requests B.words).2.1 r l1 l2).2 c.share.group.kid c.keys.name) as ⟨g, hg⟩
    have hg := tag_eq hg
    rw [H.kid, H.fixed.2.2.1] at hg
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨y, made, run⟩ := run
    have := (B.script B.words).1 c.share.group c.keys.terms r (alloc.vec.Vec.deref v) c.limits (by rw [H.profile]; exact F.1.1.1) some
      (by rw [deref_val]; omega) y (by
        rw [deref_val, H.profile, H.fixed.2.2.1, H.fixed.2.2.2.1]; simpa [Request.of] using made)
    step with this as ⟨z, hz⟩
    cases y with
    | error w =>
      obtain rfl := matches_err hz
      cases run
      simp [Matches, passed_on]
    | ok sp =>
      obtain ⟨⟨cs, P⟩, rfl, hs, rfl⟩ := matches_ok hz
      obtain ⟨u, opened, rfl⟩ := Option.map_eq_some_iff.1 run
      unfold Play.open at opened
      split at opened
      swap
      · cases opened
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 opened
      have : yedoma.seed_engine.run.after.Run.open c.keys g (alloc.vec.Vec.deref names) sp.2 = ok w := by
        have e : alloc.vec.Vec.deref names = slice ((v.val.map Facts.of).map (·.streams)) := by
          rw [← slice_of_val (alloc.vec.Vec.deref names), deref_val, hn, deref_val, List.map_map]; rfl
        rw [e, hg, H.fixed.2.2.1]
        exact returns_eq_some.1 hw
      step with spec_of_eq this (p := (· = w)) rfl as ⟨w', hw'⟩
      subst hw'
      cases w' with
      | Err w => simp [Matches, outcome, Except.map, passed_on]
      | Ok w =>
        have ap : c.share.group.profile.approval = h.p.approval := by rw [← H.profile]; rfl
        have hs : Script.of cs = sp.1 := hs
        simp [Matches, outcome, Except.map, Flight.of, hs, hg, ap, Request.of]

theorem advance_tells (B : Further) {c h} (H : IsHolder c h) (F : h.Fixed) (f : party.Flight) (reply : Slice U8) :
    Tells (party.Party.advance c f reply) (h.advance (.of f) reply) fun a y => Matches (fun _ g => Flight.of a.2 = g) a.1 y := by
  intro o run
  unfold party.Party.advance
  unfold Holder.advance at run
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨⟨x, r⟩, took, run⟩ := run
  obtain ⟨y, hy, my⟩ := answers_some took
  have : yedoma.seed_engine.run.Run.take f.run c.keys reply = ok (y, r) := by rw [H.fixed.2.2.1]; exact hy
  simp only [this, bind_tc_ok]
  cases x with
  | error w =>
    obtain rfl := matches_err my
    cases run
    simp [Matches, core.result.Result.Insts.CoreOpsTry.branch, passed_on]
  | ok u =>
    obtain ⟨u', rfl, -⟩ := matches_ok my
    simp only [Option.bind_eq_some_iff, given_some] at run
    obtain ⟨_, ⟨plain, -⟩, ⟨z, s⟩, next, run⟩ := run
    have t : flat c.share.group.t.val = h.G.t := by rw [← H.group.2]; rfl
    have := (((B.script B.words).2.2 f.script).2 _ seed_engine.run.Run.Insts.YedomaSignShown r).2 c.share.group plain
      (by rw [t]; exact F.1.1.2.2.1) z s (by rw [t]; exact next)
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    step with this as ⟨a, cs, ha, hs⟩
    have hs : Script.of cs = s := hs
    cases z with
    | error w =>
      obtain rfl := matches_err ha
      cases run
      simp [Matches, passed_on]
    | ok flow =>
      obtain ⟨fl, rfl, rfl⟩ := matches_ok ha
      rcases fl with (_ | P) | _ | _
      · cases run; simp [Matches, Flight.of, hs]
      · obtain ⟨⟨g, r'⟩, grew, rfl⟩ := Option.map_eq_some_iff.1 run
        obtain ⟨y, hy, my⟩ := answers_some grew
        have : yedoma.seed_engine.run.after.Run.grow r c.keys P = ok (y, r') := by rw [H.fixed.2.2.1]; exact hy
        simp only [this, bind_tc_ok]
        cases y <;> cases g <;> simp_all [Matches, Except.map, Flight.of]
      · cases run; simp [Matches]
      · cases run; simp [Matches]

end Refine.Yedoma.PartyProof
