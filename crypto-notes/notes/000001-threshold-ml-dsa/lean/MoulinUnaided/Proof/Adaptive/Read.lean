import MoulinUnaided.Proof.Adaptive.Rounds
/-! # The core's message at a closed place -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open _root_.Adaptive.Lead (Match left)
variable {Q : Caps} {g : Table} {l rem : List ℕ} {plan : Plans} {bad : ℕ → Prop} {b b' : Board} {s : Pair} {n : Memo}
  {p' : Core.Public} {u' : Core.Secrets}

theorem Twin.tally (W : Twin g l rem plan bad b s b' n (p', u')) (T : Tidy Q g bad b) {p : Place} (hp : p.isCheck)
    {i : ℕ} (c : (b.counted i p.ctx).isSome) : b.tally i p = b'.tally i p + value b bad rem u' p .masked := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 c
  obtain ⟨e, -⟩ := T.counted i _ c hc
  simp only [Board.tally, W.counted, hc, Option.elim]
  rw [add_assoc c.1]
  congr 1
  have key {t : ℕ} (en : p.name = (true, t)) : ∑ j ∈ c.2, b.message j p .masked + b.virtual p .masked =
      ∑ j ∈ c.2, b'.message j p .masked + b'.virtual p .masked + value b bad rem u' p .masked := by
    rw [show p.ctx.1 = _ from en] at e
    obtain ⟨x, ex⟩ := keyed_of e
    obtain ⟨x', st, ex', -, -, -, L, -⟩ := W.keyed_some ex
    simp only [Board.message, Board.virtual, value, en, ex, ex', Option.elim]
    refine (L.tally _ hp _ _).trans (congrArg _ ?_)
    cases p <;> simp [Place.isCheck] at hp <;> simp [klin, Keyed.own]
  cases p <;> simp [Place.isCheck] at hp
  · exact key rfl
  · exact key rfl
  · obtain ⟨x, ex⟩ := batch_of e
    obtain ⟨x', top, ex', L, -⟩ := W.batch_some ex
    obtain ⟨h, hh, -⟩ := T.batch _ x ex
    rw [(W.points hh).1] at L
    simp only [Board.message, Board.virtual, value, Place.name, Place.ctx, ex, ex', Option.elim, L.old, (W.hold _).2, (W.points hh).1,
      lin, Session.own, add_zero, Field.of_self]
    exact L.tally ..
theorem Twin.cancels (W : Twin g l rem plan bad b s b' n (p', u')) (T : Tidy Q g bad b) {p : Place}
    (e : (b.set p.name).isSome) {i : ℕ} (hi : i ∈ b.honest bad p.name) {δ : F} (z : b'.tally i p + Field.masked.of δ .masked = 0) :
    Core.Cancels Q ((b'.honest bad p.name).image (b'.tally · p)) δ :=
  ⟨card_image_le.trans (by rw [W.honest]; exact (W.left T e).2), _, mem_image_of_mem _ (W.honest _ ▸ hi),
    by simpa [Field.of] using z⟩

theorem asked_check (W : Twin g l rem plan bad b s b' n (p', u')) (T : Tidy Q g bad b) {sid : ℕ} {D : Auth}
    {dw : Slot → Fin 768 → Fp} (C : b.Closed bad (.check sid D dw)) :
    Asked Q g l rem plan bad b s b' n p' u' (.check sid D dw) (n.core b' bad (.check sid D dw)) := by
  obtain ⟨x, ex⟩ := batch_of C.1.1
  replace ex : b.batch sid = some x := ex
  have hq := C.1.2 _ (surv_mem W T C.1.1)
  obtain ⟨x', top, ex', L, y, ks, N⟩ := W.batch_some ex
  have val : value b bad rem u' (.check sid D dw) = Field.masked.of (((u'.batch sid).total x.k.row).check D) := by
    simp only [value, Place.name, Place.ctx, ex, Option.elim, lin, Session.own, add_zero]
  obtain ⟨st, hb, start, got, ready⟩ := N.stage
  replace hb : p'.batch sid = _ := hb
  cases old : n.got ((false, sid), none, 1) with
  | some z =>
    obtain ⟨D', dw', hp, hz, -⟩ := got z old
    have := T.once _ _ (.check sid D' dw') hq (W.sent ▸ hp) rfl
    obtain ⟨rfl, rfl⟩ : D' = D ∧ dw' = dw := by simpa using this
    refine ⟨n, p', ?_, W, by simp [Place.ctx, old], rfl⟩
    refine (once_old (y := z) old).trans ?_
    rw [val, hz]; simp only [lin, Session.own, add_zero]
  | none =>
    obtain rfl := start old
    set τs := (b'.honest bad (false, sid)).image (b'.tally · (.check sid D dw))
    set δ := ((u'.batch sid).total x.k.row).check D
    refine ⟨{ n with got := update n.got ((false, sid), none, 1) (some (Field.masked.of δ)) },
      p'.setBatch sid (x.old, x.k, x.pub, if Core.Cancels Q τs δ then .ready D.1 dw else .ended), ?_, ?_, by simp [Place.ctx], rfl⟩
    · rw [val]
      refine once_law (q := .check sid D dw) old ?_
      rw [lawWith_map, law_call]
      simp only [core, Core.answer, hb, Hop.fixed_pure, PMF.pure_map]; rfl
    · have ne (a : Slot) (r : ℕ) : update n.got ((false, sid), none, 1) (some (Field.masked.of δ)) ((false, sid), some a, r) =
          n.got ((false, sid), some a, r) := update_of_ne (by simp) ..
      refine W.renew (sid := sid) (fun c hc => update_of_ne (fun z => hc (by rw [z])) ..) (twins_of ex ex' L y ks
        ⟨N.first, ⟨_, by simp [Core.Public.setBatch]; rfl, by simp, fun z hz => ?_, fun i hi D' dw' hp => ?_⟩,
          by simpa only [ne, Core.Public.setBatch] using N.fresh, by simpa only [ne, Core.Public.setBatch] using N.got,
          by simpa only [ne] using N.down⟩) rfl rfl rfl rfl
        (fun s hs => ⟨by simp [Core.Public.setBatch, update_of_ne hs], rfl⟩) (fun m hm => .inl hm)
        (let ⟨Ls, a1, a2, a3⟩ := W.spent; ⟨Ls, a1, a2, fun t ht => by rw [update_of_ne (by simp)]; exact a3 t ht⟩)
      · obtain rfl : Field.masked.of δ = z := by simpa using hz
        exact ⟨D, dw, W.sent ▸ hq, by simp only [lin, Session.own, add_zero]; rfl, fun i hi => ⟨W.counted ▸ C.2 rfl i hi,
          fun z => if_pos (W.cancels T (p := .check sid D dw) C.1.1 hi z)⟩⟩
      · exact absurd (ready i hi D' dw' hp) (by simp)

theorem ktwins_of {σ' : CS} {n₂ : Memo} {p₂ : Core.Public} {sid : ℕ} {x : Keyed} (W : Twin g l rem plan bad b s b' n σ')
    (e : b.keyed sid = some x) {st : Core.KeyingStage}
    (N : KNotes g b' n₂ p₂ sid (lead (left (b.honest bad (true, sid)) rem)) (b.honest bad (true, sid)) x.old.isNone
      ((σ'.2.keying sid).total σ'.2.s) (σ'.2.keying sid).wide (oldM σ'.2 x.old) st) :
    KTwins g l rem plan bad b b' n₂ (p₂, σ'.2) sid := by
  obtain ⟨x', _, a1, a2, a3, a4, a5, a6, -⟩ := W.keyed_some e
  unfold KTwins; rw [e]; exact ⟨x', st, a1, a2, a3, a4, a5, a6, N⟩
theorem Twin.not_kept (W : Twin g l rem plan bad b s b' n (p', u')) {sid : ℕ} {gen : Bool} {st : Core.KeyingStage}
    (e : p'.keying sid = some (gen, st)) (ne : st ≠ .kept) : b.kept sid = none := by
  cases c : b.kept sid with
  | none => rfl
  | some y => obtain ⟨_, z⟩ := (W.key sid y c).2; exact absurd (by simpa [e] using (show p'.keying sid = _ from z)) fun a : _ ∧ _ => ne a.2
theorem asked_seed (W : Twin g l rem plan bad b s b' n (p', u')) (T : Tidy Q g bad b) {r : Seeded}
    (C : b.Closed bad (.seedCheck r)) : Asked Q g l rem plan bad b s b' n p' u' (.seedCheck r) (n.core b' bad (.seedCheck r)) := by
  obtain ⟨x, ex⟩ := keyed_of C.1.1
  replace ex : b.keyed r.sid = some x := ex
  have hq := C.1.2 _ (surv_mem W T C.1.1)
  obtain ⟨x', st, -, -, -, -, -, -, N⟩ := W.keyed_some ex
  set tot := (u'.keying r.sid).total u'.s
  set δ := tot.seedCheck x.old.isNone r.sd r.D
  have val : value b bad rem u' (.seedCheck r) = Field.masked.of δ := by
    simp only [value, Place.name, Place.ctx, ex, Option.elim, klin, Keyed.own, add_zero]; rfl
  cases old : n.got ((true, r.sid), none, 2) with
  | some z =>
    obtain ⟨r', e, hp, hz, -⟩ := N.seed z old
    have := T.once _ _ (.seedCheck r') hq (W.sent ▸ hp) (by simp [Place.ctx, e])
    cases this
    exact ⟨n, p', by simp only [Memo.core, Place.ctx, old, Option.elim, val, hz]; rfl, W, by simp [Place.ctx, old], rfl⟩
  | none =>
    obtain ⟨rfl, last⟩ := N.start old
    have hb : p'.keying r.sid = _ := N.stage
    set τs := (b'.honest bad (true, r.sid)).image (b'.tally · (.seedCheck r))
    let sec : Val × (Fin 21 → Fq) := (tot.opened x.old.isNone (g (.weights (label r.sid) r.sd)) (g (.expandA r.sd.rho)),
      listing (g (.weights (label r.sid) r.sd)) (Wide.cast (u'.keying r.sid).wide))
    let st₂ : Core.KeyingStage := if Core.Cancels Q τs δ then .seeded r.sd else .ended
    refine ⟨{ n with got := update n.got ((true, r.sid), none, 2) (some (Field.masked.of δ))
                     second := update n.second r.sid (if Core.Cancels Q τs δ then sec else 0) },
      p'.stage r.sid x.old.isNone st₂, ?_, ?_, by simp [Place.ctx], rfl⟩
    · simp only [Memo.core, Place.ctx, old, Option.elim, val, lawWith_map]
      rw [law_call]
      simp only [core, Core.answer, hb, st₂]
      by_cases c : Core.Cancels Q τs δ
      · erw [if_pos c]; simp only [if_pos c]; exact PMF.pure_map ..
      · erw [if_neg c]; simp only [if_neg c]; exact PMF.pure_map ..
    · refine W.rekey (sid := r.sid) (fun c hc => update_of_ne (fun z => hc (by rw [z])) ..) (fun t ht => update_of_ne ht ..)
        (ktwins_of W ex (st := st₂) ⟨N.first, by simp [Core.Public.stage], by simp, fun z hz => ?_, fun i hi r' e hp => ?_, ?_⟩)
        (W.not_kept hb (by simp)) (.inl rfl) rfl (fun t ht => by simp [Core.Public.stage, update_of_ne ht]) rfl rfl rfl rfl
      · obtain rfl : Field.masked.of δ = z := by simpa using hz
        refine ⟨r, rfl, W.sent ▸ hq, rfl, fun i hi => ⟨W.counted ▸ C.2 rfl i hi, fun z => ?_⟩⟩
        have c := W.cancels T (p := .seedCheck r) C.1.1 hi z
        exact ⟨by simp only [update_self]; exact if_pos c, fun _ => if_pos c⟩
      · exact absurd old (N.passed i hi r' e hp).1
      · intro y hy; simp [update_of_ne, last] at hy
theorem Tidy.sown (T : Tidy Q g bad b) {j : ℕ} {r : Seeded} {ws : Weights} {A : Mat} (h : (j, Place.opened r ws A) ∈ b.sent) :
    (j, Place.seedCheck r) ∈ b.passed ∧ ws = g (.weights (label r.sid) r.sd) ∧ A = g (.expandA r.sd.rho) :=
  ⟨T.before _ _ h, T.picked _ _ h⟩
theorem asked_last (W : Twin g l rem plan bad b s b' n (p', u')) (T : Tidy Q g bad b) {r : Seeded}
    {ws : Weights} {A : Mat} {X : Fin 21 → Fp} {bits : F} {t : Vec 6 Fp} (C : b.Closed bad (.lastCheck r ws A X bits t)) :
    Asked Q g l rem plan bad b s b' n p' u' (.lastCheck r ws A X bits t) (n.core b' bad (.lastCheck r ws A X bits t)) := by
  obtain ⟨x, ex⟩ := keyed_of C.1.1
  replace ex : b.keyed r.sid = some x := ex
  have m := surv_mem W T C.1.1
  have hq := C.1.2 _ m
  obtain ⟨x', st, -, -, -, -, -, -, N⟩ := W.keyed_some ex
  set tot := (u'.keying r.sid).total u'.s
  set δ := tot.openedCheck x.old.isNone ws A X bits t
  have val : value b bad rem u' (.lastCheck r ws A X bits t) = Field.masked.of δ := by
    simp only [value, Place.name, Place.ctx, ex, Option.elim, klin, Keyed.own, add_zero]; rfl
  cases old : n.got ((true, r.sid), none, 4) with
  | some z =>
    obtain ⟨r', ws', A', X', bits', t', e, hp, hz, -⟩ := N.last z old
    have := T.once _ _ (.lastCheck r' ws' A' X' bits' t') hq (W.sent ▸ hp) (by simp [Place.ctx, e])
    cases this
    exact ⟨n, p', (once_old (y := z) old).trans (by rw [val, hz]), W, by simp [Place.ctx, old], rfl⟩
  | none =>
    obtain ⟨ps, rfl, rfl⟩ := T.sown (T.before _ _ hq)
    obtain ⟨got2, sec, st'⟩ := N.passed _ m r rfl (W.passed ▸ ps)
    obtain rfl := st' old
    have hb : p'.keying r.sid = _ := N.stage
    have nk := W.not_kept hb (by simp)
    set τs := (b'.honest bad (true, r.sid)).image (b'.tally · (.lastCheck r (g (.weights (label r.sid) r.sd)) (g (.expandA r.sd.rho)) X bits t))
    have sown {st} {r' : Seeded} (e : r'.sid = r.sid) (z : Sown g n x.old.isNone tot (u'.keying r.sid).wide r' (.seeded r.sd)) :
        Sown g { n with got := update n.got ((true, r.sid), none, 4) (some (Field.masked.of δ)) } x.old.isNone tot
          (u'.keying r.sid).wide r' st := ⟨z.1, by simp [e]⟩
    have ne : update n.got ((true, r.sid), none, 4) (some (Field.masked.of δ)) ((true, r.sid), none, 2) = n.got ((true, r.sid), none, 2) :=
      update_of_ne (by simp) ..
    let ok := Core.Cancels Q τs δ ∧ (x.old.isNone → Accepted bits t)
    refine ⟨{ n with got := update n.got ((true, r.sid), none, 4) (some (Field.masked.of δ)) },
      p'.finish r.sid x.old.isNone (Core.Cancels Q τs δ) r.sd bits t, ?_, ?_, by simp [Place.ctx], rfl⟩
    · rw [val]
      refine once_law (q := .lastCheck r _ _ X bits t) old ?_
      rw [lawWith_map, law_call]
      simp only [core, Core.answer, hb]
      exact PMF.pure_map ..
    · refine W.rekey (sid := r.sid) (second := n.second) (fun c hc => update_of_ne (fun z => hc (by rw [z])) ..) (fun _ _ => rfl)
        (ktwins_of W ex (st := if ok then .kept else .ended) ⟨N.first, ?_, fun c => ?_, fun z hz => ?_, fun i hi r' e hp => ?_,
          fun z hz => ?_⟩) nk ?_ ?_ (fun t ht => ?_) ?_ ?_ ?_ ?_
      · simp only [Core.Public.finish, ok]; split <;> simp [Core.Public.stage]
      · exact absurd (ne.symm.trans c) got2
      · obtain ⟨r', e, a1, a2, a3⟩ := N.seed z (ne.symm.trans hz)
        exact ⟨r', e, a1, a2, fun i hi => ⟨(a3 i hi).1, fun c => sown e ((a3 i hi).2 c)⟩⟩
      · exact ⟨ne.trans_ne got2, sown e (N.passed i hi r' e hp).2⟩
      · obtain rfl : Field.masked.of δ = z := by simpa using hz
        refine ⟨r, _, _, X, bits, t, rfl, W.sent ▸ hq, rfl, fun i hi => ⟨W.counted ▸ C.2 rfl i hi, fun z acc => ?_⟩⟩
        have c : ok := ⟨W.cancels T (p := .lastCheck r _ _ X bits t) C.1.1 hi z, acc⟩
        exact ⟨if_pos c, fun gen => by simp only [Core.Public.finish]; rw [if_pos c]; simp [gen]⟩
      · cases eo : x.old with
        | some o => left; simp only [Core.Public.finish]; split <;> simp [Core.Public.stage]
        | none =>
          refine .inr ⟨fun o => ?_, fun t ht y e z => ht (T.alone _ _ _ _ e ex z eo)⟩
          by_contra c
          obtain ⟨-, s₀, y, e, z, k⟩ := T.kept o (Option.isSome_iff_ne_none.2 c)
          rw [T.alone _ _ _ _ e ex z eo, nk] at k; cases k
      all_goals simp only [Core.Public.finish]; split <;> simp [Core.Public.stage, update_of_ne, *]

/-- At a closed place the reduction gets the core's message. -/
theorem asked (W : Twin g l rem plan bad b s b' n (p', u')) (T : Tidy Q g bad b) {p : Place} (C : b.Closed bad p) :
    ∃ n₂ p₂, lawWith (core Q g) (n.core b' bad p) (p', u') = .pure ((value b bad rem u' p, n₂), (p₂, u')) ∧
      Twin g l rem plan bad b s b' n₂ (p₂, u') ∧ (p.isCheck → n₂.got p.ctx ≠ none) := by
  have of {p : Place} {prog} (A : Asked Q g l rem plan bad b s b' n p' u' p prog) : ∃ n₂ p₂, lawWith (core Q g) prog (p', u') =
      .pure ((value b bad rem u' p, n₂), (p₂, u')) ∧ Twin g l rem plan bad b s b' n₂ (p₂, u') ∧ (p.isCheck → n₂.got p.ctx ≠ none) :=
    let ⟨n₂, p₂, e, W, c, _⟩ := A; ⟨n₂, p₂, e, W, fun _ => c⟩
  cases p with
  | first sid =>
    obtain ⟨x, ex⟩ := keyed_of C.1.1
    obtain ⟨x', st, -, -, -, -, -, -, N⟩ := W.keyed_some ex
    refine ⟨n, p', ?_, W, by simp [Place.isCheck]⟩
    simp only [Memo.core, lawWith_pure, value, Place.name, Place.ctx] at ex ⊢
    simp only [ex, Option.elim, klin, Keyed.own, show n.first (true, sid) = _ from N.first, (first_split ..).1]
  | seed sid D a =>
    obtain ⟨x, ex⟩ := keyed_of C.1.1
    obtain ⟨x', st, -, -, -, -, -, -, N⟩ := W.keyed_some ex
    refine ⟨n, p', ?_, W, by simp [Place.isCheck]⟩
    simp only [Memo.core, lawWith_pure, value, Place.name, Place.ctx] at ex ⊢
    simp only [ex, Option.elim, klin, Keyed.own, show n.first (true, sid) = _ from N.first, (first_split ..).2, add_zero]
  | seedCheck => exact of (asked_seed W T C)
  | opened r ws A =>
    obtain ⟨x, ex⟩ := keyed_of C.1.1
    obtain ⟨x', st, -, -, -, -, -, -, N⟩ := W.keyed_some ex
    have m := surv_mem W T C.1.1
    obtain ⟨ps, rfl, rfl⟩ := T.sown (C.1.2 _ m)
    refine ⟨n, p', ?_, W, by simp [Place.isCheck]⟩
    simp only [Memo.core, lawWith_pure, value, Place.name, Place.ctx] at ex ⊢
    simp only [ex, Option.elim, klin, Keyed.own, (N.passed _ m r rfl (W.passed ▸ ps)).2.1, add_zero]
  | lastCheck => exact of (asked_last W T C)
  | load sid =>
    obtain ⟨x, ex⟩ := batch_of C.1.1
    obtain ⟨x', top, -, L, -, -, N⟩ := W.batch_some ex
    refine ⟨n, p', ?_, W, by simp [Place.isCheck]⟩
    simp only [Memo.core, lawWith_pure, value, Place.name, Place.ctx] at ex ⊢
    simp only [ex, Option.elim, show n.first (false, sid) = _ from N.first, surv, show x.elem _ _ (lead (left (b.honest bad (false, sid)) rem)) = _ from L.top]
  | check => exact of (asked_check W T C)
  | one => exact of (asked_one W T C.1)
  | two => exact of (asked_two W T C.1)
  | three => exact of (asked_three W T C.1)
  | four => exact of (asked_four W T C.1)

/-- The real sum at a place of a started session. -/
theorem Twin.sum (W : Twin g l rem plan bad b s b' n (p', u')) (T : Tidy Q g bad b) {p : Place} (e : (b.set p.name).isSome) :
    ∑ j ∈ b.honest bad p.name, b.message j p + b.virtual p = ∑ j ∈ b'.honest bad p.name, b'.message j p + b'.virtual p +
      (value b bad rem u' p - b'.own (lead (b'.honest bad p.name)) p) := by
  have ne := (W.left T e).1
  rw [W.honest]
  rcases en : p.name with ⟨_ | _, t⟩ <;> rw [en] at e ne
  · obtain ⟨x, ex⟩ := batch_of e
    obtain ⟨x', top, ex', L, -⟩ := W.batch_some ex
    obtain ⟨h, hh, act, -⟩ := T.batch _ x ex
    obtain ⟨ps, few, P, -⟩ := W.points hh
    have H : b.honest bad (false, t) = x.S.filter (¬ bad ·) := by simp [Board.honest, Board.set, ex]
    have top' := L.top
    rw [ps] at L
    simp only [Board.message, Board.virtual, Board.own, value, en, ex, ex', Option.elim, surv, top', L.old, (W.hold _).2]
    rw [ps]
    exact L.sum few (H ▸ set_of W act.1 act.2) P p (by rw [en])
  · obtain ⟨x, ex⟩ := keyed_of e
    obtain ⟨x', st, ex', -, -, -, L, -⟩ := W.keyed_some ex
    have H : b.honest bad (true, t) = x.S.filter (¬ bad ·) := by simp [Board.honest, Board.set, ex]
    simp only [Board.message, Board.virtual, Board.own, value, en, ex, ex', Option.elim, L.old, L.S, (W.hold _).2]
    rw [← congrArg (fun o : Option ℕ => klin o.isNone x'.rest 0 p) L.old]
    refine L.sum ne ?_ p
    cases eo : x.old with
    | none => simp [oldM]
    | some o =>
      obtain ⟨h, hh, act⟩ := (T.keyed _ x ex).2.2 o eo
      obtain ⟨ps, few, P, -⟩ := W.points hh
      simp only [ps]
      exact P.held few (H ▸ set_of W act.1 act.2)
end MoulinUnaided.Adaptive
