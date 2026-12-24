import Sylvanite.Proof.Impl.Tokens.DeskRefineKitFront
import Sylvanite.Proof.Impl.Tokens.AsksTwinStep
/-! The marks and the lease. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

theorem Tab'.idle {e c lead u a h cl j z u' a' cl' z' f} (t : Tab' Z e c lead u a h cl j z) (n : j.phase ≠ .idle) (o : cl.op = 1#u8)
    (s : cl'.owner = cl.owner ∧ cl'.op = cl.op ∧ cl'.site = cl.site ∧ cl'.dead = false ∧ cl'.stage = .idle ∧ cl'.shelf = cl.shelf ∧
      cl'.started = cl.started) : Tab' Z e c lead u' a' h cl' { j with phase := .idle, fresh := f } z' := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇⟩ := s
  have u : j.used = true := by
    by_contra y; exact n ((t.once (by simp [o])).2 (by simpa using y)).1
  refine ⟨⟨s₁ ▸ t.same.1, s₂ ▸ t.same.2.1, s₃ ▸ t.same.2.2.1, s₂ ▸ t.same.2.2.2.1, s₄⟩, s₅, s₆ ▸ t.shelf, ⟨fun _ y => (y rfl).elim, ?_⟩,
    by simp [s₂, o], fun _ => ⟨s₇ ▸ (t.once (by simp [o])).1, by simp [u]⟩, fun y => (y rfl).elim⟩
  simp [s₂, o, u]

/-- A refill goes on; the clerk keeps its times. -/
theorem Tab'.on {e c lead u a h cl j z u' a' cl' z' f p} (t : Tab' Z e c lead u a h cl j z) (n : j.phase ≠ .idle) (o : cl.op = 1#u8)
    (s : cl'.owner = cl.owner ∧ cl'.op = cl.op ∧ cl'.site = cl.site ∧ cl'.dead = false ∧ cl'.stage = stageOf p ∧ cl'.shelf = cl.shelf ∧
      cl'.started = cl.started) (hd : cl'.holds ↔ Within' p .unbar .release)
    (b : Busy' Z e c lead u' a' h cl' { j with phase := p, fresh := f } z') : Tab' Z e c lead u' a' h cl' { j with phase := p, fresh := f } z' := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇⟩ := s
  have u : j.used = true := by
    by_contra y; exact n ((t.once (by simp [o])).2 (by simpa using y)).1
  refine ⟨⟨s₁ ▸ t.same.1, s₂ ▸ t.same.2.1, s₃ ▸ t.same.2.2.1, s₂ ▸ t.same.2.2.2.1, s₄⟩, s₅, s₆ ▸ t.shelf, ⟨fun _ _ => hd, ?_⟩,
    by simp [s₂, o], fun _ => ⟨s₇ ▸ (t.once (by simp [o])).1, by simp [u]⟩, fun _ => b⟩
  simp [s₂, o, u]

theorem Records.leased {e N c lead u a} (r : Records Z e N c lead u a) {x} (l : x.2 ≤ e.t + lead + 4200 ∧ (x.2 ≠ 0 → 1 ≤ e.t)) :
    Records Z e N c lead { u with lease := x } a := ⟨r.dir, r.count, r.key, l, r.version, r.tokens, r.few⟩

theorem goes_release : Goes .release := by
  intro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc hp g ad tm
  obtain ⟨cl, now, hcl, ow, hu, ha, st, rc, em, t, b, ⟨op, cop, stg, lv, nw⟩, ⟨e, rd, nl⟩, go⟩ := K.refill hj hc hp rfl g ad tm
  refine go ?_
  clear go
  have hd : Holding j := by simp only [Holding, hp]; decide
  have al := K.alone hj hd lv
  have ls := b.lease hd lv
  simp only [answer, if_neg (nl (by decide)), stg, stageOf, refill, Ind.flat_pure', (b.release hp).1, ow]
  refine .pure ⟨rfl, ?_⟩
  simp only [Phase.Next, true_or, if_true, reduceCtorEq, if_false]
  rw [← Function.update_eq_self j.owner a]
  have tb {u' f} := t.idle (u' := u') (a' := a j.owner) (cl' := { cl with owner := j.owner, stage := .idle }) (z' := zs h) (f := f) (by simp [hp]) cop
    ⟨ow.symm, rfl, rfl, t.same.2.2.2.2, rfl, rfl, rfl⟩
  by_cases wr : r.fault ≠ some false
  · rw [if_pos wr]
    refine K.eff (u' := { w.users j.owner with lease := (cl.version + 2, 0) }) (by omega) hcl ow hu ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
      (fun _ _ => rfl) ((rc.more (.refl _) (by omega)).leased (by simp)) ?_ tb (fun i x n p q => ?_) fun y => absurd y (by (try dsimp only [Holding]); decide)
    · rw [if_pos ⟨wr, by simp [hp, Phase.swaps]⟩, Mem.write, hp]
      conv_lhs => rw [em]
      simp only [Shelf.mem, Mem.mk.injEq, true_and]
      rw [Nat.sub_eq_zero_of_le (by omega)]; rfl
    · exact ⟨rfl, .inl ⟨rfl, by simp [staled, hp, Phase.writes]⟩, .inl ⟨rfl, rfl⟩,
        .inr ⟨by simp [staled, hp, Phase.writes, wr, q, Phase.swaps], by simp [ls], al i x n p q⟩,
        .inl ⟨rfl, by simp [staled, hp, Phase.writes]⟩, .inl ⟨rfl, by simp [staled, hp, Phase.writes]⟩⟩
  · rw [if_neg wr]
    refine K.eff (by omega) hcl ow hu (w.set_eq ..) ⟨rfl, rfl⟩ rfl
      (fun _ _ => rfl) (rc.more (.refl _) (by omega)) ?_ tb (fun i x n p q => ?_) fun y => absurd y (by (try dsimp only [Holding]); decide)
    · rw [if_neg fun y => wr y.1]; exact em
    · rw [show staled j r.fault _ x = x.fresh by funext y; simp [staled, wr]]; exact .refl

theorem small_marked (l n i m) (h : n ≤ 16) : (L.writeTimes (Client.marked l n i m)).length ≤ 130 := by
  change (Rec.encTimes _).length ≤ _
  have (l : List ℕ) : (l.flatMap (be 8)).length = 8 * l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [List.flatMap_cons, ih, length_be]; omega
  simp only [Rec.encTimes, encList, List.length_append, length_be, this, Client.marked, List.length_map, List.length_range]
  omega

/-- The write of the marks waits, and is refused. -/
theorem give_refuse {e cf lead u} {a : ℕ → Whole} {σ} {c : Bl S Z.X} {h cl j z} {cl' : Clerk} (b : Busy' Z e cf lead u (a j.owner) h cl j z)
    (st : Settings Z cf lead) (ha : (a j.owner).cfg = some (cf, lead)) (p : Within' j.phase .peek .mark) {now} (rd : Ind.Reads 300 σ.time lead now)
    (o : cl'.owner = j.owner) (sh : cl'.shelf = cl.shelf) (w : Hall Λ) (br) :
    flat Z.under (give Z.P w h cl' failed (some false) br now) ((a, σ), c) =
      let cl₂ := cl'.plan (.Fail .Store) false now.val
      pure ((cl₂.emit now, w.set h { cl₂ with dead := (cl₂.emit now).isNone }), (Function.update a j.owner { a j.owner with
        seats := put (a j.owner).seats true (3 * h + cl.shelf) ⟨((a j.owner).seats true (3 * h + cl.shelf)).mem, none⟩ }, σ), c) := by
  obtain ⟨bz, hb, -, -, -, d⟩ := b.doing (by rintro e; rw [e] at p; revert p; decide)
  obtain ⟨q, old, n, p₁, p₂, p₃, l₁, l₂⟩ : ∃ q old n, bz.pos = .dueSwap q ∧ bz.todo = rust (.swap 0 old n) ∧ bz.swap = none ∧
      old.length ≤ 130 ∧ n.length ≤ 130 := by
    unfold Doing at d
    generalize j.phase = ph at d p
    cases ph <;> first | exact absurd p (by decide) | skip
    all_goals obtain ⟨old, ⟨x, y, v⟩, -, l, -⟩ := d; exact ⟨_, old, _, x, y, v, l, small_marked _ _ _ _ st.ok.cells.1⟩
  rw [show (0 : ℕ) = (0#u8 : U8).val from rfl, Visits.Twin.rust_sw 0#u8 (by decide) (l₁.trans (by norm_num)) (l₂.trans (by norm_num))] at p₂
  rw [← o, ← sh] at hb
  rw [give_plain (one_refuse (o ▸ ha) hb rd p₁ p₂ p₃) rfl hb (by simp [p₁]) (by simp [p₁]), o, sh]
  simp [put]

theorem goes_peek : Goes .peek := by
  intro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc hp g ad tm
  obtain ⟨cl, now, hcl, ow, hu, ha, st, rc, em, t, b, ⟨op, cop, stg, lv, nw⟩, ⟨e, rd, nl⟩, go⟩ := K.refill hj hc hp rfl g ad tm
  refine go ?_
  clear go
  have nh : cl.holds = false := Bool.eq_false_iff.2 fun y => absurd (hp ▸ (t.holds.1 cop (by simp [hp])).1 y : Within' .peek .unbar .release) (by decide)
  have bt : bit Z.P cm.2 j w.now.1 r.jitter = decide ¬ (w.users j.owner).lease.2 < now.val := by
    have := rc.lease
    have := cm.2.lead.isLt
    have := (b.due op).1.trans (Nat.mod_le ..)
    have := b.began
    have ls := congrArg (·.lease.val) em
    simp only [Shelf.mem, Fin.val_ofNat, env] at ls ‹_ ∧ j.began ≤ _› ‹_ ≤ _ + 4200 ∧ _›
    rw [Nat.mod_eq_of_lt (by omega)] at ls
    simp only [bit, hp, decide_eq_decide, Fin.lt_def, ls, e]; omega
  have mm {x : Prop} [Decidable x] : (if x ∧ (j.phase.swaps → bit Z.P cm.2 j w.now.1 r.jitter) then cm.2.write Z.P j s.now.1
      (Z.k.outputs * (cfgV (completed cm.1)).count) else cm.2) = cm.2 := by simp [Mem.write, hp]
  have sp (x) := staled_none (j := j) (by simp [hp, Phase.writes]) r.fault (bit Z.P cm.2 j w.now.1 r.jitter) x
  simp only [answer, if_neg (nl (by decide)), stg, stageOf, refill, Ind.flat_pure', ow]
  by_cases ok : r.fault = none ∧ (w.users j.owner).lease.2 < now.val
  · have b0 : bit Z.P cm.2 j w.now.1 r.jitter = false := by simp [bt, ok.2]
    rw [if_pos ok, if_neg (by simp [ok.1, b0])]
    refine .pure ⟨rfl, ?_⟩
    rw [if_pos (show Phase.peek.Next .hold _ from .inr ⟨by decide, by decide, fun _ => ⟨by simp [ok.1, b0, Phase.wants], rfl⟩⟩)]
    simp only [reduceCtorEq, if_false]
    rw [← Function.update_eq_self j.owner a]
    refine K.eff (by omega) hcl ow hu (w.set_eq ..) ⟨rfl, rfl⟩ rfl (fun _ _ => rfl) (rc.more (.refl _) (by omega)) (mm.trans em)
      (t.on (by simp [hp]) cop ⟨ow.symm, rfl, rfl, t.same.2.2.2.2, rfl, rfl, rfl⟩ (by simp only [nh]; decide) ?_) (fun i x _ _ _ => sp x ▸ .refl)
      fun y => absurd y (by (try dsimp only [Holding]); decide)
    refine ⟨by simp [opOf, op], b.began, b.shelf, by simpa [hp] using b.last, b.cell, b.shown, b.due, fun _ => b.key (by rw [hp]; decide),
      fun _ => b.mem (by rw [hp]; decide), fun _ => b.none (by rw [hp]; decide), fun _ => ?_, fun y => absurd y (by (try dsimp only [Holding]); decide),
      fun y => absurd y (by (try dsimp only [Holding]); decide), nofun, fun _ => ?_⟩
    · simp only [hp, ok.1, Option.elim_none, Phase.reads, or_true, decide_true, if_true, true_and, env]; omega
    · obtain ⟨bz, x₁, x₂, x₃, x₄, d⟩ := b.doing (by simp [hp])
      refine ⟨bz, x₁, x₂, x₃, fun _ => x₄ (by rw [hp]; decide), ?_⟩
      simpa [Doing, hp, Phase.reads, Live] using d
  · rw [if_neg ok, give_refuse b st ha (by rw [hp]; decide) rd, if_pos (by
      rcases e : r.fault with _ | _ <;> simp [bt]; simpa [e] using ok)]
    case o => rfl
    case sh => rfl
    simp only [Clerk.plan, nh, Bool.false_eq_true, if_false, Clerk.emit, passed]
    refine .pure ⟨rfl, ?_⟩
    simp only [Phase.Next, true_or, if_true, reduceCtorEq, if_false]
    exact K.eff (by omega) hcl ow hu (w.set_eq ..) ⟨rfl, rfl⟩ rfl (seats_put t.shelf) ((rc.more (.refl _) (by omega)).seats _) (mm.trans em)
      (t.idle (by simp [hp]) cop ⟨ow.symm, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun i x _ _ _ => sp x ▸ .seats _) fun y => absurd y (by (try dsimp only [Holding]); decide)

theorem goes_hold : Goes .hold := by
  intro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc hp g ad tm
  obtain ⟨cl, now, hcl, ow, hu, ha, st, rc, em, t, b, ⟨op, cop, stg, lv, nw⟩, ⟨e, rd, nl⟩, go⟩ := K.refill hj hc hp rfl g ad tm
  refine go ?_
  clear go
  have bt : bit Z.P cm.2 j w.now.1 r.jitter = j.fresh .lease := by simp only [bit, hp]
  have hh := b.hold hp
  have hit : (w.users j.owner).lease = (cl.version, cl.till) ↔ j.fresh .lease = true := by
    split at hh <;> rename_i y
    · simp [y, hh.1]
    · simp only [y, Bool.false_eq_true, iff_false]; intro z; simp [z] at hh
  have bg := b.began
  have du := (b.due op).1.trans (Nat.mod_le ..)
  have ld := cm.2.lead.isLt
  simp only [env] at bg hh
  have al (y : j.fresh .lease = true) (i x) (p : s.jobs i = some x) (q : x.owner = j.owner) : ¬ (Holding x ∧ Live w.now.1 x) := by
    rintro ⟨x₁, x₂⟩
    obtain ⟨cl', -, -, -, -, -, -, -, t'⟩ := K.job (c := cm) p (q ▸ hc)
    have ni : x.phase ≠ .idle := by intro z; simp only [Holding, z] at x₁; revert x₁; decide
    have b' := t'.busy ni
    have o' : x.op = 1#u8 := by
      have := b'.op
      unfold Holding at x₁
      generalize x.phase = ph at this x₁
      cases ph <;> first | exact absurd x₁ (by decide) | exact (Option.some.inj this).symm
    have l₁ := congrArg Prod.snd (q ▸ b'.lease x₁ x₂)
    have := b'.began.1
    rw [if_pos y] at hh
    simp only [Live, life, o', if_true] at x₂ l₁
    omega
  have key {cl' a' z' p'} {w' : Hall Λ} (ew : w' = if (w.users j.owner).lease = (cl.version, cl.till) ∧ r.fault ≠ some false then
        w.store j.owner { w.users j.owner with lease := (cl.version + 1, cl.began + 3900) } else w) (own : cl'.owner = j.owner)
      (ea : ∃ f, a' = { a j.owner with seats := f }) (seats : ∀ i, i / 3 ≠ h → a'.seats true i = (a j.owner).seats true i)
      (tb : Tab' Z (env Z (w, (a, σ), c)) cm.1 cm.2.lead (w'.users j.owner) a' h cl'
        { j with phase := p', fresh := fun r => j.fresh r ∨ j.phase.reads = some r } z') (hp' : Within' p' .unbar .release → j.fresh .lease = true) :
      Knit Z (N + 18) (w'.set h cl', (Function.update a j.owner a', σ), c)
        ((s.effect Z.P Z.k h j cm r.fault (j.fresh .lease) p', σ', Function.update zs h z'), c') := by
    obtain ⟨f, rfl⟩ := ea
    by_cases wr : (w.users j.owner).lease = (cl.version, cl.till) ∧ r.fault ≠ some false
    · rw [if_pos wr] at ew; subst ew
      have fr := hit.1 wr.1
      simp only [Hall.store, Function.update_self] at tb
      refine K.eff (by omega) hcl ow hu ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ own seats
        (((rc.more (.refl _) (by omega)).leased (by simp only [env]; omega)).seats _) ?_ tb (fun i x n p q => ?_) fun _ _ i x _ => al fr i x
      · rw [if_pos ⟨wr.2, fun _ => fr⟩, Mem.write, hp]
        conv_lhs => rw [em]
        simp only [Shelf.mem, Mem.mk.injEq, true_and, nw]
        congr 1; omega
      · exact ⟨rfl, .inl ⟨rfl, by simp [staled, hp, Phase.writes]⟩, .inl ⟨rfl, rfl⟩,
          .inr ⟨by simp [staled, hp, Phase.writes, wr.2, q, fr], by simp [wr.1], al fr i x p q⟩,
          .inl ⟨rfl, by simp [staled, hp, Phase.writes]⟩, .inl ⟨rfl, by simp [staled, hp, Phase.writes]⟩⟩
    · rw [if_neg wr] at ew; subst ew
      have nw' : ¬ (r.fault ≠ some false ∧ (j.phase.swaps → j.fresh .lease)) := fun y => wr ⟨hit.2 (y.2 (by simp [hp, Phase.swaps])), y.1⟩
      refine K.eff (by omega) hcl ow hu (Hall.set_eq ..) ⟨rfl, rfl⟩ own seats ((rc.more (.refl _) (by omega)).seats _)
        ((if_neg nw').trans em) tb (fun i x n p q => ?_) fun y _ i x _ => al (hp' y) i x
      rw [show staled j r.fault _ x = x.fresh by funext y; simp only [staled, nw']; simp]; exact .seats _
  simp only [answer, if_neg (nl (by decide)), stg, stageOf, refill, Ind.flat_pure', ow, bt]
  by_cases ok : r.fault = none ∧ (w.users j.owner).lease = (cl.version, cl.till)
  · have fr := hit.1 ok.2
    rw [if_pos ok, if_neg (show ¬ (r.fault.isSome = true ∨ ¬ j.fresh .lease = true) by simp [ok.1, fr])]
    refine .pure ⟨rfl, ?_⟩
    rw [if_pos (show Phase.hold.Next .unbar _ from .inr ⟨by decide, by decide, fun _ => ⟨by simp [ok.1, fr, bt, Phase.wants], rfl⟩⟩)]
    simp only [reduceCtorEq, if_false]
    rw [← Function.update_eq_self j.owner a]
    refine key rfl rfl ⟨_, rfl⟩ (fun _ _ => rfl)
      (t.on (by simp [hp]) cop ⟨ow.symm, rfl, rfl, t.same.2.2.2.2, rfl, rfl, rfl⟩ (by simp only [ok]; decide) ?_) fun _ => fr
    refine ⟨by simp [opOf, op], b.began, b.shelf, by simpa [hp] using b.last, b.cell, b.shown, b.due, fun _ => b.key (by rw [hp]; decide),
      fun _ => b.mem (by rw [hp]; decide), fun _ => b.none (by rw [hp]; decide), nofun, fun _ _ => by simp [ok, Hall.store],
      fun y => absurd y (by (try dsimp only [Holding]); decide), nofun, fun _ => ?_⟩
    obtain ⟨bz, x₁, x₂, x₃, x₄, d⟩ := b.doing (by simp [hp])
    refine ⟨bz, x₁, x₂, x₃, fun _ => x₄ (by rw [hp]; decide), ?_⟩
    simpa [Doing, hp, Phase.reads, Live] using d
  · rw [if_neg ok, give_refuse b st ha (by rw [hp]; decide) rd, if_pos (show r.fault.isSome = true ∨ ¬ j.fresh .lease = true by
      rcases e : r.fault with _ | _ <;> simp [← hit]; simpa [e] using ok)]
    case o => rfl
    case sh => rfl
    simp only [Clerk.plan, ok, decide_false, Bool.false_eq_true, if_false, Clerk.emit, passed]
    refine .pure ⟨rfl, ?_⟩
    simp only [Phase.Next, true_or, if_true, reduceCtorEq, if_false]
    exact key rfl rfl ⟨_, rfl⟩ (seats_put t.shelf) (t.idle (by simp [hp]) cop ⟨ow.symm, rfl, rfl, rfl, rfl, rfl, rfl⟩) fun y => absurd y (by (try dsimp only [Holding]); decide)

theorem goes_unbar : Goes .unbar := by
  intro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc hp g ad tm
  obtain ⟨cl, now, hcl, ow, hu, ha, st, rc, em, t, b, ⟨op, cop, stg, lv, nw⟩, ⟨e, rd, nl⟩, go⟩ := K.refill hj hc hp rfl g ad tm
  refine go ?_
  clear go
  have hd : Holding j := by simp only [Holding, hp]; decide
  have hs : cl.holds = true := (t.holds.1 cop (by simp [hp])).2 hd
  have al := K.alone hj hd lv
  have sp (x y) := staled_none (j := j) (by simp [hp, Phase.writes]) r.fault y x
  have key {cl' a' z' p' y} {w' : Hall Λ} (ew : w' = if r.fault ≠ some false then
        w.store j.owner { w.users j.owner with bar := false } else w) (own : cl'.owner = j.owner)
      (ea : ∃ f, a' = { a j.owner with seats := f }) (seats : ∀ i, i / 3 ≠ h → a'.seats true i = (a j.owner).seats true i)
      (tb : Tab' Z (env Z (w, (a, σ), c)) cm.1 cm.2.lead (w'.users j.owner) a' h cl'
        { j with phase := p', fresh := fun r => j.fresh r ∨ j.phase.reads = some r } z') :
      Knit Z (N + 18) (w'.set h cl', (Function.update a j.owner a', σ), c)
        ((s.effect Z.P Z.k h j cm r.fault y p', σ', Function.update zs h z'), c') := by
    obtain ⟨f, rfl⟩ := ea
    have mm {x : Prop} [Decidable x] : (if x ∧ (j.phase.swaps → y) then cm.2.write Z.P j s.now.1
      (Z.k.outputs * (cfgV (completed cm.1)).count) else cm.2) = cm.2 := by simp [Mem.write, hp]
    have rc' := rc.more (.refl _) (show N ≤ N + 18 by omega)
    split at ew <;> subst ew
    · simp only [Hall.store, Function.update_self] at tb
      refine K.eff (by omega) hcl ow hu ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ own seats
        ⟨rc'.dir, rc'.count, rc'.key, rc'.lease, rc'.version, rc'.tokens, rc'.few⟩ (mm.trans em) tb (fun i x n p q => ?_) fun _ _ => al
      rw [sp]
      exact ⟨rfl, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inr (.inr (al i x n p q)), .inl ⟨rfl, rfl⟩⟩
    · exact K.eff (by omega) hcl ow hu (Hall.set_eq ..) ⟨rfl, rfl⟩ own seats (rc'.seats _) (mm.trans em) tb
        (fun i x _ _ _ => sp x y ▸ .seats _) fun _ _ => al
  simp only [answer, if_neg (nl (by decide)), stg, stageOf, refill, Ind.flat_pure', ow, and_true]
  by_cases ok : r.fault = none
  · rw [if_pos ok, if_neg (show ¬ r.fault.isSome = true by simp [ok])]
    obtain ⟨bz, x₁, x₂, x₃, x₄, d⟩ := b.doing (by simp [hp])
    have td : ∃ o n, cl.todo = .Swap 0#u8 o n := by
      simp only [Doing, hp] at d
      obtain ⟨old, ⟨-, y, -⟩, -, l, -⟩ := d
      rw [show (0 : ℕ) = (0#u8 : U8).val from rfl, Visits.Twin.rust_sw 0#u8 (by decide) (l.trans (by norm_num))
        ((small_marked _ _ _ _ st.ok.cells.1).trans (by norm_num))] at y
      exact ⟨_, _, x₃.trans y⟩
    obtain ⟨o, n, td⟩ := td
    refine .pure ⟨by simp [Clerk.emit, td, passed], ?_⟩
    rw [if_pos (show Phase.unbar.Next .mark _ from .inr ⟨by decide, by decide, fun _ => ⟨by simp [ok, Phase.wants, Phase.swaps], rfl⟩⟩)]
    simp only [reduceCtorEq, if_false]
    rw [← Function.update_eq_self j.owner a]
    refine key rfl rfl ⟨_, rfl⟩ (fun _ _ => rfl)
      (t.on (by simp [hp]) cop ⟨ow.symm, rfl, rfl, t.same.2.2.2.2, rfl, rfl, rfl⟩ (by simp only [hs]; decide) ?_)
    refine ⟨by simp [opOf, op], b.began, b.shelf, by simpa [hp] using b.last, b.cell, b.shown, b.due, fun _ => b.key (by rw [hp]; decide),
      fun _ => b.mem (by rw [hp]; decide), fun _ => b.none (by rw [hp]; decide), nofun,
      fun _ _ => by simpa [ok, Hall.store] using b.lease hd lv, fun _ _ => by simp [ok, Hall.store, hp, Phase.reads], nofun,
      fun _ => ⟨bz, x₁, x₂, x₃, fun _ => x₄ (by rw [hp]; decide), ?_⟩⟩
    simpa [Doing, hp, Phase.reads, Live] using d
  · rw [if_neg ok, give_refuse b st ha (by rw [hp]; decide) rd, if_pos (show r.fault.isSome = true by
      simpa [Option.isSome_iff_ne_none] using ok)]
    case o => exact ow
    case sh => rfl
    simp only [Clerk.plan, hs, if_true, Clerk.emit, ending]
    refine .pure ⟨rfl, ?_⟩
    rw [if_pos (show Phase.unbar.Next .release _ from .inr ⟨by decide, by decide, by simp⟩)]
    simp only [reduceCtorEq, if_false]
    refine key rfl ow ⟨_, rfl⟩ (seats_put t.shelf)
      (t.on (by simp [hp]) cop ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by dsimp only; decide) ?_)
    refine ⟨by simp [opOf, op], b.began, b.shelf, by simp [counts, life, op, cop], b.cell, b.shown, b.due, fun y => absurd y (by (try dsimp only [Holding]); decide),
      fun y => absurd y (by (try dsimp only [Holding]); decide), fun y => absurd y (by (try dsimp only [Holding]); decide), nofun, fun _ _ => ?_, fun y => absurd y (by (try dsimp only [Holding]); decide),
      fun _ => ⟨fun _ => rfl, rfl⟩, fun y => (y rfl).elim⟩
    have := b.lease hd lv
    split <;> simpa [Hall.store] using this

theorem goes_marks : Goes .marks := by
  intro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc hp g ad tm
  obtain ⟨cl, now, hcl, ow, hu, ha, st, rc, em, t, b, ⟨op, cop, stg, lv, nw⟩, ⟨e, rd, nl⟩, go⟩ := K.refill hj hc hp rfl g ad tm
  refine go ?_
  clear go
  have nh : cl.holds = false := Bool.eq_false_iff.2 fun y =>
    absurd (hp ▸ (t.holds.1 cop (by simp [hp])).1 y : Within' .marks .unbar .release) (by decide)
  obtain ⟨bz, hb, x₂, x₃, x₄, d⟩ := b.doing (by simp [hp])
  simp only [Doing, hp] at d
  obtain ⟨p₁, p₂, p₃⟩ := d
  rw [show (0 : ℕ) = (0#u8 : U8).val from rfl, Visits.Twin.rust_rd] at p₂
  obtain ⟨dn, hdn⟩ := Option.isSome_iff_exists.1 rc.dir.1
  have tk : Client.tick (cfgV (completed cm.1)) cl.began = tick Z w.now.1 := by
    have er : era Z.P w.now.1 = _ := b.era (by have := cm.2.lead.isLt; omega) op lv
    have lt : cl.began < 2 ^ 63 := by
      have : cl.began = j.began + cm.2.lead ∧ j.began ≤ w.now.1 + 300 := b.began
      have : w.now.1 < 2 ^ 62 := K.glob.now.2.2.1
      have := cm.2.lead.isLt
      omega
    rw [tick, er, Client.tick, Client.begun, st.period.1, min_eq_left (by unfold Client.top; omega), mul_comm]
    have := Nat.div_add_mod cl.began Z.P
    omega
  have bt : bit Z.P cm.2 j w.now.1 r.jitter = decide (dn[j.cell.val]? = some (tick Z w.now.1)) := by
    simp only [bit, hp]
    conv_lhs => rw [em]
    simp only [Shelf.mem, hdn, Option.getD_some, tick]
    exact decide_eq_decide.2 .rfl
  have mm {x : Prop} [Decidable x] : (if x ∧ (j.phase.swaps → bit Z.P cm.2 j w.now.1 r.jitter) then cm.2.write Z.P j s.now.1
      (Z.k.outputs * (cfgV (completed cm.1)).count) else cm.2) = cm.2 := by simp [Mem.write, hp]
  have sp (x) := staled_none (j := j) (by simp [hp, Phase.writes]) r.fault (bit Z.P cm.2 j w.now.1 r.jitter) x
  have st1 (y : Client.Next L Unit Unit Stock) (ey : y = Client.step (cfgV (completed cm.1)) ((a j.owner).seats true (3 * h + cl.shelf)).mem bz.pos
      (if r.fault.isSome then .failed .store else .bytes (a j.owner).dir)) (n : ∀ x, y.2.2 ≠ .header x) (nt : ∀ d, timed d (rust y.2.2) = false) :
      Z.one (.step true (3 * h + cl.shelf) r.ev r.fault now) (a j.owner) σ c = pure (([rust y.2.2], { a j.owner with
        seats := put (a j.owner).seats true (3 * h + cl.shelf) (Visits.landed bz now y) }, σ), c) := by
    rw [one_step ha hb rd (by simp [Late, p₂, counts])]
    have dr := (x₄ (by rw [hp]; decide)).1
    obtain ⟨pos, td, sw, bg, ak, dr, op⟩ := bz
    dsimp only at p₁ p₂ p₃ dr ey; subst p₁ p₂ p₃ dr
    have ev : Ind.plain (if r.fault.isSome then .Failed .Store else ofBytes (some (a j.owner).dir)) =
        if r.fault.isSome then .failed .store else .bytes (a j.owner).dir := by
      split; exacts [rfl, Visits.Twin.plain_small (Visits.Twin.small_times hdn)]
    simp only [Ind.perform, writes, show ¬ Action.Read 0#u8 = .Read 2#u8 by simp, if_false, outer, access, if_true, Ind.flat_pure', pure_bind,
      filled, Notes.keep, ev, ← ey]
    rw [flat_seated n]
    simp [Visits.cut, nt, asks]
  have idle {act o z'} {y : Client.Next L Unit Unit Stock} (e : rust y.2.2 = act) (en : ended act) (po : ∀ n, passed n act = some o) :
      let cl' := cl.plan act (Option.any (·.drawn) (put (a j.owner).seats true (3 * h + cl.shelf) (Visits.landed bz now y) true (3 * h + cl.shelf)).busy) now.val
      cl'.emit now = some o ∧ Knit Z (N + 18) (w.set h { cl' with dead := (cl'.emit now).isNone },
        (Function.update a j.owner { a j.owner with seats := put (a j.owner).seats true (3 * h + cl.shelf) (Visits.landed bz now y) }, σ), c)
        ((s.effect Z.P Z.k h j cm r.fault (bit Z.P cm.2 j w.now.1 r.jitter) .idle, σ', Function.update zs h z'), c') := by
    intro cl'
    have sg : cl'.stage = .idle := by cases act <;> simp [ended] at en <;> simp [cl', Clerk.plan, nh]
    have em' : cl'.emit now = some o := by simp only [Clerk.emit, sg]; exact po _
    exact ⟨em', K.eff (by omega) hcl ow hu (w.set_eq ..) ⟨rfl, rfl⟩ ow (seats_put t.shelf) ((rc.more (.refl _) (by omega)).seats _) (mm.trans em)
      (t.idle (by simp [hp]) cop ⟨rfl, rfl, rfl, by simp [em'], sg, rfl, rfl⟩) (fun i x _ _ _ => sp x ▸ .seats _) fun y => absurd y (by decide)⟩
  simp only [answer, if_neg (nl (by decide)), stg, stageOf, refill, Ind.flat_pure', x₃, p₂, if_true]
  rw [← ow] at hb
  have gp {y} (ey n nt ni) := give_plain (w := w) (broken := r.broken) (ow ▸ st1 y ey n nt) ni hb (by simp [p₁]) (by simp [p₁])
  by_cases f : r.fault.isSome
  · rw [gp (y := Client.stop _ .store) (by simp only [p₁, f, if_true]; rfl) nofun (by simp [Client.stop, Visits.rust_store, timed])
      (by simp [Client.stop, Visits.rust_store, inward]), if_pos f]
    simp only [ow]
    refine .pure ?_
    simp only [Phase.Next, true_or, if_true, reduceCtorEq, if_false]
    exact idle rfl (by simp [Client.stop, Visits.rust_store, ended]) (by simp [Client.stop, Visits.rust_store, passed, errV])
  have sd : Client.step (cfgV (completed cm.1)) ((a j.owner).seats true (3 * h + cl.shelf)).mem bz.pos
      (if r.fault.isSome then .failed .store else .bytes (a j.owner).dir : Ev) = if dn[j.cell.val]? = some (tick Z w.now.1) then
      (((a j.owner).seats true (3 * h + cl.shelf)).mem, .idle, .count 0)
      else (((a j.owner).seats true (3 * h + cl.shelf)).mem, .list (Client.plan (cfgV (completed cm.1)) 1 j.cell cl.began) (a j.owner).dir (L.writeTimes (Client.marked dn
        (cfgV (completed cm.1)).cells.length j.cell (Client.tick (cfgV (completed cm.1)) cl.began))), .list) := by
    simp only [p₁, f, Bool.false_eq_true, if_false, Client.step, Visits.Twin.toTimes_bytes hdn, Client.orStop, ← tk]; rfl
  rw [if_neg f]
  by_cases tr : dn[j.cell.val]? = some (tick Z w.now.1)
  · rw [if_pos tr] at sd
    rw [gp sd.symm nofun (by simp [Visits.rust_zero, timed]) (by simp [Visits.rust_zero, inward]), if_pos (by simp [bt, tr])]
    simp only [ow]
    refine .pure ?_
    simp only [Phase.Next, true_or, if_true, reduceCtorEq, if_false]
    exact idle rfl (by simp [Visits.rust_zero, ended]) (by simp [Visits.rust_zero, passed])
  · rw [if_neg tr] at sd
    rw [gp sd.symm nofun (by simp [Visits.rust_list, timed]) (by simp [Visits.rust_list, inward]), if_neg (by simp [bt, tr])]
    simp only [ow, Visits.rust_list, Clerk.plan, Clerk.emit, cop, counts, Bool.false_eq_true, false_and, if_false, if_true, Option.isNone_some]
    refine .pure ⟨?_, ?_⟩
    · rfl
    rw [if_pos (show Phase.marks.Next .list _ from .inr ⟨by decide, by decide, fun _ => ⟨by
      simp [Option.not_isSome_iff_eq_none.1 f, bt, tr, Phase.wants], rfl⟩⟩)]
    simp only [reduceCtorEq, if_false]
    refine K.eff (by omega) hcl ow hu (w.set_eq ..) ⟨rfl, rfl⟩ rfl (seats_put t.shelf) ((rc.more (.refl _) (by omega)).seats _) (mm.trans em)
      (t.on (by simp [hp]) cop ⟨ow.symm, cop.symm, rfl, rfl, rfl, rfl, rfl⟩ (by simp only [nh]; decide) ?_) (fun i x _ _ _ => sp x ▸ .seats _)
      fun y => absurd y (by decide)
    have no {p : Prop} {x y} (n : ¬ Within' .list x y := by decide) : Within' .list x y → p := fun y => absurd y n
    refine ⟨by simp [opOf, op], b.began, b.shelf, by simp [life, op], b.cell, b.shown, b.due, no, fun _ => ?_,
      fun _ => b.none (by rw [hp]; decide), nofun, no, no, nofun, fun _ => ?_⟩
    · simpa [put, Visits.landed] using ow ▸ b.mem (by rw [hp]; decide)
    · have tm : times (a j.owner).dir = dn := by simp [times, hdn]
      simp only [put, Function.update_self, Visits.landed, Visits.rust_list, ended, Bool.false_eq_true, if_false]
      refine ⟨_, rfl, x₂, rfl, fun _ => x₄ (by rw [hp]; decide), (a j.owner).dir, ⟨by rw [← tm]; rfl, Visits.rust_list.symm, rfl⟩, rc.dir.1, rc.dir.2.1, by rw [tm, tk]; exact tr, fun _ => ?_⟩
      simp [hp, Phase.reads]

end Sylvanite.Tok.Desk
