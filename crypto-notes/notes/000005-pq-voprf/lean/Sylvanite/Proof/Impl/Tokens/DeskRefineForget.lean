import Sylvanite.Proof.Impl.Tokens.DeskRefineKitForget
/-! Forgetting, and the start of a refill. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf rust_read rust_swap rust_store rust_zero)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

open _root_.Classical in
private theorem right_forget {s : Ideal Λ} {σ c' h r j c} (hj : s.jobs h = some j) (hc : s.clients j.owner = some c)
    (g : r.jitter ≤ 300) (tm : s.now.1 + r.jitter ≤ j.began + life j.op) {out p'}
    (p : j.phase = .bar ∧ out = .read 2 ∧ p' = .read ∨ j.phase = .read ∧ out = .swap 2 ∧ p' = .clear ∨
      j.phase = .clear ∧ out = .count 0 ∧ p' = .idle) :
    let b := bit Z.P c.2 j s.now.1 r.jitter
    Z.right (.go h r) ((s, σ), c') = pure (if r.fault = none ∧ j.phase.wants b then
      (some out, (s.effect Z.P Z.k h j c r.fault b p', σ), c') else (some (.fail .store), (s.effect Z.P Z.k h j c r.fault b .idle, σ), c')) := by
  have n : ¬ (j.phase = .idle ∨ 300 < r.jitter ∨ j.phase = .list ∧ ¬ Z.F.Admits s.now r) := by
    rcases p with p | p | p <;> simp [p.1, g]
  have m : ¬ (j.began + (if j.op = 1#u8 then 3600 else 300) < s.now.1 + r.jitter) := not_lt.2 tm
  simp only [Ctx.right, stack, ideal, hj, hc, Option.bind_some, Option.map_some, if_neg n, if_neg m]
  rcases p with ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩ <;> simp only [p, reduceCtorEq, or_false] <;>
    erw [Ind.flat_pure', map_pure] <;> split <;> rfl

/-- An object that forgets, in another phase. -/
private theorem tab_forget {e c lead u u' a a' h cl j z} (T : Tab' Z e c lead u a h cl j z) (o : j.op = 3#u8) (n : j.phase ≠ .idle)
    {cl' : Clerk} {p f} (ec : cl' = { cl with stage := stageOf p, last := cl'.last, todo := cl'.todo })
    (bz : p ≠ .idle → opOf p = some 3#u8 ∧ cl'.last = cl.began + 300 ∧ ∃ b, (a'.seats true (3 * h + cl.shelf)).busy = some b ∧
      b.began.val = cl.began ∧ cl'.todo = b.todo ∧ Doing Z e (cfgV (completed c)) cl.began a' { j with phase := p, fresh := f } z b) :
    Tab' Z e c lead u' a' h cl' { j with phase := p, fresh := f } z := by
  have o' : cl.op = 3#u8 := T.same.2.1 ▸ o
  have us : j.used = true := by
    by_contra x; exact n ((T.once (by rw [o']; decide)).2 (by simpa using x)).1
  have B := T.busy n
  rw [ec]
  refine ⟨T.same, rfl, T.shelf, ⟨fun x => absurd (o'.symm.trans x) (by decide), T.holds.2⟩, fun x => absurd (o'.symm.trans x) (by decide),
    fun x => ⟨(T.once x).1, fun y => by simp [us] at y⟩, fun x => ?_⟩
  obtain ⟨q, l, b, r⟩ := bz x
  have w {s t : Phase} (z : Phase.marks.ctorIdx ≤ s.ctorIdx) : ¬ Within' p s t := fun y => by
    have := z.trans y.1; revert this q; cases p <;> decide
  have ne {s} (z : Phase.marks.ctorIdx ≤ s.ctorIdx) : p ≠ s := fun y => w (t := s) z (by rw [y]; exact ⟨le_rfl, le_rfl⟩)
  exact ⟨o ▸ q, B.began, B.shelf, by simp [ne (s := .raise) (by decide), l, life, o], fun x => (x o).elim,
    fun x => absurd (o.symm.trans x) (by decide), fun x => absurd (o.symm.trans x) (by decide), fun x => (w (by decide) x).elim,
    fun x => (w (by decide) x).elim, fun x => (w (by decide) x).elim, fun x => (ne (by decide) x).elim, fun x => (w (by decide) x).elim,
    fun x => (w (by decide) x).elim, fun x => (ne (by decide) x).elim, fun _ => ⟨b, r.1, r.2.1, r.2.2.1, fun x => (w (by decide) x).elim, r.2.2.2⟩⟩

private theorem seats_put {a : Whole} {h s z} (hs : s < 3) (i) (n : i / 3 ≠ h) : put a.seats true (3 * h + s) z true i = a.seats true i := by
  simp [put, Function.update_of_ne (show i ≠ 3 * h + s by omega)]

/-- The read of the wallet. -/
private theorem one_read {a : Whole} {σ} {c : Bl S Z.X} {i ev fault now cf b} (hc : a.cfg = some cf) (hb : (a.seats true i).busy = some b)
    (r : Ind.Reads 300 σ.time cf.2 now) (p : b.pos = .forgetRead) (t : b.todo = .Read 2#u8) (v : (a.stock (i % 3)).version < 2 ^ 63) :
    Z.one (.step true i ev fault now) a σ c = pure (if fault.isSome then
      ([.Fail .Store], { a with seats := put a.seats true i ⟨(a.seats true i).mem, none⟩ }, σ) else
      ([.Swap 2#u8 (.new _) (.new _)], { a with seats := put a.seats true i ⟨(a.seats true i).mem, some { b with
        pos := .forgetSwap, todo := .Swap 2#u8 (.new _) (.new _), asked := now.val
        swap := some (a.stock (i % 3), ⟨(a.stock (i % 3)).version + 1, []⟩) }⟩ }, σ), c) := by
  rw [one_step hc hb r (by simp [Late, t, counts])]
  have m : min ((a.stock (i % 3)).version + 1) Client.top = (a.stock (i % 3)).version + 1 := min_eq_left (by unfold Client.top; omega)
  cases fault <;> simp only [t, Ind.perform, if_true, Ind.flat_pure', pure_bind, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
    if_false, filled, p, Ind.Notes.keep] <;> rw [flat_seated (by intro x; simp [Client.step, Client.stop])] <;>
    simp [Client.step, Client.stop, Visits.cut, Visits.landed, Client.Event.err, rust_store, rust_swap, timed, ended, asks, hollow, writes, m]

open _root_.Classical in
/-- The write of the empty wallet. -/
private theorem one_clear {a : Whole} {σ} {c : Bl S Z.X} {i ev fault now cf b old new} (hc : a.cfg = some cf) (hb : (a.seats true i).busy = some b)
    (r : Ind.Reads 300 σ.time cf.2 now) (p : b.pos = .forgetSwap) (t : b.todo = .Swap 2#u8 (.new _) (.new _)) (sw : b.swap = some (old, new)) :
    Z.one (.step true i ev fault now) a σ c =
      let a' := if old = a.stock (i % 3) ∧ fault ≠ some false then { a with stock := Function.update a.stock (i % 3) new } else a
      pure (([if fault = none ∧ old = a.stock (i % 3) then .Count 0#usize else .Fail .Store],
        { a' with seats := put a.seats true i ⟨(a.seats true i).mem, none⟩ }, σ), c) := by
  rw [one_step hc hb r (by simp [Late, t, counts])]
  simp only [t, Ind.perform, reduceCtorEq, if_false, sw, Ind.flat_pure', pure_bind, filled, p, Ind.Notes.keep]
  by_cases e : old = a.stock (i % 3) <;> rcases fault with _ | _ | _ <;>
    rw [flat_seated (by intro x; simp [e, Client.step, Client.stop, Client.orStop, Client.Event.toFlag])] <;>
    simp [e, Client.step, Client.stop, Client.orStop, Client.Event.toFlag, Visits.cut, Visits.landed, Client.Event.err, rust_store, rust_zero, timed, ended]

private theorem facts {e c lead u a h cl j z t jit} (T : Tab' Z e c lead u a h cl j z) (p : opOf j.phase = some 3#u8)
    (tm : t + jit ≤ j.began + life j.op) : j.phase ≠ .idle ∧ j.op = 3#u8 ∧ cl.op = 3#u8 ∧ cl.holds = false ∧ cl.last = cl.began + 300 ∧
      ¬ cl.last < t + lead + jit ∧ (3 * h + cl.shelf) % 3 = j.shelf ∧ ∃ b, (a.seats true (3 * h + cl.shelf)).busy = some b ∧
        b.began.val = cl.began ∧ cl.todo = b.todo ∧ Doing Z e (cfgV (completed c)) cl.began a j z b := by
  have n : j.phase ≠ .idle := fun x => by rw [x] at p; cases p
  have B := T.busy n
  have o : j.op = 3#u8 := Option.some.inj (B.op.symm.trans p)
  have o' : cl.op = 3#u8 := T.same.2.1 ▸ o
  have l : cl.last = cl.began + 300 := by
    rw [B.last, if_neg fun x => by rw [x] at p; cases p]; simp [life, o]
  obtain ⟨b, x₁, x₂, x₃, -, x₄⟩ := B.doing fun x => by rw [x] at p; cases p
  have := B.began.1; have := B.shelf; have := T.shelf
  refine ⟨n, o, o', T.holds.2 (.inl (by rw [o']; decide)), l, ?_, by omega, b, x₁, x₂, x₃, x₄⟩
  simp [life, o] at tm; omega

theorem goes_bar : Goes .bar := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc p g - tm
  obtain ⟨cl, hcl, ow, hu, ha, -, rc, me, T⟩ := K.job hj hc
  have nw : s.now = w.now := K.glob.now.1
  obtain ⟨n, o, o', hl, la, lt, sh, b, hb, bg, td, dn⟩ := facts T (by rw [p]; rfl) tm
  obtain ⟨rd, rs⟩ := K.read (lead := cm.2.lead) g
  dsimp only at *
  have st : cl.stage = .barring := by rw [T.stage, p]; rfl
  simp only [Doing, p, rust_read] at dn
  rw [Tied, right_forget hj hc g (nw ▸ tm) (.inl ⟨p, rfl, rfl⟩)]
  rw [← ow] at hu ha rc me T hb
  rw [left_go hcl hu (by simp [st, g])]
  simp only [answer, rd, if_neg lt, st, p, Phase.wants, Phase.swaps, bit, and_true, Bool.not_false, Bool.or_true]
  have mv {a' cl' p'} {w' : Hall Λ} (ew : w'.users = Function.update w.users cl.owner (if r.fault ≠ some false then { w.users cl.owner with bar := true } else w.users cl.owner) ∧
      w'.clerks = Function.update w.clerks h (some cl') ∧ w'.count = w.count ∧ w'.now = w.now ∧ w'.issued = w.issued ∧ w'.newest = w.newest)
      (ea : a' = { a cl.owner with seats := a'.seats }) (se : ∀ i, i / 3 ≠ h → a'.seats true i = (a cl.owner).seats true i)
      (ec : cl' = { cl with stage := stageOf p', last := cl'.last, todo := cl'.todo })
      (bz : p' = .idle ∨ p' = .read ∧ cl'.last = cl.last ∧ cl'.todo = cl.todo ∧ a' = a cl.owner) :
      Knit Z (N + cost (Λ := Λ) (.go h r)) (w', (Function.update a cl.owner a', σ), c) ((s.effect Z.P Z.k h j cm r.fault false p', σ', zs), c') := by
    refine K.local (cf := cm.1) (m' := cm.2) _ (Nat.le_add_right ..) hcl hu ew ⟨?_, rfl, rfl, rfl, rfl⟩ ⟨by split <;> rfl, by rw [ea]⟩ (by rw [ec]) se ?_ ?_
      (tab_forget T o n ec ?_) (fun x y => by simp [ow ▸ y]) (fun i x _ _ y => ?_) fun x => absurd x (by rcases bz with rfl | ⟨rfl, -⟩ <;> simp [Holding] <;> decide)
    · simp [Ideal.effect, Mem.write, p, ow]
    · rw [ea]; refine Records.seats ?_ _
      have := rc.more (.refl _) (Nat.le_add_right N (cost (Λ := Λ) (.go h r)))
      split; exacts [⟨this.dir, this.count, this.key, this.lease, this.version, this.tokens, this.few⟩, this]
    · rw [ea, me]; split <;> rfl
    · rintro x
      obtain ⟨rfl, x₁, x₂, rfl⟩ := bz.resolve_left x
      exact ⟨rfl, x₁.trans la, b, hb, bg, x₂.trans td, by simpa only [Doing, rust_read] using dn⟩
    · rw [ea]
      refine ⟨rfl, .inl ⟨rfl, by simp [p, Phase.writes]⟩, .inl ⟨rfl, rfl⟩, .inl ⟨by split <;> rfl, by simp [p, Phase.writes]⟩, ?_,
        .inl ⟨rfl, by simp [p, Phase.writes]⟩⟩
      by_cases e : r.fault = some false <;> simp [e, p, Phase.writes, Phase.swaps, y, ← ow]
  by_cases e : r.fault = none
  · simp only [e, if_true, Ind.flat_pure', map_pure]
    refine .pure ⟨by simp [Clerk.emit, td, dn.2.1, passed], ?_⟩
    have := mv (a' := a cl.owner) (cl' := { cl with stage := .pass }) (p' := .read)
      (w' := (w.store cl.owner { w.users cl.owner with bar := true }).set h { cl with stage := .pass })
      (by simp [e, Hall.set, Hall.store]) rfl (fun _ _ => rfl) rfl (.inr ⟨rfl, rfl, rfl, rfl⟩)
    simpa [e] using this
  · simp only [e, if_false]
    rw [give_plain (one_read ha hb rs dn.1 dn.2.1 ((rc.version _).trans_lt hN)) rfl hb (by simp [dn.1]) (by simp [dn.1]), map_pure]
    refine .pure ⟨by simp [Clerk.emit, Clerk.plan, hl, passed, errV], ?_⟩
    split <;> rename_i y <;> exact mv ⟨by simp [y, Hall.set, Hall.store], rfl, rfl, rfl, rfl, rfl⟩ rfl (seats_put T.shelf)
      (by simp [Clerk.emit, Clerk.plan, hl, passed, stageOf, T.same.2.2.2.2]) (.inl rfl)

theorem goes_read : Goes .read := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc p g - tm
  obtain ⟨cl, hcl, ow, hu, ha, -, rc, me, T⟩ := K.job hj hc
  have nw : s.now = w.now := K.glob.now.1
  obtain ⟨n, o, o', hl, la, lt, sh, b, hb, bg, td, dn⟩ := facts T (by rw [p]; rfl) tm
  obtain ⟨rd, rs⟩ := K.read (lead := cm.2.lead) g
  dsimp only at *
  have st : cl.stage = .pass := by rw [T.stage, p]; rfl
  simp only [Doing, p, rust_read] at dn
  rw [Tied, right_forget hj hc g (nw ▸ tm) (.inr (.inl ⟨p, rfl, rfl⟩))]
  rw [← ow] at hu ha rc me T hb
  rw [left_go hcl hu (by simp [st, g])]
  simp only [answer, rd, if_neg lt, st, p, Phase.wants, Phase.swaps, bit, and_true, Bool.not_false, Bool.or_true, td, dn.2.1, if_true]
  have mv {z cl' p'} (ec : cl' = { cl with stage := stageOf p', last := cl'.last, todo := cl'.todo })
      (bz : p' ≠ .idle → p' = .clear ∧ cl'.last = cl.began + 300 ∧ ∃ x, Seat.busy z = some x ∧ x.began = b.began ∧ cl'.todo = x.todo ∧
        x.pos = .forgetSwap ∧ x.todo = .Swap 2#u8 (.new _) (.new _) ∧
        x.swap = some ((a cl.owner).stock j.shelf, ⟨((a cl.owner).stock j.shelf).version + 1, []⟩)) :
      Knit Z (N + cost (Λ := Λ) (.go h r)) (w.set h cl', (Function.update a cl.owner
        { a cl.owner with seats := put (a cl.owner).seats true (3 * h + cl.shelf) z }, σ), c)
        ((s.effect Z.P Z.k h j cm r.fault false p', σ', zs), c') := by
    refine K.local (cf := cm.1) (m' := cm.2) (u' := w.users cl.owner) _ (Nat.le_add_right ..) hcl hu ⟨by simp [Hall.set], rfl, rfl, rfl, rfl, rfl⟩
      ⟨?_, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (by rw [ec]) (seats_put T.shelf) ((rc.more (.refl _) (Nat.le_add_right ..)).seats _) me
      (tab_forget T o n ec ?_) (fun x y => by simp [ow ▸ y]) (fun i x _ _ y => ?_) fun x => ?_
    · simp [Ideal.effect, Mem.write, p, ow]
    · rintro x
      obtain ⟨rfl, x₁, y, x₂, x₃, x₄, x₅, x₆, x₇⟩ := bz x
      refine ⟨rfl, x₁, y, by simpa [put] using x₂, x₃ ▸ bg, x₄, ?_⟩
      simp only [Doing, rust_swap]
      exact ⟨_, ⟨x₅, x₆, x₇⟩, by simp [Snap, p, Phase.reads]⟩
    · have : (fun r₁ => decide (x.fresh r₁ = true ∧ ¬((r.fault ≠ some false ∧ (j.phase.swaps = true → false = true)) ∧ x.owner = j.owner ∧
        j.phase.writes = some r₁ ∧ (r₁ = Rec.wallet → x.shelf = j.shelf)))) = x.fresh := by simp [p, Phase.writes]
      rw [this]; exact ⟨rfl, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    · by_cases e : p' = .idle
      · subst e; exact absurd x.1 (by dsimp only; decide)
      · obtain ⟨rfl, -⟩ := bz e; exact absurd x.1 (by dsimp only; decide)
  have v := (rc.version ((3 * h + cl.shelf) % 3)).trans_lt hN
  rcases e : r.fault with _ | y
  · rw [give_plain (one_read ha hb rs dn.1 dn.2.1 v) rfl hb (by simp [dn.1]) (by simp [dn.1]), map_pure, if_pos rfl]
    refine .pure ⟨by simp [Clerk.emit, Clerk.plan, o', passed], ?_⟩
    rw [← e]
    exact mv (by simp [Clerk.emit, Clerk.plan, o', passed, stageOf, T.same.2.2.2.2])
      fun _ => ⟨rfl, by simp [Clerk.plan, o', counts], _, rfl, rfl, rfl, rfl, rfl, by rw [sh]⟩
  · rw [give_plain (one_read ha hb rs dn.1 dn.2.1 v) rfl hb (by simp [dn.1]) (by simp [dn.1]), map_pure, if_neg nofun]
    refine .pure ⟨by simp [Clerk.emit, Clerk.plan, hl, passed, errV], ?_⟩
    rw [← e]
    exact mv (by simp [Clerk.emit, Clerk.plan, hl, passed, stageOf, T.same.2.2.2.2]) fun x => (x rfl).elim

theorem goes_clear : Goes .clear := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc p g - tm
  obtain ⟨cl, hcl, ow, hu, ha, -, rc, me, T⟩ := K.job hj hc
  have nw : s.now = w.now := K.glob.now.1
  obtain ⟨n, o, o', hl, la, lt, sh, b, hb, bg, td, dn⟩ := facts T (by rw [p]; rfl) tm
  obtain ⟨rd, rs⟩ := K.read (lead := cm.2.lead) g
  dsimp only at *
  have st : cl.stage = .pass := by rw [T.stage, p]; rfl
  simp only [Doing, p, rust_swap] at dn
  obtain ⟨old, ⟨d₁, d₂, d₃⟩, sn⟩ := dn
  rw [Tied, right_forget hj hc g (nw ▸ tm) (.inr (.inr ⟨p, rfl, rfl⟩))]
  rw [← ow] at hu ha rc me T hb sn
  rw [left_go hcl hu (by simp [st, g])]
  have fr : j.fresh .wallet = true ↔ old = (a cl.owner).stock j.shelf := by
    unfold Snap at sn; split at sn <;> rename_i y
    · simp [y, sn]
    · simp only [y, Bool.false_eq_true, false_iff]; rintro rfl; exact lt_irrefl _ sn
  simp only [answer, rd, if_neg lt, st, p, Phase.wants, Phase.swaps, bit, Bool.not_true, Bool.or_false, td, d₂, if_true]
  rw [give_plain (one_clear ha hb rs d₁ d₂ d₃) (by split <;> rfl) hb (by simp [d₁]) (by simp [d₁]), map_pure, sh]
  have mv {cl'} (ec : cl' = { cl with stage := .idle, last := cl'.last, todo := cl'.todo }) :
      Knit Z (N + cost (Λ := Λ) (.go h r)) (w.set h cl', (Function.update a cl.owner
        { (if old = (a cl.owner).stock j.shelf ∧ r.fault ≠ some false then { a cl.owner with
          stock := Function.update (a cl.owner).stock j.shelf ⟨old.version + 1, []⟩ } else a cl.owner) with
          seats := put (a cl.owner).seats true (3 * h + cl.shelf) ⟨((a cl.owner).seats true (3 * h + cl.shelf)).mem, none⟩ }, σ), c)
        ((s.effect Z.P Z.k h j cm r.fault (j.fresh .wallet) .idle, σ', zs), c') := by
    have rc' := rc.more (.refl _) (Nat.le_add_right N (cost (Λ := Λ) (.go h r)))
    refine K.local (cf := cm.1) (u' := w.users cl.owner) _ (Nat.le_add_right ..) hcl hu ⟨by simp [Hall.set], rfl, rfl, rfl, rfl, rfl⟩
      ⟨by rw [ow]; rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, by split <;> rfl⟩ (by rw [ec]) (seats_put T.shelf) (Records.seats ?_ _) ?_
      (tab_forget (p := .idle) T o n ec fun x => (x rfl).elim) (fun x y => by simp [ow ▸ y]) (fun i x _ _ y => ?_) fun x => absurd x.1 (by dsimp only; decide)
    · split
      swap; · exact rc'
      rename_i y
      refine ⟨rc'.dir, rc'.count, rc'.key, rc'.lease, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> by_cases e : i = j.shelf
      · have := rc.version j.shelf; simp [e, y.1, cost]; omega
      · simpa [e] using rc'.version i
      · simp [e]
      · simpa only [Function.update_of_ne e] using rc'.tokens i
      · simp [e]
      · simpa only [Function.update_of_ne e] using rc'.few i
    · simp only [p, Phase.swaps, forall_const, fr, and_comm (a := r.fault ≠ some false)]
      split
      swap; · exact me
      rw [me]
      simp only [Mem.write, p, Shelf.mem, Job.on, nw, Mem.mk.injEq, true_and, and_true]
      funext y i
      split <;> rename_i e
      · simp [e]
      · simp only [Function.update_of_ne e]
    · by_cases e : old = (a cl.owner).stock j.shelf ∧ r.fault ≠ some false
      · simp only [if_pos e]
        refine ⟨rfl, .inl ⟨rfl, by simp [p, Phase.writes]⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, by simp [p, Phase.writes]⟩,
          .inl ⟨rfl, by simp [p, Phase.writes]⟩, ?_⟩
        by_cases z : x.shelf = j.shelf
        · exact .inr ⟨by simp [p, Phase.writes, z, e.2, fr.2 e.1, y, ← ow], by simp [z, e.1]⟩
        · exact .inl ⟨Function.update_of_ne z .., by simp [z]⟩
      · simp only [if_neg e]
        have : ¬ (r.fault ≠ some false ∧ (j.phase.swaps = true → j.fresh .wallet = true)) := by
          simpa [p, Phase.swaps, fr, and_comm] using e
        simp only [this, false_and, not_false_eq_true, and_true, Bool.decide_eq_true]
        exact ⟨rfl, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  simp only [fr]
  split <;> refine .pure ⟨by simp [Clerk.emit, Clerk.plan, hl, passed, errV], ?_⟩ <;>
    exact mv (by simp [Clerk.emit, Clerk.plan, hl, passed, T.same.2.2.2.2])

private theorem seat_put {f : Bool → ℕ → Seat} {i m b} : (put f true i ⟨m, some b⟩ true i).busy = some b := by simp [put]

private theorem stage_idle {p} : stageOf p = .idle ↔ p = .idle := by cases p <;> simp [stageOf]

open _root_.Classical in
private theorem left_start {w : Hall Λ} {a σ c h field jit cl s} (hc : w.clerks h = some cl) (hu : (w.users cl.owner).cfg = some s) :
    let now := reading w.now.1 s.2 jit
    let x := ((bv field).headD 0).toNat
    let G := jit ≤ 300 ∧ Within Z.l Z.D w.now.1 ∧ (cl.stage = .idle ∨ cl.op = 0#u8) ∧ cl.dead = false
    let X := cl.started ∧ cl.op ≠ 0#u8 ∨ cl.op = 1#u8 ∧ ¬ (3600 ≤ now.val % Z.P ∧ now.val % Z.P < Z.P - 7200) ∨
      cl.op = 3#u8 ∧ ¬ (field.length = 1 ∧ x < 3)
    (¬ G → Z.left (.start h field jit) (w, (a, σ), c) = pure (none, w, (a, σ), c)) ∧
    (G → X → Z.left (.start h field jit) (w, (a, σ), c) = pure (some (.count 0), w, (a, σ), c)) ∧
    (G → ¬ X → cl.op = 1#u8 ∨ cl.op = 3#u8 → ∀ sh act a', sh = (if cl.op = 3#u8 then x else (now.val / Z.P + 1) % 3) →
      Z.one (.begin true (3 * h + sh) cl.op field cl.site.deref now) (a cl.owner) σ c = pure (([act], a', σ), c) →
      let c₁ := { cl with started := true, began := now.val, shelf := sh }.plan act false now.val
      let c₂ := if cl.op = 3#u8 then { c₁ with stage := .barring } else c₁
      Z.left (.start h field jit) (w, (a, σ), c) = pure (c₂.emit now,
        w.set h { c₂ with dead := (c₂.emit now).isNone }, (Function.update a cl.owner a', σ), c)) := by
  intro now x G X
  refine ⟨fun g => ?_, fun g y => ?_, fun g y o sh act a' e f => ?_⟩ <;>
    simp only [Ctx.left, stack, hall, hc, hu, Option.bind_some, Option.map_some]
  · rw [if_pos g]; rfl
  · rw [if_neg (not_not.2 g), if_pos y]; rfl
  · rw [if_neg (not_not.2 g), if_neg y]
    have : ∀ z, (if cl.op = 3#u8 then x else if cl.op = 1#u8 then (now.val / Z.P + 1) % 3 else z) = sh := fun z => by
      rw [e]; rcases o with o | o <;> simp [o]
    simp only [Ind.flat_bind, under_whole, under_send, pure_bind]
    erw [this, f]
    rfl

open _root_.Classical in
private theorem right_start {s : Ideal Λ} {σ c' h field jit j c} (hj : s.jobs h = some j) (hc : s.clients j.owner = some c) :
    let y := j.start Z.P c.1 field (s.now.1 + jit) (s.now.1 + c.2.lead + jit)
    Z.right (.start h field jit) ((s, σ), c') = pure (if jit ≤ 300 ∧ Within Z.l Z.D s.now.1 ∧ (j.phase = .idle ∨ j.op = 0#u8) then
      (some y.1, ({ s with jobs := Function.update s.jobs h (some y.2) }, σ), c') else (none, (s, σ), c')) := by
  simp only [Ctx.right, stack, ideal, hj, hc, Option.bind_some, Option.map_some]
  erw [Ind.flat_pure', map_pure]; split <;> rfl

/-- Starts of operations that serve once. -/
private theorem starting {op : U8} (no : op = 1#u8 ∨ op = 3#u8) : Starting op := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h field jit j hN K hj o
  obtain ⟨cm, hc⟩ : ∃ cm, s.clients j.owner = some cm := by
    rcases e : w.clerks h with _ | cl
    · exact absurd ((K.free h e).1.symm.trans hj) nofun
    obtain ⟨j', _, _, p, q, t⟩ := K.tab h cl e
    cases hj.symm.trans p
    exact ⟨_, t.same.1 ▸ (K.client _ _ _ q).2.2.2⟩
  obtain ⟨cl, hcl, ow, hu, ha, st, rc, me, T⟩ := K.job hj hc
  have nw : s.now = w.now := K.glob.now.1
  have o' : cl.op = op := T.same.2.1 ▸ o
  have n0 : op ≠ 0#u8 := by rcases no with rfl | rfl <;> decide
  have K' := K.more (Nat.le_add_right N (cost (Λ := Λ) (.start h field jit)))
  dsimp only at *
  rw [← ow] at hu ha rc me T
  obtain ⟨l₁, l₂, l₃⟩ := left_start (Z := Z) (a := a) (σ := σ) (c := c) (field := field) (jit := jit) hcl hu
  rw [Tied, right_start hj hc, nw]
  simp only [T.stage, stage_idle, T.same.2.2.2.2, and_true, o', n0, or_false] at l₁ l₂ l₃
  by_cases g : jit ≤ 300 ∧ Within Z.l Z.D w.now.1 ∧ j.phase = .idle
  swap
  · rw [l₁ g, if_neg fun z => g ⟨z.1, z.2.1, z.2.2.resolve_right (o ▸ n0)⟩]; exact .pure ⟨rfl, K'⟩
  rw [if_pos ⟨g.1, g.2.1, .inl g.2.2⟩]
  obtain ⟨rd, rs⟩ := K.read (lead := cm.2.lead) g.1
  obtain ⟨us, fresh⟩ := T.once (o' ▸ n0)
  dsimp only at rd rs
  have still : Knit Z (N + cost (Λ := Λ) (.start h field jit)) (w, (a, σ), c) (({ s with jobs := Function.update s.jobs h (some j) }, σ', zs), c') := by
    rwa [← hj, Function.update_eq_self]
  simp only [rd, ne_eq, n0, not_false_eq_true, and_true, ← us] at l₂ l₃
  rw [← nw]
  by_cases x : j.used = true ∨ op = 1#u8 ∧ ¬ (3600 ≤ (w.now.1 + cm.2.lead + jit) % Z.P ∧ (w.now.1 + cm.2.lead + jit) % Z.P < Z.P - 7200) ∨
    op = 3#u8 ∧ ¬ (field.length = 1 ∧ ((bv field).headD 0).toNat < 3)
  · rw [l₂ g x]
    have : j.start Z.P cm.1 field (s.now.1 + jit) (s.now.1 + cm.2.lead + jit) = (.count 0, j) := by
      unfold Job.start
      rw [nw, if_neg (o ▸ n0)]
      split; · rfl
      rcases x with x | ⟨rfl, x⟩ | ⟨rfl, x⟩
      · contradiction
      · rw [if_neg (by rw [o]; decide), if_pos x]
      · rw [if_pos o, if_neg x]
    rw [this]; exact .pure ⟨rfl, still⟩
  obtain ⟨x₁, x₂, x₃⟩ := not_or.1 x |>.imp id not_or.1
  obtain ⟨-, zo, em⟩ := fresh (by simpa using x₁)
  have sts : Starts Z.l (reading w.now.1 cm.2.lead jit) := by
    have := st.lead; have := g.2.1; unfold Within at this; unfold Starts; rw [rd]; omega
  have mv {z cl' j' sh} (hs : sh < 3) (ec : cl'.owner = cl.owner)
      (tab : Tab' Z (env Z (w, (a, σ), c)) cm.1 cm.2.lead (w.users cl.owner)
        { a cl.owner with seats := put (a cl.owner).seats true (3 * h + sh) z } h cl' j' (zs h)) (nh : ¬ Holding j') :
      Knit Z (N + cost (Λ := Λ) (.start h field jit)) (w.set h cl', (Function.update a cl.owner
        { a cl.owner with seats := put (a cl.owner).seats true (3 * h + sh) z }, σ), c)
        (({ s with jobs := Function.update s.jobs h (some j') }, σ', zs), c') :=
    K.local (cf := cm.1) (m' := cm.2) (u' := w.users cl.owner) (·.fresh) (Nat.le_add_right ..) hcl hu ⟨by simp [Hall.set], rfl, rfl, rfl, rfl, rfl⟩
      ⟨by rw [ow, ← hc, Function.update_eq_self], by simp, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ec (seats_put hs)
      ((rc.more (.refl _) (Nat.le_add_right ..)).seats _) me tab (fun _ _ => rfl)
      (fun _ _ _ _ _ => ⟨rfl, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩) fun y => (nh y).elim
  have hl := T.holds.2 (.inr (by simpa using x₁))
  have sa := T.same
  have bg : w.now.1 + cm.2.lead + jit = s.now.1 + jit + cm.2.lead ∧ s.now.1 + jit ≤ w.now.1 + 300 := by rw [nw]; omega
  replace l₃ := l₃ g x no
  unfold Job.start
  rw [if_neg (o ▸ n0), if_neg x₁]
  rcases no with rfl | rfl
  · have x₂ := not_not.1 (not_and.1 x₂ rfl)
    have sm : ((w.now.1 + cm.2.lead + jit) / Z.P + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
    rw [if_neg (by rw [o]; decide), if_neg (by rw [nw]; exact not_not.2 x₂)]
    have fl : (bytesV field.val).length = field.length := by simp [bytesV]
    have cl16 : cm.1.cells.length ≤ 16 := st.cells.1 ▸ st.ok.cells.1
    split <;> rename_i y
    · have e : (Client.start (cfgV (completed cm.1)) {} 1 (bytesV field.val) (bytesV cl.site.deref.val) (w.now.1 + cm.2.lead + jit) :
          Client.Next L Unit Unit Stock) = ({}, .dueRead (Client.plan (cfgV (completed cm.1)) 1 ((bv field).headD 0).toNat
            (w.now.1 + cm.2.lead + jit)), .read 0) := by
        unfold Client.start; rw [if_neg (by decide), if_neg (by decide), if_pos ⟨rfl, fl ▸ y.1, st.cells.1 ▸ y.2⟩]
      have r0 : rust (.read 0) = .Read 0#u8 := Visits.rust_of rfl
      have cv : (Fin.ofNat 16 ((bv field).headD 0).toNat).val = ((bv field).headD 0).toNat := Nat.mod_eq_of_lt (by omega)
      rw [l₃ _ (.Read 0#u8) { a cl.owner with seats := put (a cl.owner).seats true (3 * h + ((w.now.1 + cm.2.lead + jit) / Z.P + 1) % 3) ⟨{},
        some ⟨.dueRead (Client.plan (cfgV (completed cm.1)) 1 ((bv field).headD 0).toNat (w.now.1 + cm.2.lead + jit)), .Read 0#u8, none,
          reading w.now.1 cm.2.lead jit, w.now.1 + cm.2.lead + jit, false, []⟩⟩ } (if_neg (by decide)).symm (by
        rw [one_begin ha rs sts, em _ sm, rd]
        erw [e]
        rw [flat_seated (by intro _ z; cases z)]
        simp only [Visits.cut, Visits.landed, rd, r0, timed, ended, hollow, writes, Bool.false_eq_true, and_false, if_false])]
      rw [if_neg (by decide)]
      refine .pure ⟨by simp [Clerk.emit, Clerk.plan, passed], ?_⟩
      refine mv sm rfl ⟨⟨sa.1, o, sa.2.2.1, by simp [Clerk.plan], rfl⟩, rfl, sm, ⟨fun _ _ => ?_, fun _ => hl⟩, nofun,
        fun _ => ⟨rfl, nofun⟩, fun _ => ?_⟩ fun z => absurd z.1 (by dsimp only; decide)
      · exact iff_of_false (by simp [Clerk.plan, hl]) fun z => absurd z.1 (by dsimp only; decide)
      refine ⟨congrArg _ o.symm, bg, by rw [nw]; rfl, by simp [Clerk.plan, counts, life, o], fun _ => cv.trans_lt y.2,
        fun z => absurd (o.symm.trans z) (by decide), fun _ => ⟨x₂.1, x₂.2, by rw [nw]; rfl⟩, fun z => absurd z (by dsimp only; decide),
        fun _ => by simp [Clerk.plan, put], fun _ => zo, nofun, fun z => absurd z.1 (by dsimp only; decide),
        fun z => absurd z (by dsimp only; decide), nofun, fun _ => ⟨_, seat_put, rd, rfl,
        fun _ => ⟨rfl, rfl⟩, ?_⟩⟩
      simp only [Doing, cv, r0]; exact ⟨rfl, trivial, rfl⟩
    · have e : (Client.start (cfgV (completed cm.1)) {} 1 (bytesV field.val) (bytesV cl.site.deref.val) (w.now.1 + cm.2.lead + jit) :
          Client.Next L Unit Unit Stock) = Client.stop {} .malformed := by
        unfold Client.start; rw [if_neg (by decide), if_neg (by decide), if_neg fun z => y ⟨fl ▸ z.2.1, st.cells.1 ▸ z.2.2⟩]
      have r0 : rust (.fail .malformed) = .Fail .Malformed := Visits.rust_fail .Malformed
      rw [l₃ _ (.Fail .Malformed) { a cl.owner with
        seats := put (a cl.owner).seats true (3 * h + ((w.now.1 + cm.2.lead + jit) / Z.P + 1) % 3) ⟨{}, none⟩ } (if_neg (by decide)).symm (by
        rw [one_begin ha rs sts, em _ sm, rd]
        erw [e]
        rw [flat_seated (by intro _ z; cases z)]
        simp only [Visits.cut, Visits.landed, Client.stop, r0, timed, ended, Bool.false_eq_true, and_false, if_false, if_true])]
      rw [if_neg (by decide)]
      refine .pure ⟨by simp [Clerk.emit, Clerk.plan, passed, hl, errV], ?_⟩
      exact mv sm rfl ⟨⟨sa.1, o, sa.2.2.1, by simp [Clerk.plan], by simp [Clerk.emit, Clerk.plan, passed, hl]⟩,
        by simp [Clerk.plan, hl, g.2.2, stageOf], sm, ⟨fun _ z => (z g.2.2).elim, fun _ => hl⟩, nofun,
        fun _ => ⟨rfl, nofun⟩, fun z => (z g.2.2).elim⟩ fun z => absurd (g.2.2 ▸ z.1) (by decide)
  · have x₃ := not_not.1 (not_and.1 x₃ rfl)
    rw [if_pos o, if_pos x₃, l₃ _ (.Read 2#u8) { a cl.owner with seats := put (a cl.owner).seats true (3 * h + ((bv field).headD 0).toNat) ⟨{},
        some ⟨.forgetRead, .Read 2#u8, none, reading w.now.1 cm.2.lead jit, w.now.1 + cm.2.lead + jit, false, []⟩⟩ } (if_pos rfl).symm (by
      rw [one_begin ha rs sts, em _ x₃.2, flat_seated (by simp [Client.start])]
      simp [Client.start, Visits.cut, Visits.landed, rust_read, timed, rd, ended, hollow, writes]), if_pos rfl]
    refine .pure ⟨rfl, ?_⟩
    refine mv x₃.2 rfl ⟨⟨sa.1, o, sa.2.2.1, by simp [Clerk.plan], rfl⟩, rfl, x₃.2, ⟨nofun, fun _ => hl⟩, nofun,
      fun _ => ⟨rfl, nofun⟩, fun _ => ?_⟩ fun z => absurd z.1 (by dsimp only; decide)
    refine ⟨congrArg _ o.symm, bg, rfl, by simp [Clerk.plan, counts, life, o], fun z => (z o).elim,
      fun z => absurd (o.symm.trans z) (by decide), fun z => absurd (o.symm.trans z) (by decide), fun z => absurd z (by dsimp only; decide),
      fun z => absurd z (by dsimp only; decide), fun z => absurd z (by dsimp only; decide), nofun, fun z => absurd z.1 (by dsimp only; decide),
      fun z => absurd z (by dsimp only; decide), nofun, fun _ => ⟨_, seat_put, rd, rfl,
      fun z => absurd z (by dsimp only; decide), ?_⟩⟩
    simp only [Doing, rust_read]; exact ⟨trivial, trivial, rfl⟩

theorem starting_1 : Starting 1#u8 := starting (.inl rfl)
theorem starting_3 : Starting 3#u8 := starting (.inr rfl)

end Sylvanite.Tok.Desk
