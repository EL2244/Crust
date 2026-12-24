import Sylvanite.Proof.Impl.Tokens.DeskRefineKitPost
/-! The steps of a refill from the reply to the write of the wallet. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

theorem rust_three : rust (.read 3) = .Read 3#u8 := Visits.rust_of rfl

section
variable {N w a σ c s σ' zs c'} (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) {h j cm cl} (hj : s.jobs h = some j)
  (hc : s.clients j.owner = some cm) (hl : w.clerks h = some cl) (ph : Within' j.phase .post .add)
include K hj hc hl ph

theorem late_facts : cl.owner = j.owner ∧ j.op = 1#u8 ∧ cl.op = 1#u8 ∧ cl.holds = true ∧ cl.dead = false ∧ cl.last = cl.began + 3600 ∧
    cl.stage = stageOf j.phase ∧ opOf j.phase = some 1#u8 ∧ (3 * h + cl.shelf) % 3 = j.shelf ∧
    Busy' Z (env Z (w, (a, σ), c)) cm.1 cm.2.lead (w.users j.owner) (a j.owner) h cl j (zs h) := by
  obtain ⟨cl₀, e₀, ow, hu, ha, set, rc, mm, t⟩ := K.job hj hc
  cases hl.symm.trans e₀
  have ni : j.phase ≠ .idle := by intro e; rw [e] at ph; revert ph; decide
  have bz := t.busy ni
  have o : opOf j.phase = some 1#u8 := by
    generalize j.phase = p at ph
    cases p <;> first | rfl | (exfalso; revert ph; decide)
  have op : j.op = 1#u8 := Option.some.inj (bz.op.symm.trans o)
  have n1 : cl.op = 1#u8 := t.same.2.1 ▸ op
  have := t.shelf
  refine ⟨ow, op, n1, (t.holds.1 n1 ni).2 ⟨le_trans (by decide) ph.1, ph.2.trans (by decide)⟩, t.same.2.2.2.2, ?_, t.stage, o,
    by rw [← bz.shelf]; omega, bz⟩
  rw [bz.last, if_neg, op]; · rfl
  intro e; rw [e] at ph; revert ph; decide

/-- The session is to be taken off the count. -/
theorem to_tally (lv : Live w.now.1 j) {ev fault₀ now y mem st b b₁ fault bt broken}
    (hb : ((a j.owner).seats true (3 * h + cl.shelf)).busy = some b) (n₁ : ∀ p o y, b.pos ≠ .list p o y) (n₂ : ∀ p k, b.pos ≠ .keySwap p k)
    (e : Z.one (.step true (3 * h + cl.shelf) ev fault₀ now) (a j.owner) σ c = flat (core Z.X false Z.r)
      (seated Z.X.one { a j.owner with stock := st } true (3 * h + cl.shelf) b₁ now σ (Client.refund mem cl.began y)) c)
    (d : b₁.drawn = true) (bg : b₁.began.val = cl.began) (m : Mild y)
    (hw : if j.phase = .add ∧ fault ≠ some false ∧ bt = true then (∀ i, i ≠ j.shelf → st i = (a j.owner).stock i) ∧
        ((a j.owner).stock j.shelf).version < (st j.shelf).version ∧
        Records Z (env Z (w, (a, σ), c)) (N + 18) cm.1 cm.2.lead (w.users j.owner) { a j.owner with stock := st } ∧
        cm.2.write Z.P j w.now.1 (Z.k.outputs * (cfgV (completed cm.1)).count) =
          (w.users j.owner).mem Z.P { a j.owner with stock := st } w.newest w.now.1 (cm.1, cm.2.lead)
      else st = (a j.owner).stock) :
    ∃ x' : Left Z.X Λ, flat Z.under (give Z.P w h cl ev fault₀ broken now) ((a, σ), c) = pure ((some (.read 3), x'.1), x'.2) ∧
      Knit Z (N + 18) x' ((s.effect Z.P Z.k h j cm fault bt .tally, σ', Function.update zs h { zs h with result := outOf y }), c') := by
  obtain ⟨ow, op, n1, hh, dd, -⟩ := late_facts K hj hc hl ph
  have cu : Visits.cut b₁ now (Client.refund mem cl.began y) = Client.refund mem cl.began y := by
    simp [Visits.cut, Client.refund, rust_three, timed]
  rw [flat_seated (fun _ z => by cases z), cu] at e
  rw [← ow] at e hb
  refine ⟨(_, _), give_plain e (by simp [Client.refund, rust_three, inward]) hb n₁ n₂ |>.trans ?_,
    K.onward hj hc hl ph lv (st := st) (seat := Visits.landed b₁ now (Client.refund mem cl.began y))
      (cl' := { cl with todo := .Read 3#u8, stage := .pass, last := cl.began + 3600 }) (by decide) (ph.2.trans_lt (by decide))
      ⟨rfl, rfl, K.glob.core.1, K.glob.core.2.1⟩ rfl ⟨rfl, rfl⟩ hw nofun fun _ => ?_⟩
  · simp [Client.refund, rust_three, Clerk.plan, Clerk.emit, passed, counts, n1, dd, ow]
  · simp only [Visits.landed, Client.refund, rust_three, ended, Bool.false_eq_true, if_false]
    exact ⟨_, rfl, bg, rfl, y, m, rfl, ⟨rfl, rust_three.symm, rfl⟩, d⟩
end

theorem nx {p p' : Phase} (ph : Within' p .post .add) (lt : p.ctorIdx < p'.ctorIdx) {g : Prop}
    (x : p' = .barred ∨ p' = .add → g ∧ p'.ctorIdx = p.ctorIdx + 1) : p.Next p' g :=
  .inr ⟨lt, fun _ => lt_of_lt_of_le (by decide) ph.1, fun y => x (y.resolve_left fun z => absurd (ph.1.trans z.1) (by decide))⟩

theorem nx_tally {p} (ph : Within' p .post .add) (g) : p.Next .tally g := nx ph (ph.2.trans_lt (by decide)) nofun
theorem nx_release {p} (ph : Within' p .post .add) (g) : p.Next .release g := nx ph (ph.2.trans_lt (by decide)) nofun

theorem mild_store : Mild (.fail .store) := ⟨.Store, rfl⟩

/-- The common start. -/
theorem left_late {N w a σ c s σ' zs c'} (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) {h j cm} (hj : s.jobs h = some j)
    (hc : s.clients j.owner = some cm) (ph : Within' j.phase .post .add) {r : Reply} (g : r.jitter ≤ 300)
    (tm : w.now.1 + r.jitter ≤ j.began + life j.op) : ∃ cl, w.clerks h = some cl ∧ Live w.now.1 j ∧
      ¬ cl.last < (reading w.now.1 cm.2.lead r.jitter).val ∧ ∃ bt, bt = bit Z.P cm.2 j s.now.1 r.jitter ∧
      (Lf Z.H (fun o o' => o.1.1 = some o'.1.1 ∧ j.phase.Next o'.1.2.1 (r.fault = none ∧ j.phase.wants bt) ∧
          Knit Z (N + 18) (o.1.2, o.2) ((s.effect Z.P Z.k h j cm r.fault bt o'.1.2.1, o'.1.2.2.2, Function.update zs h o'.1.2.2.1), o'.2))
        (flat Z.under (answer Z.P w h cl cm.1 r (reading w.now.1 cm.2.lead r.jitter)) ((a, σ), c))
        (flat (core Z.X false Z.r) (refill (M := rom Q R) (Leak := Leak) Z.k Z.short cm.1 j.cell j.began (s.now.1 + r.jitter) r bt (zs h) σ' j.phase) c') →
      Tied Z (.go h r) N (w, (a, σ), c) ((s, σ', zs), c')) := by
  obtain ⟨cl, hl, ow, hu, -⟩ := K.job hj hc
  obtain ⟨-, op, -, -, -, la, st, o, -, bz⟩ := late_facts K hj hc hl ph
  have hu : (w.users cl.owner).cfg = some (cm.1, cm.2.lead) := by rw [ow]; exact hu
  have n : j.phase ≠ .list ∧ j.phase ≠ .mark := by
    constructor <;> intro e <;> rw [e] at ph <;> revert ph <;> decide
  refine ⟨cl, hl, (Nat.le_add_right ..).trans tm, ?_, _, rfl, fun x => ?_⟩
  swap
  · rw [Tied, left_go (s := (cm.1, cm.2.lead)) hl hu ?_, right_refill hj hc o op g (fun e => (n.1 e).elim) (K.glob.now.1 ▸ tm)]
    swap
    · have : stageOf j.phase ≠ .idle ∧ stageOf j.phase ≠ .list := by
        generalize j.phase = p at ph
        cases p <;> first | (exfalso; revert ph; decide) | decide
      rw [st]; rintro (x | x | x); exacts [this.1 x, g.not_gt x, this.2 x.1]
    refine .map (x.mono fun o o' y => ⟨y.1, ?_⟩)
    dsimp only
    rw [if_neg n.1, if_pos (by simpa only [n.1, n.2, or_false, false_implies, and_true] using y.2.1)]
    exact y.2.2
  have e : (reading w.now.1 cm.2.lead r.jitter).val = w.now.1 + cm.2.lead + r.jitter := (K.read g).1
  have := bz.began.1
  simp only [life, op, if_true] at tm; omega

theorem goes_shelf : Goes .shelf := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc hp g - tm
  have ph : Within' j.phase .post .add := by rw [hp]; decide
  obtain ⟨cl, hl, lv, nl, bt, -, e⟩ := left_late K hj hc ph g tm
  obtain ⟨ow, op, n1, hh, dd, la, st, o, sh, bz⟩ := late_facts K hj hc hl ph
  obtain ⟨-, -, -, -, ha, set, rc, -⟩ := K.job hj hc
  obtain ⟨b, hb, bg, td, -, d⟩ := bz.doing (by rw [hp]; nofun)
  simp only [Doing, hp, Visits.rust_read, writes] at d
  obtain ⟨k, hk, ⟨p₁, p₂, p₃⟩, dr⟩ := d
  have one := fun ev f => one_step (Z := Z) (c := c) (ev := ev) (fault := f) ha hb (K.read g).2 (by simp [Late, p₂, counts])
  refine e ?_
  simp only [p₂, Ind.perform, if_true, Ind.flat_pure', pure_bind, filled, p₁, Ind.Notes.keep, sh] at one
  rcases hf : r.fault with _ | f <;>
    simp only [answer, if_neg nl, st, hp, stageOf, td, p₂, refill, if_true, hf, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false]
  · have v : ((a j.owner).stock j.shelf).version < Client.top := (rc.version _).trans_lt (by unfold Client.top; omega)
    have e₁ := one r.ev none
    simp only [Option.isSome_none, Bool.false_eq_true, if_false, Visits.step_add v] at e₁
    rw [flat_seated (fun _ z => by cases z)] at e₁
    simp only [Visits.cut, Visits.rust_swap, timed, show ¬ (2#u8 = 3#u8) by decide, false_and, decide_false, Bool.false_eq_true, and_false, if_false] at e₁
    rw [← ow] at e₁ hb
    rw [give_plain e₁ rfl hb (by simp [p₁]) (by simp [p₁])]
    refine .pure ⟨by simp [Clerk.plan, Clerk.emit, n1], nx (p' := .barred) (by decide) (by decide) fun _ => ⟨⟨trivial, by simp [Phase.wants, Phase.swaps]⟩, rfl⟩, ?_⟩
    have := K.onward hj hc hl ph lv (st := (a j.owner).stock) (p' := .barred) (fault := none) (b := bt) (z' := zs h)
      (cl' := { cl with todo := .Swap 2#u8 (.new _) (.new _), stage := .barred, last := cl.began + 3600 }) (by decide) (by rw [hp]; decide)
      ⟨rfl, rfl, K.glob.core.1, K.glob.core.2.1⟩ rfl ⟨rfl, rfl⟩ (by simp [hp]) nofun fun _ =>
        ⟨{ b with pos := _, todo := _, swap := _, asked := (reading w.now.1 cm.2.lead r.jitter).val, drawn := b.drawn || asks b.todo },
          (rfl : Seat.busy ⟨((a j.owner).seats true (3 * h + cl.shelf)).mem, _⟩ = _), bg, rfl, k, hk, (a j.owner).stock j.shelf,
          ⟨rfl, (Visits.rust_swap ..).symm, rfl⟩, by simp [dr], by simp [Snap, hp, Phase.reads]⟩
    simpa [Clerk.plan, Clerk.emit, n1, counts, dd, ow, Visits.landed, Visits.rust_swap, ended, hollow,
      writes, Visits.added, set.kind, p₂] using this
  · obtain ⟨x', e₁, k₁⟩ := to_tally K hj hc hl ph lv (fault := some f) (bt := bt) (broken := r.broken)
      hb (by simp [p₁]) (by simp [p₁]) (one r.ev (some f)) (by simp [dr]) bg mild_store (by simp [hp])
    rw [e₁]
    exact .pure ⟨rfl, nx_tally (by decide) _, k₁⟩

theorem goes_barred : Goes .barred := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc hp g - tm
  have ph : Within' j.phase .post .add := by rw [hp]; decide
  obtain ⟨cl, hl, lv, nl, bt, hbt, e⟩ := left_late K hj hc ph g tm
  obtain ⟨ow, op, n1, hh, dd, la, st, o, sh, bz⟩ := late_facts K hj hc hl ph
  obtain ⟨-, -, -, -, ha, set, rc, -⟩ := K.job hj hc
  obtain ⟨b, hb, bg, td, -, d⟩ := bz.doing (by rw [hp]; nofun)
  have d' := d
  simp only [Doing, hp, Visits.rust_swap, writes] at d
  obtain ⟨k, hk, old, ⟨p₁, p₂, p₃⟩, dr, sn⟩ := d
  have one := one_step (Z := Z) (c := c) (ev := failed) (fault := some false) ha hb (K.read g).2 (by simp [Late, p₂, counts])
  have br : bt = (w.users cl.owner).bar := by
    rw [hbt, bit, hp, ow]; dsimp only; rw [bz.bar (by rw [hp]; decide) lv, Bool.not_not]
  refine e ?_
  simp only [p₂, Ind.perform, reduceCtorEq, p₃, ne_eq, not_true, and_false, if_false, Option.isSome_some, if_true, Ind.flat_pure', pure_bind, filled, p₁,
    Ind.Notes.keep, sh] at one
  simp only [answer, if_neg nl, st, hp, stageOf, refill, ← br]
  by_cases y : r.fault = none ∧ bt = false
  · rw [if_pos y, if_neg (by simp [y])]
    refine .pure ⟨by simp [Clerk.emit, td, p₂, passed], nx (p' := .add) (by decide) (by decide) fun _ => ⟨⟨y.1, by simp [Phase.wants, y.2]⟩, rfl⟩, ?_⟩
    have := K.onward hj hc hl ph lv (st := (a j.owner).stock) (p' := .add) (fault := r.fault) (b := bt) (z' := zs h)
      (seat := (a j.owner).seats true (3 * h + cl.shelf)) (cl' := { cl with stage := .pass }) (by decide) (by rw [hp]; decide)
      ⟨rfl, rfl, K.glob.core.1, K.glob.core.2.1⟩ (by rw [← la]; rfl) ⟨rfl, rfl⟩ (by simp [hp]) nofun fun _ =>
        ⟨b, hb, bg, td, k, hk, old, ⟨p₁, p₂.trans (Visits.rust_swap ..).symm, p₃⟩, dr, by simpa [hp, Phase.reads] using sn⟩
    simpa only [put, Function.update_eq_self] using this
  · rw [if_neg y, if_pos (by rcases hf : r.fault <;> simp_all)]
    obtain ⟨x', e₁, k₁⟩ := to_tally K hj hc hl ph lv (fault := r.fault) (bt := bt) (broken := r.broken)
      hb (by simp [p₁]) (by simp [p₁]) one (by simp [dr]) bg mild_store (by simp [hp])
    rw [e₁]
    exact .pure ⟨rfl, nx_tally (by decide) _, k₁⟩

/-- The wallet of the next period with a new batch. -/
theorem fill_ok {e N c} {lead : Fin 3001} {u a nw} (set : Settings Z c lead) (rc : Records Z e N c lead u a) {n} {j : Job} {k : Entry} {key url}
    (er : era Z.P e.t = n / Z.P) (nb : n < 2 ^ 63) (sh : j.shelf = (n / Z.P + 1) % 3) (ce : j.cell.val < c.cells.length)
    (is : e.issued (n / Z.P + 1) = some k.key) (hp : j.phase = .add) :
    let c' := cfgV (completed c)
    let p : Client.Plan := { Client.plan c' 1 j.cell n with key, url }
    let a' : Whole := { a with
      stock := Function.update a.stock j.shelf (Visits.added Z.k (a.stock j.shelf) p (.replicate (Visits.batch c') (Visits.blank c' p k))) }
    Records Z e (N + 18) c lead u a' ∧ (u.mem Z.P a nw e.t (c, lead)).write Z.P j e.t (Z.k.outputs * c'.count) = u.mem Z.P a' nw e.t (c, lead) := by
  intro c' p a'
  have day := Z.day
  have tl : p.till = (n / Z.P + 1 + 1) * Z.P := by
    have := Nat.div_add_mod' n Z.P
    have := set.period.2
    change min (n - n % c'.period + 2 * c'.period) Client.top = _
    rw [set.period.1, min_eq_left (by unfold Client.top; omega), add_mul, add_mul]; omega
  have hd : (heads c)[j.cell.val]? = some (p.digest, p.ext) := by
    have : j.cell.val < c'.cells.length := set.cells.1 ▸ ce
    simp only [heads, p, Client.plan, List.getElem?_map, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem this]; rfl
  have bb : Visits.batch c' ≤ 31 := (Visits.batch_bound set.ok).2
  have pb : pileOf (Visits.blank c' p k) = ((p.digest, p.ext), p.till) := rfl
  have tk := rc.tokens j.shelf
  have ot : ∀ x ∈ Client.others Z.k.value p (a.stock j.shelf).held, x ∈ (a.stock j.shelf).held ∧ x.ends = p.till ∧
      (pileOf x).1 ≠ (p.digest, p.ext) := fun x hx => by
    simp only [Client.others, List.mem_filter, decide_eq_true_eq, Visits.fit_iff, Client.Plan.Live] at hx
    obtain ⟨-, -, m, e₁, e₂, e₃, -⟩ := tk x hx.1
    have : n / Z.P < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (e₁ ▸ hx.2.1.2)
    have : x.ends = p.till := by rw [e₁, tl]; congr 1; omega
    exact ⟨hx.1, this, hx.2.2.resolve_left (by omega)⟩
  have ad : Client.add (Client.others Z.k.value p (a.stock j.shelf).held) (.replicate (Visits.batch c') (Visits.blank c' p k)) =
      Client.others Z.k.value p (a.stock j.shelf).held ++ .replicate (Visits.batch c') (Visits.blank c' p k) := by
    have := Visits.length_le_heads (l := Client.others Z.k.value p (a.stock j.shelf).held) (H := heads c) (B := 31)
      (fun x hx => (tk x (ot x hx).1).2.1) fun y _ => by
        rw [← List.countP_eq_length_filter]
        refine le_trans (List.countP_mono_left fun x hx z => ?_) ((List.Sublist.countP_le List.filter_sublist).trans (rc.few j.shelf (y, p.till)))
        exact decide_eq_true (Prod.ext (of_decide_eq_true z) (ot x hx).2.1)
    have l : (heads c).length ≤ 16 := by simpa [heads] using set.ok.cells.1
    rw [Client.add, Client.maxHeld, Nat.sub_eq_zero_of_le (by simp only [List.length_append, List.length_replicate]; omega), List.drop_zero]
  have cnt (y) : (a'.stock j.shelf).held.countP (pileOf · = y) = if y = ((p.digest, p.ext), p.till) then Visits.batch c' else
      (Client.others Z.k.value p (a.stock j.shelf).held).countP (pileOf · = y) := by
    simp only [a', Function.update_self, Visits.added, ad, List.countP_append, List.countP_replicate, pb, decide_eq_true_eq]
    split <;> rename_i z
    · rw [if_pos z.symm, List.countP_eq_zero.2, zero_add]
      intro x hx v; exact (ot x hx).2.2 (congrArg Prod.fst ((of_decide_eq_true v).trans z.symm))
    · rw [if_neg (Ne.symm z), add_zero]
  refine ⟨⟨rc.dir, rc.count, rc.key, rc.lease, fun s => ?_, fun s x hx => ?_, fun s y => ?_⟩, ?_⟩
  · have := rc.version s
    by_cases z : s = j.shelf
    · subst z; simp only [a', Function.update_self, Visits.added]; omega
    · simp only [a', Function.update_of_ne z]; omega
  · by_cases z : s = j.shelf
    swap; · exact rc.tokens s x (by simpa only [a', Function.update_of_ne z] using hx)
    subst z
    simp only [a', Function.update_self, Visits.added, ad, List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨-, rfl⟩
    · exact tk x (ot x hx).1
    · exact ⟨congrArg (·.value) set.kind, List.mem_of_getElem? hd, _, tl, sh.symm, by omega, _, is, rfl⟩
  · by_cases z : s = j.shelf
    swap; · simpa only [a', Function.update_of_ne z] using rc.few s y
    rw [z, cnt]; split
    exacts [bb, (List.Sublist.countP_le List.filter_sublist).trans (rc.few _ y)]
  simp only [Mem.write, hp, Shelf.mem, Mem.mk.injEq, true_and, and_true, a']
  funext b i
  cases b
  · simp only [Bool.false_eq_true, false_and, if_false, Bool.toNat_false, add_zero]
    rw [Function.update_of_ne (by omega)]
  simp only [true_and, Bool.toNat_true, er, ← sh, ← tl]
  by_cases z : i = j.cell
  · have := cnt ((p.digest, p.ext), p.till)
    simp only [if_true, a'] at this
    simp only [z, if_true, hd, Option.map_some, Option.some.injEq, this]
    rw [Visits.batch, set.kind]
  rw [if_neg z]
  refine congrArg _ ?_
  rcases v : (heads c)[i.val]? with _ | y
  · simp
  have ne : y ≠ (p.digest, p.ext) := by
    rintro rfl
    exact z (Fin.ext ((List.getElem?_inj (List.getElem?_eq_some_iff.1 v).1 set.heads).1 (v.trans hd.symm)))
  have := cnt (y, p.till)
  rw [if_neg (by simp [ne])] at this
  simp only [a'] at this
  simp only [Option.map_some, Option.some.injEq, this, Client.others, List.countP_filter]
  refine List.countP_congr fun x hx => ?_
  simp only [decide_eq_true_eq, Bool.and_eq_true, Visits.fit_iff, Client.Plan.Live]
  refine ⟨fun q => ⟨q, ⟨(tk x hx).1, ?_⟩, .inr fun v => ne ((congrArg Prod.fst q).symm.trans v)⟩, And.left⟩
  have : x.ends = p.till := congrArg Prod.snd q
  have := Nat.lt_div_mul_add (a := n) (b := Z.P) (by omega)
  change n < _
  rw [‹x.ends = _›, tl, add_mul, add_mul]; omega

theorem step_added {c : Client.Config L} {m p got} (f : Option Bool) (b : Bool) :
    (Client.step c m (.addSwap p got) (if f.isSome then .failed .store else .flag (decide (b = true))) : Client.Next L Unit Unit Stock) =
      Client.refund m p.now (if f.isSome ∨ ¬ b then .fail .store else .count got.length) := by
  rcases f <;> cases b <;> rfl

theorem ite_stock (p : Prop) [Decidable p] (a : Whole) (x) :
    (if p then { a with stock := x } else a) = { a with stock := if p then x else a.stock } := by split <;> rfl

theorem goes_add : Goes .add := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc hp g - tm
  have ph : Within' j.phase .post .add := by rw [hp]; decide
  obtain ⟨cl, hl, lv, nl, bt, hbt, e⟩ := left_late K hj hc ph g tm
  obtain ⟨ow, op, n1, hh, dd, la, st, o, sh, bz⟩ := late_facts K hj hc hl ph
  obtain ⟨-, -, -, -, ha, set, rc, mm, -⟩ := K.job hj hc
  obtain ⟨b, hb, bg, td, -, d⟩ := bz.doing (by rw [hp]; nofun)
  simp only [Doing, hp, Visits.rust_swap, writes] at d
  obtain ⟨k, hk, old, ⟨p₁, p₂, p₃⟩, dr, sn⟩ := d
  have one := one_step (Z := Z) (c := c) (ev := r.ev) (fault := r.fault) ha hb (K.read g).2 (by simp [Late, p₂, counts])
  have br : bt = true ↔ old = (a j.owner).stock j.shelf := by
    rw [hbt, bit, hp]; dsimp only
    unfold Snap at sn; split at sn
    · simpa [*] using sn
    · exact iff_of_false ‹_› (by rintro rfl; exact lt_irrefl _ sn)
  refine e ?_
  simp only [p₂, Ind.perform, reduceCtorEq, p₃, if_false, Ind.flat_pure', pure_bind, filled, p₁, Ind.Notes.keep, sh, ← br, step_added, ite_stock, List.length_replicate] at one
  rw [Visits.batch, set.kind] at one
  simp only [answer, if_neg nl, st, hp, stageOf, refill, td, p₂, if_true]
  have lt := cm.2.lead.isLt
  have tt := K.glob.now.2.2.1
  have fo := fill_ok (nw := w.newest) set rc (j := j) (k := k) (key := (zs h).key) (url := (zs h).url) (bz.era (by omega) op lv)
    (by have := bz.began; simp only [env] at this; dsimp only at tt; omega) (bz.due op).2.2 (bz.cell (by rw [op]; decide))
    ((bz.key ⟨le_trans (by decide) ph.1, ph.2⟩).2 k hk).2.2 hp
  dsimp only at fo
  rw [Visits.batch, set.kind] at fo
  obtain ⟨x', e₁, k₁⟩ := to_tally K hj hc hl ph lv (fault := r.fault) (bt := bt) (broken := r.broken) (ev := r.ev) (fault₀ := r.fault)
    (y := if r.fault.isSome ∨ ¬ bt then .fail .store else .count (Z.k.outputs * (cfgV (completed cm.1)).count))
        hb (by simp [p₁]) (by simp [p₁]) one
    (by simp [dr]) bg (by
      split
      · exact mild_store
      · have := (Visits.batch_bound set.ok).2; rwa [Visits.batch, set.kind] at this)
    (by
      split <;> rename_i y
      · obtain rfl := br.1 y.2.2
        rw [if_pos ⟨y.2.2, y.2.1⟩]
        exact ⟨fun i n => Function.update_of_ne n .., by simp [Visits.added], fo.1, (congrArg (fun m : Mem => m.write Z.P j w.now.1 _) mm).trans fo.2⟩
      · exact if_neg fun z => y ⟨hp, z.2, z.1⟩)
  rw [e₁]
  refine .pure ⟨rfl, nx_tally (by decide) _, ?_⟩
  rw [apply_ite outOf] at k₁
  exact k₁

end Sylvanite.Tok.Desk
