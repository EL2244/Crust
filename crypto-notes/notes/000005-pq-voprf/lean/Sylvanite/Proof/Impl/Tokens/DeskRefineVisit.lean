import Sylvanite.Proof.Impl.Tokens.DeskRefineKitVisit
import Sylvanite.Proof.Impl.Tokens.DeskRefineKitForget
/-! Visits. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)

set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

theorem map_fresh (f : ℕ → Option Job) : (fun i => (f i).map fun j => { j with fresh := j.fresh }) = f := by
  funext i; cases f i <;> rfl

theorem put_mem (f : Bool → ℕ → Seat) (i y j) : (put f true i ⟨(f true i).mem, y⟩ true j).mem = (f true j).mem := by
  by_cases e : j = i
  · subst e; simp [put]
  · simp [put, Function.update_of_ne e]

theorem put_here {α} (f : Bool → ℕ → α) (i y) : put f true i y true i = y := by simp [put]

theorem seated_at {a : Whole} {i b now σ} {c : Bl S Z.X} {m p x r} (n : ∀ y, x ≠ .header y) (e : rust x = r) (t : timed b.drawn r = false) :
    flat (core Z.X false Z.r) (seated (M := rom Q R) (Leak := Leak) Z.X.one a true i b now σ (m, p, x)) c =
      pure (([r], { a with seats := put a.seats true i ⟨m, if ended r then none else
        some { b with pos := hollow p, todo := r, swap := writes x, asked := now.val }⟩ }, σ), c) := by
  rw [flat_seated n]; simp only [Visits.cut, e, t, Bool.false_eq_true, and_false, if_false, Visits.landed]

/-- A visit with nothing under way. -/
theorem Tab'.resting {e cf lead u a h cl j z} (t : Tab' Z e cf lead u a h cl j z) (op : cl.op = 0#u8) {a' : Whole} {cl' : Clerk} {f}
    (same : cl'.owner = cl.owner ∧ cl'.op = cl.op ∧ cl'.site = cl.site ∧ cl'.dead = false ∧ cl'.stage = .idle ∧ cl'.holds = cl.holds)
    (sh : cl'.shelf < 3 ∧ (j.used → cl'.shelf = cl.shelf)) (m : ∀ i, (a'.seats true i).mem = (a.seats true i).mem) :
    Tab' Z e cf lead u a' h cl' { j with phase := .idle, fresh := f } z := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩ := same
  obtain ⟨o₁, o₂, o₃, o₄, -⟩ := t.same
  refine ⟨⟨s₁ ▸ o₁, s₂ ▸ o₂, s₃ ▸ o₃, s₂ ▸ o₄, s₄⟩, s₅, sh.1, ⟨fun _ x => (x rfl).elim, fun _ => s₆ ▸ t.holds.2 (.inl (op ▸ by decide))⟩,
    fun _ => ?_, fun x => (x (s₂ ▸ op)).elim, fun x => (x rfl).elim⟩
  have := t.visit op
  dsimp only
  split at this <;> rename_i y
  · rw [if_pos y, m, sh.2 y]; exact this
  · rw [if_neg y]; exact fun i hi => m _ ▸ this i hi

theorem starting_0 : Starting 0#u8 := by
  intro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h field jit j hN K hj op
  dsimp only at hj
  obtain ⟨cl, hc⟩ : ∃ cl, w.clerks h = some cl := by
    rcases e : w.clerks h with _ | cl
    · have := (K.free h e).1; dsimp only at this; rw [this] at hj; cases hj
    · exact ⟨cl, rfl⟩
  obtain ⟨j', cf, lead, p, hu, t⟩ := K.tab h cl hc
  cases hj.symm.trans p
  obtain ⟨ha, st, rc, cs⟩ := K.client _ _ _ hu
  obtain ⟨e₁, e₂, e₃, -⟩ := K.glob.now
  obtain ⟨o₁, o₂, o₃, -, o₅⟩ := t.same
  dsimp only at hu ha cs e₁ e₂ e₃ t
  have op' : cl.op = 0#u8 := o₂ ▸ op
  unfold Tied
  simp only [Ctx.left, Ctx.right, stack, hall, ideal, hc, hu, hj, o₁, cs, Option.bind_some, Option.map_some, e₁]
  by_cases g : jit ≤ 300 ∧ Within Z.l Z.D w.now.1
  swap
  · rw [if_pos (fun x => g ⟨x.1, x.2.1⟩), if_neg fun x => g ⟨x.1, e₁ ▸ x.2.1⟩]
    exact .pure ⟨rfl, K.more (Nat.le_add_right ..)⟩
  rw [if_neg (not_not.2 ⟨g.1, g.2, .inr op', o₅⟩), if_neg (by simp [op']), if_pos ⟨g.1, e₁ ▸ g.2, .inr op⟩]
  obtain ⟨rv, rd⟩ := K.read (lead := lead) g.1
  dsimp only at rv rd
  have ld := st.lead
  have sts : Starts Z.l (reading w.now.1 lead jit) := by have := g.2; unfold Within at this; unfold Starts; omega
  have hold : cl.holds = false := t.holds.2 (.inl (op' ▸ by decide))
  simp only [Ind.flat_bind, under_whole, under_send, pure_bind, show (cl.op = 3#u8) = False by simp [op'], show (cl.op = 1#u8) = False by simp [op'], if_false]
  generalize hi : (if ((a cl.owner).seats true (3 * h + cl.shelf)).mem.shown = true then cl.shelf else (reading w.now.1 lead jit).val / Z.P % 3) = i
  have vs := t.visit op'
  have i3 : i < 3 := by rw [← hi]; split; exacts [t.shelf, Nat.mod_lt _ (by decide)]
  have iu : j.used → i = cl.shelf := fun y => by rw [if_pos y] at vs; rw [← hi, if_pos vs]
  have sh : ((a cl.owner).seats true (3 * h + i)).mem.shown = j.used := by
    cases y : j.used
    · rw [y] at vs; exact vs i i3
    · rw [if_pos y] at vs; rw [iu y]; exact vs
  rw [one_begin ha rd sts]
  have site : bytesV cl.site.deref.val = vV j.site := by simp [o₃, alloc.vec.Vec.deref]
  have stop (x : RErr) : Lf Z.H (fun o o' => o.1 = o'.1 ∧ Knit Z (N + cost (Query.start (Λ := Λ) h field jit)) o.2 o'.2)
      (pure (some (Out.fail (errV x)), (w.set h { cl with
        started := true, began := (reading w.now.1 lead jit).val, shelf := i,
        last := (reading w.now.1 lead jit).val + 300, stage := .idle, todo := .Fail x }, (Function.update a cl.owner { a cl.owner with
          seats := put (a cl.owner).seats true (3 * h + i) ⟨((a cl.owner).seats true (3 * h + i)).mem, none⟩ }, σ), c)))
      (pure (some (Out.fail (errV x)), (({ s with jobs := Function.update s.jobs h (some { j with phase := .idle }) }, σ', zs), c'))) :=
    .pure ⟨rfl, K.wallet (st := (a cl.owner).stock) (·.fresh) (Nat.le_add_right ..) hc rfl hu i3 rfl ⟨rfl, rfl, rfl⟩
      ((Function.update_eq_self ..).symm.trans (congrArg _ cs)) (congrArg (Function.update · h _) (map_fresh _).symm)
      (fun x => ⟨(rc.version x).trans (Nat.le_add_right ..), .refl _⟩)
      (t.resting op' ⟨rfl, rfl, rfl, o₅, rfl, rfl⟩ ⟨i3, iu⟩ (put_mem _ _ _)) (fun _ _ _ => rfl) (fun _ _ => .inl ⟨rfl, rfl⟩)
      (show ¬ Within' .idle .unbar .release by decide)⟩
  simp only [Client.start, Job.start, op, site, if_true, show cl.op.val = 0 by simp [op'], show (0 = 3) = False by simp, if_false, sh]
  rcases ch : Client.choose (cfgV (completed cf)) (L.readOffers (bv field)) (vV j.site) with e | n <;> dsimp only
  · obtain ⟨x, rfl, hx⟩ := Visits.rust_err (e := e) (by rcases Visits.choose_err ch with rfl | rfl <;> nofun)
    rw [Client.stop, seated_at (by intro _ z; cases z) hx rfl]
    simp only [ended, Bool.false_eq_true, if_false, if_true, map_pure, pure_bind, List.head?_cons, Ind.flat_pure', Option.elim_some, Option.bind_some, Clerk.plan,
      counts, false_and, Clerk.emit, passed, hold]
    convert stop x using 6 <;> first | rfl | (simp [*]; done) | (simp [*]; rfl)
  rcases Bool.eq_false_or_eq_true j.used with u | u
  · rw [if_pos u, if_pos u, Client.stop, seated_at (by intro _ z; cases z) Visits.rust_empty rfl]
    simp only [ended, Bool.false_eq_true, if_false, if_true, map_pure, pure_bind, List.head?_cons, Ind.flat_pure', Option.elim_some, Option.bind_some, Clerk.plan,
      counts, false_and, Clerk.emit, passed, hold]
    convert stop .Empty using 6 <;> first | rfl | (simp [*]; done) | (simp [*]; rfl)
  rw [if_neg (Bool.eq_false_iff.1 u), if_neg (Bool.eq_false_iff.1 u), seated_at (by intro _ z; cases z) Visits.rust_read rfl]
  simp only [ended, Bool.false_eq_true, if_false, map_pure, pure_bind, List.head?_cons, Ind.flat_pure', Option.elim_some, Option.bind_some, Clerk.plan,
      counts, false_and, Clerk.emit, passed]
  have lt := Visits.choose_lt ch
  have c16 := st.ok.cells
  have ci : (Fin.ofNat 16 n).val = n := Nat.mod_eq_of_lt (by omega)
  have is : i = (w.now.1 + lead + jit) / Z.P % 3 := by
    rw [u] at vs; rw [← hi, if_neg (by simp [vs _ t.shelf]), rv]
  refine .pure ⟨rfl, K.wallet (st := (a cl.owner).stock) (·.fresh) (Nat.le_add_right ..) hc rfl hu i3 rfl ⟨e₁.symm, rfl, rfl⟩
    ((Function.update_eq_self ..).symm.trans (congrArg _ cs)) (congrArg (Function.update · h _) (map_fresh _).symm)
    (fun x => ⟨(rc.version x).trans (Nat.le_add_right ..), .refl _⟩) ?_ (fun _ _ _ => rfl) (fun _ _ => .inl ⟨rfl, rfl⟩)
    (show ¬ Within' .look .unbar .release by decide)⟩
  refine ⟨⟨o₁, op'.symm, o₃, by simp [op'], rfl⟩, rfl, i3, ⟨fun x => by simp [op'] at x, fun _ => hold⟩, fun _ => by simp [put_here],
    fun x => (x op').elim, fun _ => ⟨rfl, ⟨by simp only [rv]; omega, by simp only [env]; omega⟩, is, by simp [life, op'],
      fun _ => by rw [← st.cells.1]; exact ci.symm ▸ lt, fun _ => by simp only [rv]; rfl, fun x => by simp at x,
      fun x => absurd x (show ¬ Within' .look _ _ by decide), fun x => absurd x (show ¬ Within' .look _ _ by decide),
      fun x => absurd x (show ¬ Within' .look _ _ by decide), nofun, fun x => absurd x (show ¬ Within' .look _ _ by decide),
      fun x => absurd x (show ¬ Within' .look _ _ by decide), nofun, fun _ => ⟨_, congrArg Seat.busy (put_here ..), rfl, rfl,
        fun x => absurd x (show ¬ Within' .look _ _ by decide), ?_⟩⟩⟩
  simp only [Doing, ci, Visits.rust_read]
  exact ⟨rfl, trivial, trivial⟩

theorem head_cell {c : accept.Config} {lead i} (st : Settings Z c lead) (lt : i < c.cells.length) (op n) :
    let p := Client.plan (cfgV (completed c)) op i n; (heads c)[i]? = some (p.digest, p.ext) := by
  rw [← st.cells.1] at lt
  simp [heads, Client.plan, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]

/-- The token that a visit picks, and what it leaves. -/
theorem Records.pick {e N c lead u a i n} (r : Records Z e N c lead u a) (st : Settings Z c lead)
    (m : n / Z.P = era Z.P e.t ∨ n / Z.P = era Z.P e.t + 1) (b : n < 2 ^ 63) :
    let p := Client.plan (cfgV (completed c)) 0 i n; let s := (a.stock (n / Z.P % 3)).held
    let x : Visits.Pile := ((p.digest, p.ext), (n / Z.P + 1) * Z.P)
    (Client.pick Z.k.value p s).1 = (s.filter (pileOf · = x)).head? ∧ ∀ z, (Client.pick Z.k.value p s).2.filter (pileOf · = z) =
      if z = x then (s.filter (pileOf · = x)).tail else if n < z.2 then s.filter (pileOf · = z) else [] := by
  have d := Nat.div_add_mod n Z.P
  have pos : 0 < Z.P := by have := Z.sound.2.2.2.1; omega
  have l := Nat.mod_lt n pos
  have pp := st.period
  have q : (n / Z.P + 1) * Z.P = Z.P * (n / Z.P) + Z.P := by ring
  refine Visits.pick_pile (by simp only [Client.plan]; omega) (fun y h => (r.tokens _ y h).1) fun y h v => ?_
  obtain ⟨-, -, k, e₁, e₂, e₃, -⟩ := r.tokens _ y h
  have : n / Z.P < k + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← e₁]; exact v)
  obtain rfl : k = n / Z.P := by omega
  have : y.ends < Client.till (cfgV (completed c)) n := by
    simp only [Client.till, Client.begun, pp.1, e₁, Client.top]; omega
  simp [Client.Plan.Takes, Client.Plan.Fit, pileOf, e₁, Client.plan, e₁ ▸ this]

theorem Records.purse {e N c u a nw hd} {lead : Fin 3001} (r : Records Z e N c lead u a) {i : Fin 16} (h : (heads c)[i.val]? = some hd) (t x) :
    ((u.mem Z.P a nw t (c, lead)).purse x i).val = ((a.stock ((era Z.P t + x.toNat) % 3)).held.filter
      (pileOf · = (hd, (era Z.P t + x.toNat + 1) * Z.P))).length := by
  have := r.few ((era Z.P t + x.toNat) % 3) (hd, (era Z.P t + x.toNat + 1) * Z.P)
  simp only [Shelf.mem, h, Option.map_some, Option.some.injEq, Fin.val_ofNat, ← List.countP_eq_length_filter]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le this)

theorem goes_look : Goes .look := by
  intro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hm ph jt _ tm
  obtain ⟨cl, hc, ow, hu, ha, st, rc, me, t⟩ := K.job hj hm
  have B := t.busy (by rw [ph]; nofun)
  obtain ⟨b, hb, bb, bt, -, d⟩ := B.doing (by rw [ph]; nofun)
  have op : j.op = 0#u8 := by have := B.op; rw [ph] at this; exact (Option.some.inj this).symm
  have op' : cl.op = 0#u8 := t.same.2.1 ▸ op
  obtain ⟨e₁, e₂, e₃, -⟩ := K.glob.now
  obtain ⟨rv, rd⟩ := K.read (lead := cm.2.lead) jt
  have sg := t.stage
  have la := B.last
  have bg := B.began
  simp only [ph, stageOf, op, life, reduceCtorEq, if_false, show (0#u8 = 1#u8) = False by simp, env] at sg la tm bg
  dsimp only at hj hm hc hu ha me rv rd e₁ e₂ e₃ hb tm rc t d
  rw [← ow] at hu ha hb rc me t d
  have hold : cl.holds = false := t.holds.2 (.inl (op' ▸ by decide))
  have ld := cm.2.lead.isLt
  have er := visit_era (lead := cm.2.lead) Z.sound.2.2.2.1 (by omega) (show w.now.1 ≤ j.began + 300 by omega) bg.2
  rw [← bg.1] at er
  have sh : cl.shelf = cl.began / Z.P % 3 := B.shelf.trans (B.shown op)
  have pk := rc.pick (i := j.cell) st er (by omega)
  have hd := head_cell st (B.cell (by simp [op])) 0 cl.began
  rw [← sh] at pk
  have md : (3 * h + cl.shelf) % 3 = cl.shelf := by have := t.shelf; omega
  have on (x : Bool) : j.on Z.P w.now.1 x ↔ era Z.P w.now.1 + x.toNat = cl.began / Z.P := by
    rw [Job.on, ← B.shelf, sh]; cases x <;> simp <;> omega
  have nl : ¬ cl.last < (reading w.now.1 cm.2.lead r.jitter).val := by omega
  have cs : s.clients cl.owner = some (cm.1, (w.users cl.owner).mem Z.P (a cl.owner) w.newest w.now.1 (cm.1, cm.2.lead)) := by
    rw [← me, ow, hm]
  have stop {st seat f} (m : seat.mem = ((a cl.owner).seats true (3 * h + cl.shelf)).mem) {cl' : Clerk}
      (e : cl'.owner = cl.owner ∧ cl'.op = cl.op ∧ cl'.site = cl.site ∧ cl'.dead = false ∧ cl'.stage = .idle ∧ cl'.holds = cl.holds)
      (e' : cl'.shelf = cl.shelf) : Tab' Z (env Z (w, (a, σ), c)) cm.1 cm.2.lead (w.users cl.owner)
        { a cl.owner with stock := st, seats := put (a cl.owner).seats true (3 * h + cl.shelf) seat } h cl' { j with phase := .idle, fresh := f } (zs h) :=
    t.resting op' e ⟨e' ▸ t.shelf, fun _ => e'⟩ fun i => by
      obtain ⟨x, y⟩ := seat; subst m; exact put_mem ..
  unfold Tied
  rw [left_go hc hu (by simp [sg]; omega)]
  simp only [Ctx.right, stack, ideal, hj, hm, Option.bind_some, Option.map_some]
  rw [if_neg (by simp [ph]; omega), if_neg (by simp [op, e₁]; omega)]
  simp only [Doing, ph, Visits.rust_read] at d
  obtain ⟨d₁, d₂, d₃⟩ := d
  simp only [answer, sg, if_neg nl, bt, d₂, if_true, ph, e₁, reduceCtorEq, or_false, Phase.wants, bit]
  have one := one_step (Z := Z) (c := c) (ev := r.ev) (fault := r.fault) ha hb rd (by simp [Late, d₂, counts])
  simp only [d₂, Ind.perform, if_true, md, Ind.flat_pure', pure_bind, filled, d₁, Notes.keep] at one
  have pu (x) (o : j.on Z.P w.now.1 x) : (cm.2.purse x j.cell).val = (((a cl.owner).stock cl.shelf).held.filter (pileOf · =
      (((Client.plan (cfgV (completed cm.1)) 0 j.cell cl.began).digest, (Client.plan (cfgV (completed cm.1)) 0 j.cell cl.began).ext),
        (cl.began / Z.P + 1) * Z.P))).length := by
    have := rc.purse (nw := w.newest) hd w.now.1 x
    rwa [← me, (on x).1 o, ← sh] at this
  have bit : (∃ x, j.on Z.P w.now.1 x ∧ cm.2.purse x j.cell ≠ 0) ↔ (Client.pick Z.k.value
      (Client.plan (cfgV (completed cm.1)) 0 j.cell cl.began) ((a cl.owner).stock cl.shelf).held).1.isSome := by
    rw [pk.1, List.isSome_head?, ← List.length_pos_iff]
    refine ⟨fun ⟨x, o, n⟩ => pu x o ▸ Fin.pos_iff_ne_zero.2 n, fun n => ?_⟩
    obtain ⟨x, o⟩ : ∃ x, j.on Z.P w.now.1 x := er.elim (fun y => ⟨false, (on _).2 y.symm⟩) fun y => ⟨true, (on _).2 y.symm⟩
    exact ⟨x, o, Fin.pos_iff_ne_zero.1 (show 0 < (cm.2.purse x j.cell).val from pu x o ▸ n)⟩
  have cl₁ (f b p) : (s.effect Z.P Z.k h j cm f b p).clients = Function.update s.clients cl.owner (some (cm.1,
      (w.users cl.owner).mem Z.P (a cl.owner) w.newest w.now.1 (cm.1, cm.2.lead))) := by
    rw [← me]; simp only [Ideal.effect, Mem.write, ph, ite_self, ow]
  have sub x : ((a cl.owner).stock x).version ≤ N + cost (Query.go (Λ := Λ) h r) ∧ ((a cl.owner).stock x).held.Sublist ((a cl.owner).stock x).held :=
    ⟨(rc.version x).trans (Nat.le_add_right ..), .refl _⟩
  have vt : ((a cl.owner).stock cl.shelf).version < Client.top := by have := rc.version cl.shelf; unfold Client.top; omega
  have fail (e : RErr) (bb) (x : Z.one (.step true (3 * h + cl.shelf) r.ev r.fault (reading w.now.1 cm.2.lead r.jitter)) (a cl.owner) σ c =
      pure (([.Fail e], { a cl.owner with
        seats := put (a cl.owner).seats true (3 * h + cl.shelf) ⟨((a cl.owner).seats true (3 * h + cl.shelf)).mem, none⟩ }, σ), c)) :
      Lf Z.H (fun o o' => o.1 = o'.1 ∧ Knit Z (N + cost (Query.go (Λ := Λ) h r)) o.2 o'.2) ((fun o => (o.1.1, o.1.2, o.2)) <$>
        flat Z.under (give Z.P w h cl r.ev r.fault r.broken (reading w.now.1 cm.2.lead r.jitter)) ((a, σ), c))
        (pure (some (.fail (errV e)), (s.effect Z.P Z.k h j cm r.fault bb .idle, σ', zs), c')) := by
    rw [give_plain x rfl hb (by simp [d₁]) (by simp [d₁])]
    simp only [Clerk.plan, hold, Bool.false_eq_true, if_false, Clerk.emit, passed, map_pure]
    exact .pure ⟨rfl, K.wallet (st := (a cl.owner).stock) _ (Nat.le_add_right ..) hc rfl hu t.shelf rfl ⟨rfl, rfl, rfl⟩ (cl₁ ..) rfl sub
      (by apply stop; exacts [rfl, ⟨rfl, rfl, rfl, rfl, rfl, hold.symm⟩, rfl]) (by simp [ph, Phase.writes]) (by simp [ph, Phase.writes])
      (show ¬ Within' .idle .unbar .release by decide)⟩
  by_cases f : r.fault = none
  swap
  · rw [if_neg (fun x => f x.1), if_neg f]
    simp only [Option.isSome_iff_ne_none.2 f, if_true, Client.step, Client.Event.toWallet, Client.orStop, Client.Event.err, Client.stop] at one
    rw [seated_at (by intro _ z; cases z) Visits.rust_store rfl] at one
    exact fail .Store _ one
  simp only [show r.fault.isSome = false by simp [f], Bool.false_eq_true, if_false, Client.step, Client.Event.toWallet, if_pos vt,
    Client.orStop, st.kind] at one
  rcases q : (Client.pick Z.k.value (Client.plan (cfgV (completed cm.1)) 0 j.cell cl.began) ((a cl.owner).stock cl.shelf).held).1 with _ | x
  · rw [if_neg (by simp only [bit, q]; simp), if_pos f]
    simp only [q, Option.elim_none, Client.stop] at one
    rw [seated_at (by intro _ z; cases z) Visits.rust_empty rfl] at one
    exact fail .Empty _ one
  rw [if_pos (by simp only [bit, q]; simp [f])]
  simp only [q, Option.elim_some] at one
  rw [seated_at (by intro _ z; cases z) (Visits.rust_swap ..) (by simp [timed])] at one
  rw [give_plain one rfl hb (by simp [d₁]) (by simp [d₁])]
  simp only [Clerk.plan, counts, op', show (2#u8 = 0#u8) = False by simp, show (2#u8 = 3#u8) = False by simp, show (0#u8 = 1#u8) = False by simp,
    and_false, false_and, decide_false, Bool.false_eq_true, if_false, Clerk.emit, passed, map_pure, ended]
  refine .pure ⟨rfl, K.wallet (st := (a cl.owner).stock) _ (Nat.le_add_right ..) hc rfl hu t.shelf rfl ⟨rfl, rfl, rfl⟩ (cl₁ ..) rfl sub
      ?_ (by simp [ph, Phase.writes]) (by simp [ph, Phase.writes]) (show ¬ Within' .take .unbar .release by decide)⟩
  have vs := t.visit op'
  refine ⟨⟨ow.symm, op, t.same.2.2.1, by simp, rfl⟩, rfl, t.shelf, ⟨fun x => by simp at x, fun _ => hold⟩, fun _ => ?_,
    fun x => (x rfl).elim, fun _ => ⟨by simp [opOf, op], B.began, B.shelf, by simp [life, op], B.cell, B.shown, B.due,
      fun x => absurd x (show ¬ Within' .take _ _ by decide), fun x => absurd x (show ¬ Within' .take _ _ by decide),
      fun x => absurd x (show ¬ Within' .take _ _ by decide), nofun, fun x => absurd x (show ¬ Within' .take _ _ by decide),
      fun x => absurd x (show ¬ Within' .take _ _ by decide), nofun, fun _ => ⟨_, congrArg Seat.busy (put_here ..), bb, rfl,
        fun x => absurd x (show ¬ Within' .take _ _ by decide), x, (a cl.owner).stock cl.shelf, q, ⟨rfl, (Visits.rust_swap ..).symm, rfl⟩, ?_⟩⟩⟩
  · simpa only [put_mem] using vs
  · simp [Snap, ph, Phase.reads, B.shelf]

/-- A token is written alike on both sides. -/
theorem text_tied {σ : Ind.Notes} {c c' : Bl S Z.X} {n ref} (v : (σ.chosen.lookup n).getD [] = ref)
    (k : ∀ r, c.keys.lookup r = c'.keys.lookup r) (i : Client.Inp Unit) (x n') :
    Lf Z.H (fun o o' => o.1 = o'.1 ∧ o.2 = c ∧ o'.2 = c')
      (flat (core Z.X false Z.r) (text (M := rom Q R) (Leak := Leak) Z.X.one σ ⟨i, (), x, n⟩) c)
      (flat (core Z.X false Z.r) (mint (M := rom Q R) (Leak := Leak) Z.X.one ref ⟨i, (), x, n'⟩) c') := by
  simp only [text, mint, Ind.flat_bind, Ind.flat_coin, bind_map_left, Ind.flat_call, Ind.flat_pure', core, v, k, Client.Cred.map]
  refine .same _ fun ν _ => ?_
  generalize List.lookup _ c'.keys = z
  cases z
  swap
  · simp only [bind_map_left]; exact .same _ fun _ _ => .pure ⟨rfl, rfl, rfl⟩
  · exact .pure ⟨rfl, rfl, rfl⟩

theorem goes_take : Goes .take := by
  intro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hm ph jt _ tm
  obtain ⟨cl, hc, ow, hu, ha, st, rc, me, t⟩ := K.job hj hm
  have B := t.busy (by rw [ph]; nofun)
  obtain ⟨b, hb, bb, bt, -, d⟩ := B.doing (by rw [ph]; nofun)
  have op : j.op = 0#u8 := by have := B.op; rw [ph] at this; exact (Option.some.inj this).symm
  have op' : cl.op = 0#u8 := t.same.2.1 ▸ op
  obtain ⟨e₁, e₂, e₃, -⟩ := K.glob.now
  obtain ⟨rv, rd⟩ := K.read (lead := cm.2.lead) jt
  have sg := t.stage
  have la := B.last
  have bg := B.began
  simp only [ph, stageOf, op, life, reduceCtorEq, if_false, show (0#u8 = 1#u8) = False by simp, env] at sg la tm bg
  dsimp only at hj hm hc hu ha me rv rd e₁ e₂ e₃ hb tm rc t d
  rw [← ow] at hu ha hb rc me t d
  have hold : cl.holds = false := t.holds.2 (.inl (op' ▸ by decide))
  have ld := cm.2.lead.isLt
  have er := visit_era (lead := cm.2.lead) Z.sound.2.2.2.1 (by omega) (show w.now.1 ≤ j.began + 300 by omega) bg.2
  rw [← bg.1] at er
  have sh : cl.shelf = cl.began / Z.P % 3 := B.shelf.trans (B.shown op)
  have pk := rc.pick (i := j.cell) st er (by omega)
  have hd := head_cell st (B.cell (by simp [op])) 0 cl.began
  rw [← sh] at pk
  have md : (3 * h + cl.shelf) % 3 = cl.shelf := by have := t.shelf; omega
  have on (x : Bool) : j.on Z.P w.now.1 x ↔ era Z.P w.now.1 + x.toNat = cl.began / Z.P := by
    rw [Job.on, ← B.shelf, sh]; cases x <;> simp <;> omega
  have nl : ¬ cl.last < (reading w.now.1 cm.2.lead r.jitter).val := by omega
  have cs : s.clients cl.owner = some (cm.1, (w.users cl.owner).mem Z.P (a cl.owner) w.newest w.now.1 (cm.1, cm.2.lead)) := by
    rw [← me, ow, hm]
  have stop {st seat f} (m : seat.mem = ((a cl.owner).seats true (3 * h + cl.shelf)).mem) {cl' : Clerk}
      (e : cl'.owner = cl.owner ∧ cl'.op = cl.op ∧ cl'.site = cl.site ∧ cl'.dead = false ∧ cl'.stage = .idle ∧ cl'.holds = cl.holds)
      (e' : cl'.shelf = cl.shelf) : Tab' Z (env Z (w, (a, σ), c)) cm.1 cm.2.lead (w.users cl.owner)
        { a cl.owner with stock := st, seats := put (a cl.owner).seats true (3 * h + cl.shelf) seat } h cl' { j with phase := .idle, fresh := f } (zs h) :=
    t.resting op' e ⟨e' ▸ t.shelf, fun _ => e'⟩ fun i => by
      obtain ⟨x, y⟩ := seat; subst m; exact put_mem ..
  unfold Tied
  rw [left_go hc hu (by simp [sg]; omega)]
  simp only [Ctx.right, stack, ideal, hj, hm, Option.bind_some, Option.map_some]
  rw [if_neg (by simp [ph]; omega), if_neg (by simp [op, e₁]; omega)]
  simp only [Doing, ph, Visits.rust_swap, writes, ← B.shelf] at d
  obtain ⟨x, old, q, ⟨d₁, d₂, d₃⟩, sn⟩ := d
  simp only [answer, sg, if_neg nl, bt, d₂, if_true, ph, e₁, reduceCtorEq, or_false, Phase.wants, bit, Phase.swaps, Bool.not_true, Bool.or_false]
  have hit : old = (a cl.owner).stock cl.shelf ↔ j.fresh .wallet = true := by
    unfold Snap at sn; split at sn
    · exact iff_of_true sn ‹_›
    · exact ⟨fun e => by simp [e] at sn, fun e => (‹¬ _› e).elim⟩
  generalize hp : Client.plan (cfgV (completed cm.1)) 0 j.cell cl.began = p at q d₃ pk hd
  generalize hs : (if old = (a cl.owner).stock cl.shelf ∧ r.fault ≠ some false then
    Function.update (a cl.owner).stock cl.shelf ⟨old.version + 1, (Client.pick Z.k.value p old.held).2⟩ else (a cl.owner).stock) = st'
  have one := one_step (Z := Z) (c := c) (ev := r.ev) (fault := r.fault) ha hb rd (by simp [Late, d₂, counts])
  simp only [d₂, d₃, Ind.perform, reduceCtorEq, if_false, md, Ind.flat_pure', pure_bind, filled, d₁, Notes.keep] at one
  rw [show (if old = (a cl.owner).stock cl.shelf ∧ r.fault ≠ some false then { a cl.owner with
    stock := Function.update (a cl.owner).stock cl.shelf ⟨old.version + 1, (Client.pick Z.k.value p old.held).2⟩ } else a cl.owner) =
      { a cl.owner with stock := st' } by rw [← hs]; split <;> rfl] at one
  have wr : (r.fault ≠ some false ∧ (j.phase.swaps = true → j.fresh .wallet = true)) ↔
      (old = (a cl.owner).stock cl.shelf ∧ r.fault ≠ some false) := by simp only [ph, Phase.swaps, forall_const, hit, and_comm]
  have fin (y : Action) (e : ended y) : let k := cl.plan y false (reading w.now.1 cm.2.lead r.jitter).val
      Knit Z (N + cost (Query.go (Λ := Λ) h r)) (w.set h { k with dead := false }, (Function.update a cl.owner { a cl.owner with
        stock := st', seats := put (a cl.owner).seats true (3 * h + cl.shelf) ⟨((a cl.owner).seats true (3 * h + cl.shelf)).mem, none⟩ }, σ), c)
      ((s.effect Z.P Z.k h j cm r.fault (j.fresh .wallet) .idle, σ', zs), c') := by
    refine K.wallet _ (Nat.le_add_right ..) hc rfl hu t.shelf rfl ⟨rfl, rfl, rfl⟩ ?_ rfl (fun i => ?_)
      (by apply stop; exacts [rfl, ⟨rfl, rfl, rfl, rfl, by cases y <;> first | (cases e; done) | simp only [Clerk.plan, hold, Bool.false_eq_true, if_false], rfl⟩, rfl])
      (fun i u o => ?_) (fun i o => ?_) (show ¬ Within' .idle .unbar .release by decide)
    · simp only [Ideal.effect, wr, ← ow, e₁]
      congr 3
      split <;> rename_i g
      swap; · rw [if_neg g] at hs; subst hs; exact me
      rw [if_pos g] at hs; subst hs
      generalize cm.2.lead = ld at me
      rw [me]
      simp only [Mem.write, ph, Shelf.mem, Mem.mk.injEq, true_and, and_true]
      funext z i
      by_cases o : j.on Z.P w.now.1 z
      swap
      · rw [if_neg (fun y => o y.1), Function.update_of_ne (by rw [B.shelf]; exact o)]
      have o' := (on z).1 o
      rw [o', ← sh, Function.update_self, g.1]
      rcases u : (heads cm.1)[i.val]? with _ | y
      · rw [if_neg (by rintro ⟨-, rfl⟩; rw [hd] at u; cases u)]; simp
      simp only [Option.map_some, Option.some.injEq, List.countP_eq_length_filter, pk.2, Prod.mk.injEq, and_true, o, true_and]
      have lt : cl.began < (cl.began / Z.P + 1) * Z.P := by
        have := Z.sound.2.2.2.1; rw [mul_comm]; exact Nat.lt_mul_div_succ _ (by omega)
      have : i = j.cell ↔ y = (p.digest, p.ext) := ⟨by rintro rfl; exact Option.some.inj (u.symm.trans hd), by
        rintro rfl; exact Fin.ext ((List.getElem?_inj (List.getElem?_eq_some_iff.1 u).1 st.heads).1 (u.trans hd.symm))⟩
      simp only [this, if_pos lt]
      by_cases v : y = (p.digest, p.ext) <;> simp only [v, if_true, if_false]
      · subst v
        have := rc.few cl.shelf ((p.digest, p.ext), (cl.began / Z.P + 1) * Z.P)
        rw [List.countP_eq_length_filter] at this
        rw [List.length_tail, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le this)]
    · have := rc.version i
      rw [← hs]; split <;> rename_i g
      · by_cases e : i = cl.shelf
        · subst e; rw [Function.update_self, g.1]; exact ⟨by simp [cost]; omega, Visits.pick_sub ..⟩
        · rw [Function.update_of_ne e]; exact ⟨by omega, .refl _⟩
      · exact ⟨by omega, .refl _⟩
    · rcases o with o | o
      · simp [ph, Phase.writes, Ne.symm o]
      · simp [ow ▸ o]
    · simp only [wr]
      simp only [ph, Phase.writes, o, ← ow, ← B.shelf, true_and, forall_const]
      rw [← hs]; split <;> rename_i g
      · by_cases e : i.shelf = cl.shelf
        · exact .inr ⟨by simp [g.1, g.2, e], by simp [e, g.1]⟩
        · exact .inl ⟨Function.update_of_ne e .., by simp [e]⟩
      · exact .inl ⟨rfl, by simp only [g]; simp⟩
  by_cases g : r.fault = none ∧ j.fresh .wallet = true
  swap
  · rw [if_neg g]
    rw [show Client.step _ _ (.takeSwap x) _ = (((a cl.owner).seats true (3 * h + cl.shelf)).mem, .idle, .fail .store) by
      cases f : r.fault
      · simp [Client.step, Client.Event.toFlag, Client.orStop, Client.stop, hit, show j.fresh .wallet = false by simpa [f] using g]
      · rfl, seated_at (by intro _ z; cases z) Visits.rust_store rfl] at one
    rw [give_plain one rfl hb (by simp [d₁]) (by simp [d₁])]
    exact .pure ⟨by simp [Clerk.plan, Clerk.emit, hold, passed, errV], by
      convert fin (.Fail .Store) rfl using 4 <;> first | rfl | simp [Clerk.plan, Clerk.emit, hold, passed, counts]⟩
  rw [if_pos g]
  rw [show Client.step _ _ (.takeSwap x) _ = (((a cl.owner).seats true (3 * h + cl.shelf)).mem, .idle, .header x) by
    simp [Client.step, Client.Event.toFlag, Client.orStop, Client.finish, hit, g.1, g.2]] at one
  simp only [seated, Visits.rust_header, timed, Bool.false_eq_true, and_false, if_false, ended, if_true, Ind.flat_map, Functor.map_map] at one
  rw [under_give hb (by simp [d₁]) (by simp [d₁]) one fun _ => rfl]
  have mx : x ∈ ((a cl.owner).stock cl.shelf).held.filter (pileOf · = ((p.digest, p.ext), (cl.began / Z.P + 1) * Z.P)) :=
    List.mem_of_mem_head? (pk.1 ▸ hit.2 g.2 ▸ q)
  obtain ⟨m₁, m₂⟩ := List.mem_filter.1 mx
  obtain ⟨k₁, -, m, k₂, -, -, ref, k₃, k₄⟩ := rc.tokens _ x m₁
  obtain ⟨⟨xk, xn, xd, xi⟩, xa, xe, xt⟩ := x
  simp only [pileOf, decide_eq_true_eq, Prod.mk.injEq] at m₂ k₁ k₂ k₄
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := m₂
  subst k₁ k₄
  obtain rfl : cl.began / Z.P = m := by
    have := Nat.eq_of_mul_eq_mul_right (by have := Z.sound.2.2.2.1; omega) k₂; omega
  have is : s.issued (era Z.P w.now.1 + if j.on Z.P w.now.1 false then 0 else 1) = some ref := by
    rw [K.glob.keys.1, ← k₃]; congr 1; simp only [on]; split <;> simp at * <;> omega
  simp only [is, List.getD_eq_getElem?_getD, hd, Option.getD_some]
  have rt {β} (f : _ → β) : flat (core Z.X false Z.r) (f <$> Z.sim.header (p.digest, p.ext) ref (σ', zs)) c' = (fun o => (f (vV o.1, σ', zs), o.2)) <$>
      flat (core Z.X false Z.r) (mint (M := rom Q R) (Leak := Leak) Z.X.one ref ⟨⟨Z.k.value, (), p.digest, sha256 ref⟩, (), p.ext, 0⟩) c' := by
    rw [Ind.flat_map]; exact (congrArg _ (Ind.flat_map ..)).trans (Functor.map_map ..)
  erw [rt, Functor.map_map, Functor.map_map]
  refine .map ((text_tied (σ := σ) (c := c) (c' := c') (lookup_chosen K.glob.whole ((K.glob.chosen ..).2 ⟨_, rfl, k₃⟩))
    K.glob.core.2.2 _ _ _).mono ?_)
  rintro ⟨v, _⟩ ⟨_, _⟩ ⟨⟨⟩, rfl, rfl⟩
  exact ⟨by simp [Clerk.plan, Clerk.emit, hold, passed], by
    convert fin (.Header v) rfl using 4 <;> first | rfl | simp [Clerk.plan, Clerk.emit, hold, passed, counts]⟩

end Sylvanite.Tok.Desk
