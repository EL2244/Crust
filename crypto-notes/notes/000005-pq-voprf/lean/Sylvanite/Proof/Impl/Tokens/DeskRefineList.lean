import Sylvanite.Proof.Impl.Tokens.DeskRefineListed
import Sylvanite.Proof.Impl.Tokens.DeskRefineKitFront
/-! The list and the mark. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

private theorem lists_reached {F : Feed Λ} {p} (h : F.Reached p) : Λ.Reached p.2 := by
  induction h with
  | init => exact .init
  | next x _ ih =>
    rcases x with t | x
    · simp only [Feed.pass, Sum.elim_inl]
      split
      · cases F.tick
        exacts [ih, ih.next ..]
      · exact ih
    · exact ih.next ..

/-- In one period one key; and a key that was replaced does not return. -/
theorem selects_same {p} (re : Z.F.Reached p) {m₀ m₁ m r r₁} (a : m₀ ≤ m₁ ∧ m₁ ≤ m) (x₀ : m₀ = m ∨ Selects Z.P Z.k p.2 m₀ r)
    (x₁ : Selects Z.P Z.k p.2 m₁ r₁) (x : Selects Z.P Z.k p.2 m r) : r₁ = r := by
  have c := (Z.sound.1 _ (lists_reached re)).1
  have := Z.day
  have o := Z.sound.2.2.1
  have le {n m : ℕ} {a : U64} (e : n / Z.P = m) (v : a.val = m * Z.P) : a.val ≤ n := v ▸ e ▸ Nat.div_mul_le_self ..
  have ord {m m' r r'} (l : m ≤ m') (x : Selects Z.P Z.k p.2 m r) (x' : Selects Z.P Z.k p.2 m' r') : (m = m' → r = r') ∧
      ∃ e e', Λ.S p.2 e ∧ Λ.S p.2 e' ∧ e.kind = e'.kind ∧ r = vV e.key ∧ r' = vV e'.key ∧ e.not_before ≤ e'.not_before := by
    obtain ⟨d, n, e, a, r₁, r₂, r₃, r₄, r₅, rfl⟩ := x
    obtain ⟨d', n', e', a', s₁, s₂, s₃, s₄, s₅, rfl⟩ := x'
    have u := c.back d n d' n' a a' e r₁ s₁ (le r₂ r₃) (le s₂ s₃) r₄
    have k := waiting _ _ _ _ r₄
    have k' := waiting _ _ _ _ s₄
    refine ⟨fun q => ?_, e, e', c.mem d _ r₁ _ k.2.1, c.mem d' _ s₁ _ k'.2.1, k.1.trans k'.1.symm, rfl, rfl,
      u.2 _ (show a.val ≤ a'.val by rw [r₃, s₃]; exact Nat.mul_le_mul_right _ l) s₄⟩
    subst q
    have := Nat.lt_mul_div_succ n' (show 0 < Z.P by omega)
    rw [s₂, Nat.mul_succ, mul_comm] at this
    rw [Nat.add_mul] at r₅
    cases Result.ok_injective ((u.1 (UScalar.eq_of_val_eq (by omega)) (by omega)).symm.trans s₄); rfl
  rcases x₀ with rfl | x₀
  · exact (ord a.2 x₁ x).1 (by omega)
  obtain ⟨e₀, e₁, s₀, s₁, k₁, r₀, rfl, l₁⟩ := (ord a.1 x₀ x₁).2
  obtain ⟨e₁', e, s₁', s, -, r₁, r', l₂⟩ := (ord a.2 x₁ x).2
  have same {a b} (s : Λ.S p.2 a) (s' : Λ.S p.2 b) (e : vV a.key = vV b.key) : a = b :=
    c.rules.kid a b s s' (by rw [bytesV_inj.1 e])
  obtain rfl := same s₁ s₁' r₁
  obtain rfl := same s₀ s (r₀.symm.trans r')
  by_contra n
  have := c.rules.gap e₀ e₁ s₀ s₁ k₁ (by rintro rfl; exact n r₀.symm)
  change e₀.not_before.val ≤ _ at l₁
  change _ ≤ e₀.not_before.val at l₂
  omega

theorem Knit.issue {N w a σ c s σ' c'} (K : Knit Z N (w, (a, σ), c) ((s, σ'), c')) {ref}
    (x : Selects Z.P Z.k w.now.2 (era Z.P w.now.1) ref) :
    Knit Z N ({ w with issued := Function.update w.issued (era Z.P w.now.1 + 1) ref, newest := ref },
      (a, { σ with chosen := σ.chosen ++ [((era Z.P w.now.1 + 1 + 1) * Z.P, ref)] }), c)
      ((s.issue Z.P Z.k ref, σ'), c') := by
  have g := K.glob
  obtain ⟨nw, -, -, re⟩ := g.now
  dsimp only at nw re
  have is : s.issued = w.issued := g.keys.1
  have ne : s.newest = w.newest := g.keys.2
  unfold Ideal.issue
  dsimp only
  rw [nw, is]
  rcases e : w.issued (era Z.P w.now.1 + 1) with _ | r
  swap
  · obtain ⟨n, p, -, y⟩ := g.selects _ _ e
    obtain rfl : era Z.P w.now.1 = n := by omega
    obtain rfl := selects_same re ⟨le_rfl, le_rfl⟩ (.inl rfl) y x
    have : w.newest = some r := by
      rcases q : w.newest with _ | z
      · rw [g.newest.1 q] at e; cases e
      obtain ⟨m, u, v⟩ := g.newest.2 z q
      obtain ⟨n, rfl, l, -⟩ := g.selects _ _ u
      have := v _ (by rw [e]; rfl)
      obtain rfl : n = era Z.P w.now.1 := by dsimp only at l; omega
      exact u.symm.trans e
    rw [if_neg (by simp), ← e, Function.update_eq_self, e, ← this]
    refine { K with glob := { g with chosen := fun t z => ?_ } }
    rw [List.mem_append, List.mem_singleton, or_iff_left_of_imp (by rintro ⟨⟩; exact (g.chosen ..).2 ⟨_, rfl, e⟩)]
    exact g.chosen t z
  rw [if_pos ⟨x, rfl⟩]
  have l : (env Z (w, (a, σ), c)).Le
      (env Z ({ w with issued := Function.update w.issued (era Z.P w.now.1 + 1) ref, newest := ref }, (a, σ), c)) :=
    ⟨rfl, fun m r p => (Function.update_of_ne (by rintro rfl; cases e.symm.trans p) ..).trans p, fun _ p => p⟩
  refine ⟨⟨⟨rfl, g.now.2⟩, ⟨rfl, rfl⟩, g.counts, fun t z => ?_, g.core, fun m r p => ?_, nofun, ?_⟩, fun n p => ?_, fun n cf lead p => ?_,
    K.free, fun h cl p => ?_, K.one⟩
  · rw [List.mem_append, List.mem_singleton, show (t, z) ∈ σ.chosen ↔ _ from g.chosen t z]
    constructor
    · rintro (⟨m, u, v⟩ | ⟨⟨⟩⟩)
      exacts [⟨m, u, l.issued _ _ v⟩, ⟨_, rfl, Function.update_self ..⟩]
    · rintro ⟨m, rfl, v⟩
      by_cases q : m = era Z.P w.now.1 + 1
      · subst q; simp only [Function.update_self, Option.some.injEq] at v; exact .inr (v ▸ rfl)
      · exact .inl ⟨m, rfl, (Function.update_of_ne q ..).symm.trans v⟩
  · by_cases q : m = era Z.P w.now.1 + 1
    · subst q; simp only [Function.update_self, Option.some.injEq] at p; exact ⟨_, rfl, le_rfl, p ▸ x⟩
    · exact g.selects m r ((Function.update_of_ne q ..).symm.trans p)
  · rintro _ ⟨⟩
    refine ⟨_, Function.update_self .., fun m p => ?_⟩
    by_contra q
    dsimp only at p
    rw [Function.update_of_ne (by omega)] at p
    obtain ⟨r, p⟩ := Option.isSome_iff_exists.1 p
    obtain ⟨n, rfl, u, -⟩ := g.selects _ _ p
    dsimp only at u; omega
  · obtain ⟨p, q, r⟩ := K.bare n p
    exact ⟨p, q, by dsimp only at r ⊢; rw [r]; rfl⟩
  · obtain ⟨p, q, r, t⟩ := K.client n cf lead p
    refine ⟨p, q, r.more l le_rfl, ?_⟩
    dsimp only at t ⊢
    simp only [t, Option.map_some, Shelf.mem, ne, Option.some.injEq, Prod.mk.injEq, Mem.mk.injEq, true_and, and_true, decide_eq_decide,
      decide_eq_true_eq]
    refine ⟨fun y => ⟨y.1.1, y.1.2.trans y.2⟩, fun y => ?_⟩
    suffices w.newest = some ref from ⟨⟨y.1, y.2.trans this.symm⟩, this⟩
    obtain ⟨⟨m, u⟩, -⟩ := r.key.2 ref y.2
    rcases q : w.newest with _ | z
    · cases (g.newest.1 q m).symm.trans u
    obtain ⟨m', u', v⟩ := g.newest.2 z q
    have := v m (by rw [show w.issued m = _ from u]; rfl)
    obtain ⟨n, rfl, -, y₀⟩ := g.selects _ _ u
    obtain ⟨n', rfl, l', y₁⟩ := g.selects _ _ u'
    rw [selects_same re ⟨by omega, l'⟩ (.inr y₀) y₁ x]
  · obtain ⟨j, cf, lead, p, q, t⟩ := K.tab h cl p
    exact ⟨j, cf, lead, p, q, t.spared l .refl fun _ _ => rfl⟩

theorem put_self {α} (f : Bool → ℕ → α) (a i y) : put f a i y a i = y := by simp [put]

theorem times_ok {x} (h : (Rec.readTimes x).isSome) : Rec.readTimes x = some (times x) := by
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 h; simp [times, e]

theorem marked_ok {d n i m} (k : Rec.TimesOk d) (hn : n ≤ 16) (hm : m < 2 ^ 64) : Rec.TimesOk (Client.marked d n i m) := by
  refine ⟨by simp [Client.marked]; omega, fun x hx => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  split
  · exact hm
  · rw [List.getD_eq_getElem?_getD]
    rcases e : d[j]? with _ | y
    · norm_num
    · exact k.2 y (List.mem_of_getElem? e)

theorem tick_lt (c : Client.Config L) (n) : Client.tick c n < 2 ^ 64 := by unfold Client.tick Client.top; omega

/-- The write of the marks as a Rust value. -/
theorem rust_mark {c : Client.Config L} (hc : Client.ConfigOk c) {old} (h : (Rec.readTimes old).isSome) (i n) : ∃ o y,
    rust (.swap 0 old (L.writeTimes (Client.marked (times old) c.cells.length i (Client.tick c n)))) = .Swap 0#u8 o y ∧ vV o = old ∧
      vV y = L.writeTimes (Client.marked (times old) c.cells.length i (Client.tick c n)) := by
  have e := times_ok h
  have s := Visits.Twin.small_times (Rec.readTimes_enc (marked_ok (i := i) (Rec.readTimes_ok e) hc.cells.1 (tick_lt c n)))
  exact ⟨_, _, Visits.Twin.rust_sw 0#u8 (by decide) (Visits.Twin.small_times e) s, Visits.Twin.vec_val _, Visits.Twin.vec_val _⟩

/-- The machine gets its list. -/
theorem one_list {a : Whole} {σ} {c : Bl S Z.X} {i ev now cf b p o n y} (hc : a.cfg = some cf) (hb : (a.seats true i).busy = some b)
    (r : Ind.Reads 300 σ.time cf.2 now) (hp : b.pos = .list p o n) (ht : b.todo = .List) (hs : b.swap = none)
    (hm : (a.seats true i).mem = {})
    (e : Client.step (cfgV (completed cf.1)) (a.seats true i).mem (.list p o n) (Ind.plain ev) = y)
    (h₁ : ∀ x, y.2.2 ≠ .header x) (h₂ : ∀ d, timed d (rust y.2.2) = false) :
    Z.one (.step true i ev none now) a σ c =
      pure (([rust y.2.2], { a with seats := put a.seats true i (Visits.landed b now y) },
        { σ with chosen := σ.chosen ++ selected y.2.1 }), c) := by
  rw [one_step hc hb r (by simp [Late, ht, counts])]
  obtain ⟨pos, td, sw, bg, ak, dr, op⟩ := b
  dsimp only at hp ht hs; subst hp ht hs
  rw [hm] at e
  simp only [Ind.perform, Ind.flat_pure', pure_bind, filled, Notes.keep, hm, e, show a.cfg.toList = [cf] by rw [hc]; rfl, List.flatMap_singleton]
  rw [flat_seated h₁]
  simp [Visits.cut, h₂, asks]

theorem give_list {w : Hall Λ} {h} {cl : Clerk} {ev broken now} {a : ℕ → Whole} {σ σ' c c' act a' b p o n}
    (e : Z.one (.step true (3 * h + cl.shelf) ev none now) (a cl.owner) σ c = pure (([act], a', σ'), c')) (ni : inward act = false)
    (hb : ((a cl.owner).seats true (3 * h + cl.shelf)).busy = some b) (hp : b.pos = .list p o n) :
    flat Z.under (give Z.P w h cl ev none broken now) ((a, σ), c) =
      let cl' := cl.plan act ((a'.seats true (3 * h + cl.shelf)).busy.any (·.drawn)) now.val
      let w' : Hall Λ := match (a'.seats true (3 * h + cl.shelf)).busy.map (·.pos) with
        | some (Client.At.dueSwap p) => p.key.elim w fun e =>
          { w with issued := Function.update w.issued (p.now / Z.P + 1) e.key, newest := e.key }
        | _ => w
      pure ((cl'.emit now, w'.set h { cl' with dead := (cl'.emit now).isNone }), (Function.update a cl.owner a', σ'), c') := by
  simp only [give, Ind.flat_bind, under_whole, under_send, e, map_pure, pure_bind, List.head?_cons, drive, ni, Bool.false_eq_true, if_false,
    Ind.flat_pure', Function.update_self, hb, Option.map_some, Option.elim_some, Option.bind_some, hp]
  generalize (a'.seats true (3 * h + cl.shelf)).busy.map (·.pos) = q
  rcases q with _ | q
  · rfl
  cases q <;> rfl

theorem effect_issue {s : Ideal Λ} {h j cm fault b p ref} (hc : s.clients j.owner = some cm) (hp : j.phase = .list) :
    ∃ m, m.lead = cm.2.lead ∧ (s.issue Z.P Z.k ref).clients j.owner = some (cm.1, m) ∧
      (s.effect Z.P Z.k h j cm fault b p).issue Z.P Z.k ref = (s.issue Z.P Z.k ref).effect Z.P Z.k h j (cm.1, m) fault b p := by
  unfold Ideal.issue
  by_cases e : Selects Z.P Z.k s.now.2 (era Z.P s.now.1) ref ∧ s.issued (era Z.P s.now.1 + 1) = none
  · refine ⟨{ cm.2 with kept := cm.2.kept ∧ s.newest = ref }, rfl, by simp only [if_pos e, hc, Option.map_some], ?_⟩
    rw [if_pos e, if_pos (by exact e)]
    simp only [Ideal.effect, Mem.write, hp, ite_self, Ideal.mk.injEq, and_true]
    funext n
    by_cases q : n = j.owner
    · subst q; simp
    · simp [Function.update_of_ne q]
  · exact ⟨cm.2, rfl, by simp only [if_neg e, hc], by rw [if_neg e, if_neg (by exact e)]⟩

/-- The step after a list that was accepted and whose key is issued. -/
theorem list_moves {N w a σ c s σ' zs c' h j cm cl bz o n key url fault b} {now : U64} (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c'))
    (hj : s.jobs h = some j) (hc : s.clients j.owner = some cm) (hp : j.phase = .list) (hcl : w.clerks h = some cl)
    (hb : ((a j.owner).seats true (3 * h + cl.shelf)).busy = some bz) {old}
    (p₁ : ∃ p y, bz.pos = .list p old y) (ul : url.length ≤ 2 ^ 18)
    (ru : rust (.swap 0 old (L.writeTimes (Client.marked (times old) (cfgV (completed cm.1)).cells.length j.cell
      (Client.tick (cfgV (completed cm.1)) cl.began)))) = .Swap 0#u8 o n)
    (ky : ∀ k ∈ key, L.entryOk k = true ∧ k.kind = Z.k.value ∧ w.issued (cl.began / Z.P + 1) = some k.key) :
    Knit Z (N + 18) (w.set h { cl with owner := j.owner, op := 1#u8, todo := .Swap 0#u8 o n, last := cl.began + 3600, stage := .peek, dead := false },
      (Function.update a j.owner { a j.owner with seats := put (a j.owner).seats true (3 * h + cl.shelf) ⟨{}, some { bz with
        pos := .dueSwap { Client.plan (cfgV (completed cm.1)) 1 j.cell cl.began with key := key, url := url }
        todo := .Swap 0#u8 o n, swap := none, asked := now.val }⟩ }, σ), c)
      ((s.effect Z.P Z.k h j cm fault b .peek, σ', Function.update zs h { zs h with key := key, url := url }), c') := by
  obtain ⟨cl', hcl', ow, hu, ha, st, rc, em, t⟩ := K.job hj hc
  cases hcl.symm.trans hcl'
  have b := t.busy (by simp [hp])
  have op : j.op = 1#u8 := Option.some.inj (b.op.symm.trans (by rw [hp]; rfl))
  obtain ⟨bz', hb', bb, td, dr, d⟩ := b.doing (by simp [hp])
  cases hb.symm.trans hb'
  simp only [Doing, hp] at d
  obtain ⟨old', ⟨q₁, -, -⟩, m⟩ := d
  obtain ⟨_, _, p₁⟩ := p₁
  cases p₁.symm.trans q₁
  have hl := t.holds
  have cop : cl.op = 1#u8 := t.same.2.1 ▸ op
  refine K.eff (by omega) hcl ow hu (Hall.set_eq ..) ⟨rfl, rfl⟩ rfl (seats_put t.shelf) ((rc.more (.refl _) (by omega)).seats _)
    (by simpa [Mem.write, hp, Shelf.mem] using em) ⟨⟨rfl, op, t.same.2.2.1, by simp, rfl⟩, rfl, t.shelf,
      ⟨fun _ _ => ?_, fun x => hl.2 (cop ▸ x)⟩, nofun,
      fun o => ⟨(t.once (cop ▸ o)).1, fun u => by have := ((t.once (cop ▸ o)).2 u).1; simp [hp] at this⟩, fun _ => ?_⟩
    (fun i x _ _ _ => staled_none (by rw [hp]; rfl) .. ▸ Spares.seats _) (by decide : ¬ _).elim
  · rw [hl.1 cop (by simp [hp]), Holding, Holding, hp]; dsimp only; decide
  refine ⟨by rw [op]; rfl, b.began, b.shelf, by simp [life, op], b.cell, b.shown, b.due, fun _ => ⟨ul, ky⟩, fun _ => by simp [put_self],
    fun _ => b.none (by rw [hp]; decide), nofun, (by decide : ¬ Within' .peek .unbar .release).elim,
    (by decide : ¬ Within' .peek .mark .barred).elim, nofun, fun _ => ⟨_, congrArg Seat.busy (put_self ..), bb, rfl, fun _ => dr (by rw [hp]; decide), ?_⟩⟩
  exact ⟨old, ⟨rfl, ru.symm, rfl⟩, m.1, m.2.1, m.2.2.1, fun v => by simpa [hp, Phase.reads] using m.2.2.2 v⟩

theorem goes_list : Goes .list := by
  intro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc hp g ad tm
  obtain ⟨cl, now, hcl, ow, hu, ha, st, rc, em, t, b, ⟨op, cop, stg, lv, nw⟩, ⟨nv, rd, nl⟩, fin⟩ := K.refill hj hc hp rfl g ad tm
  refine fin ?_
  obtain ⟨bz, hb, bb, td, dr, d⟩ := b.doing (by simp [hp])
  simp only [Doing, hp] at d
  obtain ⟨old, ⟨p₁, p₂, p₃⟩, m₁, m₂, m₃, m₄⟩ := d
  have l3 : cm.2.lead.val ≤ 3000 := by have := cm.2.lead.isLt; omega
  have er := b.era l3 op lv
  have du := b.due op
  have bg := b.began
  have me := b.mem (by rw [hp]; decide)
  have hd : cl.holds = false := Bool.eq_false_iff.2 fun x => by
    have := (t.holds.1 cop (by simp [hp])).1 x; rw [Holding, hp] at this; revert this; decide
  obtain ⟨y, y₁, y₂, y₃⟩ := listed_same st K.glob.now.2.2.2 K.glob.now.2.2.1 (ad rfl) (i := j.cell) (began := j.began) old
    (L.writeTimes (Client.marked (times old) (cfgV (completed cm.1)).cells.length j.cell (Client.tick (cfgV (completed cm.1)) cl.began)))
    ⟨bg.2, by simpa [Live, life, op] using lv⟩ l3 (bg.1 ▸ ⟨du.1, du.2.1⟩)
  rw [← bg.1] at y₁ y₃
  simp only [answer, if_neg (nl nofun), stg, stageOf, refill]
  rw [← ow] at ha hb me
  rcases y with e | ⟨key, url⟩
  · rw [give_list (one_list (y := Client.stop {} (errV e)) ha hb rd p₁ (p₂.trans Visits.rust_list) p₃ me (by rw [me]; exact y₁) (by intro _ e; cases e) fun _ => by simp [Client.stop, Visits.rust_fail, timed])
      (by simp [Client.stop, Visits.rust_fail, inward]) hb p₁, show Client.step _ _ _ _ = _ from y₂]
    simp only [Client.stop, Visits.rust_fail, Visits.landed, ended, if_true, put_self, Clerk.plan, hd, counts, Clerk.emit, passed,
      Ind.flat_pure', Option.map_none, Bool.false_eq_true, if_false, selected, List.append_nil]
    refine .pure ⟨rfl, ?_⟩
    simp only [ite_self, ow]
    refine K.eff (by omega) hcl ow hu (Hall.set_eq ..) ⟨rfl, rfl⟩ rfl (seats_put t.shelf) ((rc.more (.refl _) (by omega)).seats _)
      (by simpa [Mem.write, hp, Shelf.mem] using em) ⟨⟨rfl, t.same.2.1, t.same.2.2.1, t.same.2.2.2.1, rfl⟩, rfl, t.shelf, ⟨fun _ x => (x rfl).elim, fun _ => rfl⟩,
        fun o => by simp [cop] at o, fun o => ⟨(t.once o).1, fun u => by have := ((t.once o).2 u).1; simp [hp] at this⟩, nofun⟩
      (fun i x _ _ _ => staled_none (by rw [hp]; rfl) .. ▸ Spares.seats _) (by decide : ¬ _).elim
  obtain ⟨o, n, ru, -, -⟩ := rust_mark st.ok m₁ j.cell cl.began
  obtain ⟨ul, ky⟩ := y₃ _ rfl
  rw [give_list (one_list (y := ({}, .dueSwap { Client.plan _ 1 j.cell cl.began with key := key, url := url }, .swap 0 old _)) ha hb rd p₁ (p₂.trans Visits.rust_list) p₃ me (by rw [me]; exact y₁) (by intro _ e; cases e) fun _ => by simp [ru, timed])
    (by simp [ru, inward]) hb p₁, show Client.step _ _ _ _ = _ from y₂]
  simp only [ru, Visits.landed, ended, if_true, put_self, Clerk.plan, counts, Clerk.emit, Ind.flat_pure', Bool.false_eq_true, if_false,
    Option.map_some, hollow]
  refine .pure ⟨rfl, ?_⟩
  have nx : Phase.list.Next .peek (((r.fault = none ∨ Phase.list = .list) ∧ Phase.list.wants (bit Z.P cm.2 j w.now.1 r.jitter) = true) ∧
      (Phase.list = .mark → (s.issued (era Z.P w.now.1 + 1)).isSome = true)) :=
    .inr ⟨by decide, nofun, fun _ => ⟨⟨⟨.inr rfl, by simp [Phase.wants, Phase.swaps]⟩, nofun⟩, rfl⟩⟩
  simp only [ow, cop, writes, show ¬ (0#u8 = 3#u8) by decide, decide_false, Bool.false_eq_true, false_and, if_false, if_true,
    Option.isNone_some]
  rw [ow] at hb
  rw [if_pos nx]
  rcases key with _ | e
  · simp only [selected, Option.toList_none, List.map_nil, List.append_nil]
    exact list_moves (key := none) K hj hc hp hcl hb ⟨_, _, p₁⟩ ul ru nofun
  obtain ⟨k₁, k₂, k₃⟩ := ky e rfl
  obtain ⟨m, ml, mc, eq⟩ := effect_issue (Z := Z) (h := h) (fault := r.fault) (b := bit Z.P cm.2 j w.now.1 r.jitter) (p := .peek) (ref := e.key) hc hp
  have er : era Z.P w.now.1 = cl.began / Z.P := er
  have := list_moves (fault := r.fault) (b := bit Z.P cm.2 j w.now.1 r.jitter) (now := now) (key := some e) (K.issue (er ▸ k₃))
    (by unfold Ideal.issue; dsimp only; split <;> exact hj) mc hp hcl hb ⟨_, _, p₁⟩ ul ru
    (by rintro _ ⟨⟩; exact ⟨k₁, k₂, by simp [er]⟩)
  rw [← eq, er] at this
  have tl : (Client.plan (cfgV (completed cm.1)) 1 j.cell cl.began).till = (cl.began / Z.P + 1 + 1) * Z.P := by
    have := Nat.div_add_mod' cl.began Z.P
    have := K.glob.now.2.2.1
    have := st.period.2
    simp only [Client.plan, Client.till, Client.begun, Client.top, st.period.1, add_mul, env] at *
    omega
  rw [← tl] at this
  exact this

theorem marked_more {d : List ℕ} {n i m} (h : d = [] ∨ d.length = n) (lt : i < n) (no : d[i]? ≠ some m) :
    d.count m < (Client.marked d n i m).count m := by
  rcases h with rfl | rfl
  · exact List.count_pos_iff.2 (List.mem_map.2 ⟨i, List.mem_range.2 lt, if_pos rfl⟩)
  have : Client.marked d d.length i m = d.set i m := List.ext_getElem (by simp [Client.marked]) fun j a b => by
    simp only [Client.marked, List.getElem_map, List.getElem_range, List.getElem_set, eq_comm (a := i)]
    split
    · rfl
    · exact List.getD_eq_getElem _ _ _
  rw [this, List.count_set lt]
  rw [List.getElem?_eq_getElem lt] at no
  simp [show d[i] ≠ m from fun e => no (e ▸ rfl)]

theorem tick_eq {c : Client.Config L} {n t} (p : c.period = Z.P) (e : era Z.P t = n / Z.P) (h : n < 2 ^ 63) : Client.tick c n = tick Z t := by
  have := Nat.div_add_mod' n Z.P
  unfold Client.tick Client.begun tick Client.top; rw [p, e]; omega

open _root_.Classical in
/-- The machine writes its mark. -/
theorem one_mark {a : Whole} {σ} {c : Bl S Z.X} {i ev fault now cf b p o n y} (hc : a.cfg = some cf) (hb : (a.seats true i).busy = some b)
    (r : Ind.Reads 300 σ.time cf.2 now) (hp : b.pos = .dueSwap p) (ht : b.todo = .Swap 0#u8 o n) (hs : b.swap = none)
    (e : Client.step (cfgV (completed cf.1)) (a.seats true i).mem (.dueSwap p)
      (if fault.isSome then .failed .store else .flag (a.dir = vV o)) = y)
    (h₁ : ∀ x, y.2.2 ≠ .header x) (h₂ : ∀ d, timed d (rust y.2.2) = false) :
    Z.one (.step true i ev fault now) a σ c = pure (([rust y.2.2], { a with
      dir := if a.dir = vV o ∧ fault ≠ some false then vV n else a.dir, seats := put a.seats true i (Visits.landed b now y) }, σ), c) := by
  rw [one_step hc hb r (by simp [Late, ht, counts])]
  obtain ⟨pos, td, sw, bg, ak, dr, op⟩ := b
  dsimp only at hp ht hs; subst hp ht hs
  have : Ind.plain (if fault.isSome then .Failed .Store else .Flag (a.dir = bytesV o.val)) =
      (if fault.isSome then .failed .store else .flag (a.dir = vV o)) := by split <;> rfl
  simp only [Ind.perform, reduceCtorEq, if_false, outer, access, if_true, Prod.map, id, Ind.flat_pure', pure_bind, filled, Notes.keep, this, e]
  rw [flat_seated h₁]
  simp [Visits.cut, h₂, asks]
  congr

theorem goes_mark : Goes .mark := by
  intro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc hp g ad tm
  obtain ⟨cl, now, hcl, ow, hu, ha, st, rc, em, t, b, ⟨op, cop, stg, lv, nw⟩, ⟨nv, rd, nl⟩, fin⟩ := K.refill hj hc hp rfl g ad tm
  refine fin ?_
  obtain ⟨bz, hb, bb, td, dr, d⟩ := b.doing (by simp [hp])
  simp only [Doing, hp] at d
  obtain ⟨old, ⟨p₁, p₂, p₃⟩, m₁, m₂, m₃, m₄⟩ := d
  have l3 : cm.2.lead.val ≤ 3000 := by have := cm.2.lead.isLt; omega
  have er : era Z.P w.now.1 = cl.began / Z.P := b.era l3 op lv
  have me := b.mem (by rw [hp]; decide)
  have ho : Holding j := by rw [Holding, hp]; decide
  have hd : cl.holds = true := (t.holds.1 cop (by simp [hp])).2 ho
  obtain ⟨o, n, ru, vo, vn⟩ := rust_mark st.ok m₁ j.cell cl.began
  rw [ru] at p₂
  have tk : Client.tick (cfgV (completed cm.1)) cl.began = tick Z w.now.1 :=
    tick_eq st.period.1 er (by have := K.glob.now.2.2.1; have := b.began; dsimp only [env] at *; omega)
  have bt : bit Z.P cm.2 j w.now.1 r.jitter = j.fresh .marks := by simp only [bit, hp]
  have hit : (a j.owner).dir = vV o ↔ j.fresh .marks = true := by
    have := m₄ lv
    rw [vo]
    split at this <;> rename_i x
    · simp [x, this]
    · exact iff_of_false (fun e => by rw [e] at this; exact lt_irrefl _ this) x
  have ce := b.cell (by simp [op])
  have cs := st.ok.cells.1
  have ok := marked_ok (i := j.cell) (Rec.readTimes_ok (times_ok m₁)) cs (tick_lt (cfgV (completed cm.1)) cl.began)
  have tn : times (vV n) = Client.marked (times old) cm.1.cells.length j.cell (tick Z w.now.1) := by
    rw [vn, times, show Rec.readTimes _ = _ from Rec.readTimes_enc ok, tk, st.cells.1]; rfl
  have up (e : (a j.owner).dir = vV o) : marks Z w.now.1 (a j.owner).dir < marks Z w.now.1 (vV n) := by
    unfold marks; rw [tn, ← vo, ← e]; exact marked_more rc.dir.2.2.1 ce (by rw [e, vo, ← tk]; exact m₃)
  have move (p' cl' z' seat) (own : cl'.owner = j.owner) (tab : Tab' Z (env Z (w, (a, σ), c)) cm.1 cm.2.lead (w.users j.owner)
      { a j.owner with dir := if (a j.owner).dir = vV o ∧ r.fault ≠ some false then vV n else (a j.owner).dir
                       seats := put (a j.owner).seats true (3 * h + cl.shelf) seat } h cl'
      { j with phase := p', fresh := fun r => j.fresh r ∨ j.phase.reads = some r } z') :
      Knit Z (N + 18) (w.set h cl', (Function.update a j.owner { a j.owner with
        dir := if (a j.owner).dir = vV o ∧ r.fault ≠ some false then vV n else (a j.owner).dir
        seats := put (a j.owner).seats true (3 * h + cl.shelf) seat }, σ), c)
        ((s.effect Z.P Z.k h j cm r.fault (j.fresh .marks) p', σ', Function.update zs h z'), c') := by
    have rc := rc.more (.refl _) (Nat.le_add_right N 18)
    refine K.eff (by omega) hcl ow hu (Hall.set_eq ..) ⟨rfl, rfl⟩ own (seats_put t.shelf) ?_ ?_ tab (fun i x _ _ q => ?_)
      fun _ v => K.alone hj ho v
    all_goals by_cases e : (a j.owner).dir = vV o ∧ r.fault ≠ some false
    · simp only [if_pos e]
      refine ⟨⟨by rw [vn]; exact Option.isSome_iff_exists.2 ⟨_, Rec.readTimes_enc ok⟩, ?_, .inr (by dsimp only; rw [tn]; simp [Client.marked]), fun m x => ?_⟩,
        ⟨rc.count.1, rc.count.2.1, rc.count.2.2.1, rc.count.2.2.2.1, rc.count.2.2.2.2.trans (up e.1).le⟩, rc.key, rc.lease, rc.version,
        rc.tokens, rc.few⟩
      · dsimp only; rw [vn]
        exact length_encList_le _ _ 16 8 (by simp [Client.marked]; omega) fun x _ => (length_be 8 x).le
      · dsimp only at x
        rw [tn] at x
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 x
        split
        · rfl
        rw [List.getD_eq_getElem?_getD]
        rcases q : (times old)[i]? with _ | y
        · exact Nat.zero_le _
        · exact rc.dir.2.2.2 y (by rw [e.1, vo]; exact List.mem_of_getElem? q)
    · simp only [if_neg e]; exact rc.seats _
    · rw [if_pos ⟨e.2, fun _ => hit.1 e.1⟩, em]
      simp only [if_pos e, Mem.write, hp, Shelf.mem, Mem.mk.injEq, true_and, and_true]
      funext i
      change _ = decide ((times (vV n))[i.val]? = some (tick Z w.now.1))
      rw [tn]
      by_cases q : i = j.cell
      · simp [q, Client.marked, ce]
      have q' : i.val ≠ j.cell.val := fun x => q (Fin.ext x)
      rw [Function.update_of_ne q]
      change decide ((times (a j.owner).dir)[i.val]? = some (tick Z w.now.1)) = _
      have ln := rc.dir.2.2.1
      rw [e.1, vo] at ln ⊢
      rw [decide_eq_decide]
      by_cases lt : i.val < cm.1.cells.length
      · simp only [Client.marked, List.getElem?_map, List.getElem?_range lt, Option.map_some, if_neg q', List.getD_eq_getElem?_getD]
        rcases (times old)[i.val]? with _ | y <;> simp [tick]
      · rw [List.getElem?_eq_none (by rcases ln with x | x <;> rw [x] <;> first | exact Nat.zero_le _ | omega),
          List.getElem?_eq_none (by simp only [Client.marked, List.length_map, List.length_range]; omega)]
    · rw [if_neg fun x => e ⟨hit.2 (x.2 (by rw [hp]; rfl)), x.1⟩]
      simpa only [if_neg e, Shelf.mem] using em
    · have f (y) (ne : y ≠ .marks) : staled j r.fault (j.fresh .marks) x y = x.fresh y := by simp [staled, hp, Phase.writes, ne.symm]
      exact ⟨rfl, .inr ⟨by simp [staled, hp, Phase.writes, q, e.2, hit.1 e.1], by simp only [if_pos e]; exact up e.1⟩, .inl ⟨rfl, rfl⟩,
        .inl ⟨rfl, f _ nofun⟩, .inl ⟨rfl, f _ nofun⟩, .inl ⟨rfl, f _ nofun⟩⟩
    · have : staled j r.fault (j.fresh .marks) x = x.fresh := funext fun y => by
        have : ¬ (r.fault ≠ some false ∧ (j.phase.swaps = true → j.fresh .marks = true)) :=
          fun x => e ⟨hit.2 (x.2 (by rw [hp]; rfl)), x.1⟩
        simp only [staled, this, false_and, not_false_iff, and_true, Bool.decide_eq_true]
      simp only [if_neg e, this]; exact Spares.seats _
  have stop (x : RErr) (G : Prop) {i : Decidable (Phase.mark.Next .release G)} :
      Knit Z (N + 18) (w.set h { cl with todo := .Fail x, last := cl.began + 3600, stage := .release, dead := false },
      (Function.update a j.owner { a j.owner with
        dir := if (a j.owner).dir = vV o ∧ r.fault ≠ some false then vV n else (a j.owner).dir
        seats := put (a j.owner).seats true (3 * h + cl.shelf) ⟨{}, none⟩ }, σ), c)
        ((s.effect Z.P Z.k h j cm r.fault (j.fresh .marks) (@ite _ (Phase.mark.Next .release G) i .release .idle), σ',
          Function.update zs h { zs h with result := .fail (errV x) }), c') := by
    rw [if_pos (show Phase.mark.Next .release G from .inr ⟨by decide, fun _ => by decide, by simp⟩)]
    refine move _ _ _ _ ow ⟨⟨t.same.1, t.same.2.1, t.same.2.2.1, t.same.2.2.2.1, rfl⟩, rfl, t.shelf,
      ⟨fun _ _ => iff_of_true hd (by rw [Holding]; dsimp only; decide), t.holds.2⟩, fun o => by simp [cop] at o,
      fun o => ⟨(t.once o).1, fun u => by have := ((t.once o).2 u).1; simp [hp] at this⟩, fun _ => ⟨by rw [op]; rfl, b.began, b.shelf,
        by simp [life, op], b.cell, b.shown, b.due, (by decide : ¬ Within' .release .peek .add).elim,
        (by decide : ¬ Within' .release .marks .mark).elim, (by decide : ¬ Within' .release .marks .raise).elim, nofun,
        fun _ => b.lease ho, (by decide : ¬ Within' .release .mark .barred).elim, fun _ => ⟨fun _ => rfl, rfl⟩, fun x => (x rfl).elim⟩⟩
  simp only [answer, if_neg (nl nofun), stg, stageOf, refill, td, p₂, if_true, bt]
  rw [← ow] at ha hb me hit
  have no₁ : ∀ p o y, bz.pos ≠ .list p o y := by rw [p₁]; nofun
  have no₂ : ∀ p k, bz.pos ≠ .keySwap p k := by rw [p₁]; nofun
  have ends (x : RErr) (e : Client.step (cfgV (completed cm.1)) {} bz.pos
      (if r.fault.isSome then .failed .store else .flag ((a cl.owner).dir = vV o) : Ev) = Client.stop {} (errV x)) :=
    give_plain (w := w) (ev := r.ev) (broken := r.broken) (c := c)
      (one_mark (y := Client.stop {} (errV x)) ha hb rd p₁ p₂ p₃ (by rw [me, ← p₁]; exact e)
      (by intro _ e; cases e) fun _ => by simp [Client.stop, Visits.rust_fail, timed]) (by simp [Client.stop, Visits.rust_fail, inward]) hb no₁ no₂
  simp only [Client.stop, Visits.rust_fail, Visits.landed, ended, if_true, put_self, Clerk.plan, hd, counts, Clerk.emit, cop, ow, p₁,
    Bool.false_eq_true, false_and, if_false, Option.isNone_some] at ends
  rw [ow] at hit
  by_cases bad : r.fault.isSome ∨ ¬ j.fresh .marks
  · have : (if r.fault.isSome then .failed .store else .flag ((a j.owner).dir = vV o) : Ev) = .failed .store ∨
        (if r.fault.isSome then .failed .store else .flag ((a j.owner).dir = vV o) : Ev) = .flag false := by
      by_cases x : r.fault.isSome
      · exact .inl (if_pos x)
      · exact .inr (by rw [if_neg x, decide_eq_false fun y => bad.resolve_left x (hit.1 y)])
    rw [if_neg (c := (zs h).key = none ∧ _) (fun x => bad.elim x.2.1 (· x.2.2)), if_pos bad, ends .Store (by rcases this with x | x <;> rw [x] <;> rfl)]
    simp only [ow, cop, hd] at stop
    exact .pure ⟨rfl, stop .Store _⟩
  obtain ⟨fl, fr⟩ : r.fault = none ∧ j.fresh .marks = true := by simpa using bad
  have ev : (if r.fault.isSome then .failed .store else .flag ((a j.owner).dir = vV o) : Ev) = .flag true := by simp [fl, hit.2 fr]
  rcases zk : (zs h).key with _ | e
  · rw [if_pos (c := none = none ∧ _) ⟨rfl, by simp [fl], fr⟩, ends .NoKey (by rw [ev, zk]; rfl)]
    simp only [ow, cop, hd] at stop
    exact .pure ⟨rfl, stop .NoKey _⟩
  obtain ⟨ul, ky⟩ := b.key (by rw [hp]; decide)
  obtain ⟨k₁, k₂, k₃⟩ := ky e zk
  have rr : rust (.read 1) = .Read 1#u8 := Visits.Twin.rust_rd 1#u8
  rw [if_neg (c := some e = none ∧ _) (by simp), if_neg bad, give_plain (one_mark (y := ({}, .keyRead { Client.plan (cfgV (completed cm.1)) 1 j.cell cl.began with
        key := (zs h).key, url := (zs h).url } e, .read 1)) ha hb rd p₁ p₂ p₃
      (by rw [me, ow, ev]; simp [Client.step, Client.orStop, Client.Event.toFlag, Client.needKey, zk, k₂, st.kind, show Dir.entryOk e = true from k₁])
      (by intro _ e; cases e) fun _ => by simp [rr, timed]) (by simp [rr, inward]) hb no₁ no₂]
  simp only [rr, Visits.landed, ended, if_true, put_self, Clerk.plan, counts, Clerk.emit, passed, Ind.flat_pure', Bool.false_eq_true, if_false,
    false_and, ow, cop, hollow, writes, Option.isNone_some]
  refine .pure ⟨rfl, ?_⟩
  have nx : Phase.mark.Next .key (((r.fault = none ∨ Phase.mark = .list) ∧ Phase.mark.wants (bit Z.P cm.2 j w.now.1 r.jitter) = true) ∧
      (Phase.mark = .mark → (s.issued (era Z.P w.now.1 + 1)).isSome = true)) :=
    .inr ⟨by decide, nofun, fun _ => ⟨⟨⟨.inl fl, by simp [Phase.wants, bt, fr]⟩, fun _ => by
      rw [show s.issued = w.issued from K.glob.keys.1, er, show w.issued _ = _ from k₃]; rfl⟩, rfl⟩⟩
  simp only [reduceCtorEq, if_false]
  erw [if_pos nx]
  refine move _ _ _ _ rfl ⟨⟨rfl, op, t.same.2.2.1, by simp, rfl⟩, rfl, t.shelf,
    ⟨fun _ _ => iff_of_true hd (by rw [Holding]; dsimp only; decide), fun x => t.holds.2 (cop ▸ x)⟩, nofun,
    fun o => ⟨(t.once (cop ▸ o)).1, fun u => by have := ((t.once (cop ▸ o)).2 u).1; simp [hp] at this⟩, fun _ => ⟨by rw [op]; rfl, b.began, b.shelf,
      by simp [life, op], b.cell, b.shown, b.due, fun _ => ⟨ul, ky⟩, (by decide : ¬ Within' .key .marks .mark).elim,
      fun _ => b.none (by rw [hp]; decide), nofun, fun _ => b.lease ho, fun _ v => by simpa [hp, Phase.reads] using b.bar (by rw [hp]; decide) v,
      nofun, fun _ => ⟨_, congrArg Seat.busy (put_self ..), bb, rfl, fun _ => dr (by rw [hp]; decide), e, zk, ⟨rfl, rr.symm, rfl⟩, fun _ => ?_⟩⟩⟩
  simp only [if_pos (And.intro (hit.2 fr) (show r.fault ≠ some false by simp [fl]))]
  exact rc.count.2.2.2.2.trans_lt (up (hit.2 fr))

end Sylvanite.Tok.Desk
