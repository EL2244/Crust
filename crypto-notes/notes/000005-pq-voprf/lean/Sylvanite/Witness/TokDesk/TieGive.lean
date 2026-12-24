import Sylvanite.Witness.TokDesk.TieMove
import Sylvanite.Proof.Impl.Tokens.DeskRealCode
/-! The clerk on both sides. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind Tok.Client Function
variable {mac hm} {c : Config L} {h N : ℕ} {t : Tape} {w : St L} {s : Seat L} {T : Back}

abbrev busyAt (T : Back) (h : ℕ) (s : Seat L) := ((T.1.1 s.owner).seats true (3 * h + s.shelf)).busy
def Seen (T : Back) (h : ℕ) (s : Seat L) (now : ℕ) : Prop := Planned s now ∧ ((busyAt T h s).any (·.drawn) = s.drawn ∨ s.todo.ends) ∧
  (busyAt T h s).map (·.pos) = if s.todo.ends then none else some (hollow (erP s.pos))

theorem Unshown.more {N'} (p : Unshown w t N) (l : N ≤ N') : Unshown w t N' :=
  p.frame (h := 0) (fun _ => rfl) rfl (fun _ _ => rfl) (fun _ e => .inr ⟨_, e, rfl, rfl, rfl, rfl⟩) l
theorem Mid.more {N'} (m : Mid c h N t w s T) (l : N ≤ N') : Mid c h N' t w s T :=
  ⟨m.both, m.pure.more l, m.sits, m.kind, fun x e => ⟨(m.token x e).1, (m.token x e).2.1, fun ν => ((m.token x e).2.2 ν).more l⟩⟩

theorem drives (hc : Set' c) (sh : s.shelf < 3) {cf : accept.Config × Fin 3001} (cu : (w.users s.owner).cfg = some cf) (ce : cfgV (completed cf.1) = c)
    (cs : cf.1.sealed = false) {now : U64} (rd : Ind.Reads 300 w.now cf.2 now) (broken) (fuel) (m : Mid c h N t w s T) (n : N + 16 * fuel < 2 ^ 63)
    (sn : Seen T h s now.val) : let o := drive {} c broken now.val fuel (w, s)
    ∃ T', (shows s.todo >>= fun r => flat (Z mac hm).under (Desk.drive s.owner (3 * h + s.shelf) broken now fuel (some r)) T) =
        (fun r => (some r, T')) <$> shows o.2.todo ∧ Mid c h (N + 16 * fuel) t o.1 o.2 T' ∧ Stays (3 * h + s.shelf) w s T o.1 o.2 T' ∧ Seen T' h o.2 now.val ∧
      o.1.issued = w.issued ∧ o.1.newest = w.newest ∧ (o.1.users s.owner).key = (w.users s.owner).key ∧
      (within s.todo = false → o = (w, s)) := by
  induction fuel generalizing w s T N with
  | zero => exact ⟨T, by simp only [Desk.drive, Ind.flat_pure', bind_pure_comp]; rfl, m, .refl, sn, rfl, rfl, rfl, fun _ => rfl⟩
  | succ fuel ih =>
    obtain ⟨r, rp⟩ := m.sits.good.rep hc
    have f := rp.facts false
    simp only [drive]
    split <;> rename_i q
    swap
    · refine ⟨T, ?_, m.more (by omega), .refl, sn, rfl, rfl, rfl, fun _ => rfl⟩
      rw [← bind_pure_comp]
      by_cases v : ∃ x, s.todo = .header x
      · obtain ⟨x, v⟩ := v; simp only [v, shows, bind_map_left]; rfl
      have : shows s.todo = pure r := by rw [← rp.rust]; revert v; cases s.todo <;> first | exact fun _ => rfl | simp
      rw [this, pure_bind, pure_bind, Desk.drive, if_neg (by rw [f.2.2.1]; exact q)]; rfl
    have sw : shows s.todo = pure r := by rw [← rp.rust]; revert q; cases s.todo <;> first | exact fun _ => rfl | nofun
    have ne : s.todo.ends = false := by revert q; cases s.todo <;> first | exact fun _ => rfl | nofun
    obtain ⟨T₁, e₁, m₁, s₁, p₁, d₁, z₁, i₁, k₁⟩ := moves (mac := mac) (hm := hm) hc m (by omega) ne sh cu ce cs failed
      (if broken = some (16 - fuel) ∧ (s.todo matches .random _ | .blind ..) then some false else none) rd
      (fun x => by revert q x; cases s.todo <;> simp [within, raises])
    obtain ⟨w₁, u, ho⟩ : ∃ w₁ u, move {} c w s (event failed) (if broken = some (16 - fuel) ∧ (s.todo matches .random _ | .blind ..) then some false else none) now.val = (w₁, u) := ⟨_, _, rfl⟩
    erw [ho]
    simp only [ho] at e₁ m₁ s₁ p₁ d₁ z₁ i₁ k₁
    have ow := s₁.seat.1; have sf := s₁.seat.2.2.2.2.2.1
    have nl : (∀ p x y, s.pos ≠ .list p x y) ∧ ∀ p k, s.pos ≠ .keySwap p k := by
      have g := m.sits.good
      constructor <;> intros <;> intro e <;> rw [e] at g
      · rw [g.2.2.2.2] at q; cases q
      · obtain ⟨-, -, _, _, -, -, v⟩ := g; rw [v] at q; cases q
    obtain ⟨T₂, e₂, m₂, s₂, n₂, a₂, b₂, c₂, -⟩ := ih (sf ▸ sh) (ow ▸ s₁.clerk.1.trans cu) (s₁.rest.2.2 ▸ rd) m₁ (by omega)
      ⟨p₁, by simpa only [busyAt, ow, sf] using d₁, by simpa only [busyAt, ow, sf] using z₁⟩
    rw [ow, sf] at *
    have i₂ : (w₁.issued, w₁.newest) = (w.issued, w.newest) := by rw [i₁]; unfold ghost; split; exacts [(nl.1 _ _ _ ‹_›).elim, rfl]
    refine ⟨T₂, ?_, by rwa [show N + 16 * (fuel + 1) = N + 16 + 16 * fuel by ring], s₁.trans s₂, n₂, a₂.trans (congrArg (·.1) i₂), b₂.trans (congrArg (·.2) i₂),
      c₂.trans (by rw [k₁]; split; exacts [(nl.2 _ _ ‹_›).elim, rfl]), fun x => by simp [q] at x⟩
    rw [sw, pure_bind, Desk.drive, if_pos (f.2.2.1.trans q), Ind.flat_bind, f.2.2.2.2.1]
    erw [e₁, bind_map_left]
    exact e₂

/-- The clerk and the object of the simulator for `s`. -/
structure Desks (c : Config L) (h : ℕ) (s : Seat L) (cl : Clerk) (a : Whole) : Prop where
  same : cl.owner = s.owner ∧ cl.op.val = s.op ∧ vV cl.site = s.site ∧ cl.started = s.started ∧ cl.shelf = s.shelf ∧ cl.began = s.began ∧
    cl.version = s.version ∧ cl.till = s.till ∧ cl.holds = s.holds
  now : cl.last = s.last ∧ cl.dead = s.dead ∧ cl.stage = s.stage
  small : s.shelf < 3 ∧ s.began < 2 ^ 63
  mem : ∀ i < 3, (a.seats true (3 * h + i)).mem = s.mem ∨ i ≠ s.shelf ∧ (s.started ∧ s.op ≠ 0 ∨ s.mem.shown)
  kind : Kinded s ∧ (s.op = 0 → s.holds = false ∧ (s.stage = .idle ∨ s.stage = .pass))
  busy : s.stage ≠ .idle → cl.todo = rust (erA s.todo) ∧ Sits c s (a.seats true (3 * h + s.shelf)) ∧
    (s.stage ≠ .release → s.todo.ends = false) ∧ (s.started ∧ s.op ≠ 0 ∨ s.mem.shown)

structure World (N : ℕ) (w : St L) (t : Tape) (g : Hall lists) (T : Back) : Prop where
  users : ∀ n, (g.users n).cfg = (w.users n).cfg ∧ (g.users n).lease = (w.users n).lease ∧ (g.users n).bar = (w.users n).bar ∧ (g.users n).key = (w.users n).key
  rest : g.count = w.count ∧ g.now = (w.now, ()) ∧ g.issued = w.issued ∧ g.newest = w.newest ∧ w.now < 2 ^ 62
  both : Both w T
  pure : Unshown w t N
  valid : ∀ n c, (w.users n).cfg = some c → valid c.1 ∧ True ∧ c.2.val ≤ 600
  blank : ∀ n, (w.users n).cfg = none → w.users n = {}
  free : ∀ h, w.seats h = none → g.clerks h = none ∧ ∀ n, ∀ i < 3, ((T.1.1 n).seats true (3 * h + i)).mem = {}
  seats : ∀ h s, w.seats h = some s → ∃ cl c, g.clerks h = some cl ∧ (w.users s.owner).cfg = some c ∧
    Desks (cfgV (completed c.1)) h s cl (T.1.1 s.owner)

theorem Both.set (b : Both w T) (h s) : Both (w.set h s) T := ⟨b.1, b.2.1, b.2.2, b.2.3, b.2.4, b.2.5, b.2.6, b.2.7⟩
theorem Both.unset {s} (b : Both (w.set h s) T) : Both w T := ⟨b.1, b.2.1, b.2.2, b.2.3, b.2.4, b.2.5, b.2.6, b.2.7⟩

theorem valid_set {c : accept.Config} (v : valid c) : Set' (cfgV (completed c)) ∧ c.sealed = false ∧ settings L c = cfgV (completed c) ∧
    c.period.val = day ∧ c.window.val = 604800 := by
  simp only [valid, decide_eq_true_eq] at v
  obtain ⟨-, ⟨a, b⟩, -, e, f⟩ := v
  obtain ⟨-, p, q, r⟩ := admitted_ok f
  refine ⟨⟨p, q, r.trans b⟩, b, ?_, e, a⟩
  rw [settings, ← q]; unfold completed; cases (val (kind.kind c.kind.value)).join <;> rfl

noncomputable def dr (o : Option Out) (t : Tape) : Toy (Option Out × Tape) := Prod.fst <$> flat (σ := Unit) nofun (dress o t) ()
variable {g : Hall lists} {H : Empty → Unit}

/-- Object `h` has changed. -/
theorem World.set {N' t' w' s' T' g' cl' cf} (W : World N (w.set h s) t g T) (i) (st : Stays i w s T w' s T') (ow : Seat.owner s' = s.owner) (ih : i / 3 = h)
    (cu : (w.users s.owner).cfg = some cf) (b : Both w' T') (p : Unshown (w'.set h s') t' N')
    (d : Desks (cfgV (completed cf.1)) h s' cl' (T'.1.1 s.owner))
    (u : ∀ n, (g'.users n).cfg = (g.users n).cfg ∧ (g'.users n).lease = (g.users n).lease ∧ (g'.users n).bar = (g.users n).bar ∧ (g'.users n).key = (w'.users n).key)
    (r : g'.count = g.count ∧ g'.now = g.now ∧ g'.issued = w'.issued ∧ g'.newest = w'.newest) (k : g'.clerks = update g.clerks h (some cl')) :
    World N' (w'.set h s') t' g' T' := by
  have cf' (n) : (w'.users n).cfg = (w.users n).cfg ∧ (w'.users n).lease = (w.users n).lease ∧ (w'.users n).bar = (w.users n).bar := by
    by_cases e : n = s.owner
    exacts [e ▸ st.clerk, (st.others n e).1 ▸ ⟨rfl, rfl, rfl⟩]
  have tb (n j) (e : j / 3 ≠ h) : (T'.1.1 n).seats true j = (T.1.1 n).seats true j := by
    by_cases x : n = s.owner
    exacts [x ▸ st.tabs j fun y => e (y ▸ ih), by rw [(st.others n x).2]]
  refine ⟨fun n => ?_, ⟨r.1.trans (W.rest.1.trans st.rest.2.1.symm), r.2.1.trans (st.rest.2.2 ▸ W.rest.2.1 :), r.2.2.1, r.2.2.2, (st.rest.2.2 ▸ W.rest.2.2.2.2 :)⟩,
    b.set .., p, fun n c e => W.valid n c ((cf' n).1 ▸ e :), fun n e => ?_, fun j e => ?_, fun j x e => ?_⟩
  · have := W.users n; have := u n; have := cf' n; simp_all [St.set]
  · have ne : n ≠ s.owner := by rintro rfl; cases cu.symm.trans ((cf' _).1.symm.trans e)
    exact (st.others n ne).1.trans (W.blank n ((cf' n).1.symm.trans e))
  · have ne : j ≠ h := by rintro rfl; simp [St.set] at e
    simp only [St.set, update_of_ne ne, st.rest.1] at e
    obtain ⟨a, b⟩ := W.free j (by simpa [St.set, update_of_ne ne] using e)
    exact ⟨by rw [k, update_of_ne ne, a], fun n i l => by rw [tb _ _ (by omega)]; exact b n i l⟩
  · by_cases q : j = h
    · subst q
      simp only [St.set, update_self, Option.some.injEq] at e; subst e
      exact ⟨cl', cf, by rw [k, update_self], ow ▸ (cf' _).1.trans cu, ow ▸ d⟩
    simp only [St.set, update_of_ne q, st.rest.1] at e
    obtain ⟨cl, c, a, b, d⟩ := W.seats j x (by simpa [St.set, update_of_ne q] using e)
    refine ⟨cl, c, by rw [k, update_of_ne q, a], (cf' _).1.trans b, d.same, d.now, d.small, fun i l => ?_, d.kind, fun y => ?_⟩
    · rw [tb _ _ (by omega)]; exact d.mem i l
    · rw [tb _ _ (by have := d.small.1; omega)]; exact d.busy y

theorem told_eq (hc : Set' c) (gd : Good c s.opened s.pos s.todo) (n : ∀ x, s.todo ≠ .header x) (now) :
    told false now s = passed (s.last - now) (rust (erA s.todo)) ∧ ∀ t, dr (told false now s) t = pure (told false now s, t) := by
  obtain ⟨r, rp⟩ := gd.rep hc
  rw [rp.rust]; unfold told
  generalize s.todo = a at *
  cases rp <;> first | exact ⟨rfl, fun _ => rfl⟩ | exact (n _ rfl).elim | skip
  rename_i u f b k l
  dsimp only
  split <;> exact ⟨rfl, fun _ => by simp only [dr, dress, Bool.false_eq_true, if_false, Nat.add_zero, if_pos l]; rfl⟩

theorem emit_eq {cl a} (hc : Set' c) (d : Desks c h s cl a) (gd : Good c s.opened s.pos s.todo) (td : cl.todo = rust (erA s.todo)) (n : ∀ x, s.todo ≠ .header x) (now : U64) :
    cl.emit now = s.emit {} now.val ∧ ∀ t, dr (s.emit {} now.val) t = pure (s.emit {} now.val, t) := by
  have := told_eq hc gd n now.val
  unfold Clerk.emit Seat.emit
  rw [d.now.2.2, td, d.now.1]
  cases s.stage <;> first | exact ⟨rfl, fun _ => rfl⟩ | exact ⟨this.1.symm, this.2⟩

def Ends (N : ℕ) (w : St L) (o : Option Out × Tape) (y : (Option Out × Hall lists) × Back) : Prop := o.1 = y.1.1 ∧ World N w o.2 y.1.2 y.2

/-- The end of a step: the clerk plans, and a token gets its nonce. -/
theorem finishes {cl : Clerk} {cf w' s' T' dw} {g' : Hall lists} {now : U64} (W : World N (w.set h s) t g T) (cu : (w.users s.owner).cfg = some cf) (i) (ih : i / 3 = h)
    (st : Stays i w s T w' s T') (ow : Seat.owner s' = s.owner) {N'} (m : Mid (cfgV (completed cf.1)) h N' t w' s' T') (pl : Planned s' now.val) (hd : dw = s'.drawn ∨ s'.todo.ends)
    (sm : cl.owner = s'.owner ∧ cl.op.val = s'.op ∧ vV cl.site = s'.site ∧ cl.started = s'.started ∧ cl.shelf = s'.shelf ∧ cl.began = s'.began ∧
      cl.version = s'.version ∧ cl.till = s'.till ∧ cl.holds = s'.holds) (sl : s'.shelf < 3 ∧ s'.began < 2 ^ 63) (ho : s'.op = 0 → s'.holds = false)
    (me : ∀ i < 3, ((T'.1.1 s.owner).seats true (3 * h + i)).mem = s'.mem ∨ i ≠ s'.shelf ∧ (s'.started ∧ s'.op ≠ 0 ∨ s'.mem.shown))
    (up : (s'.op = 0 → s'.todo.ends = false) → s'.started ∧ s'.op ≠ 0 ∨ s'.mem.shown)
    (u : ∀ n, (g'.users n).cfg = (g.users n).cfg ∧ (g'.users n).lease = (g.users n).lease ∧ (g'.users n).bar = (g.users n).bar ∧ (g'.users n).key = (w'.users n).key)
    (r : g'.count = g.count ∧ g'.now = g.now ∧ g'.issued = w'.issued ∧ g'.newest = w'.newest ∧ ∀ x, update g'.clerks h x = update g.clerks h x)
    (bar : Bool) (hb : bar → s'.op = 3 ∧ s'.todo = .readW) :
    let f (s : Seat L) : Seat L := if bar then { s with stage := .barring } else s
    let f' (c : Clerk) : Clerk := if bar then { c with stage := .barring } else c
    Lf H (Ends N' (finish {} h now.val (w', f s')).2) (dr (finish {} h now.val (w', f s')).1 t)
      ((fun x => let c := f' (cl.plan x dw now.val); let o := c.emit now; ((o, g'.set h { c with dead := o.isNone }), T')) <$> shows s'.todo) := by
  intro f f'
  have hc := (valid_set (W.valid _ _ cu).1).1
  obtain ⟨r', rp⟩ := m.sits.good.rep hc
  have fa := rp.facts s'.drawn
  have o1 : cl.op = 1#u8 ↔ s'.op = 1 := by rw [← sm.2.1]; exact ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  have fin (x : machine.Action) (t' : Tape) (dead : Bool) (p : Unshown (w'.set h s') t' N') (hx : x = r' ∨ ∃ y v, s'.todo = .header y ∧ x = .Header v) :
      Desks (cfgV (completed cf.1)) h { f s' with dead } { f' (cl.plan x dw now.val) with dead } (T'.1.1 s.owner) ∧
      World N' (w'.set h { f s' with dead }) t' (g'.set h { f' (cl.plan x dw now.val) with dead }) T' := by
    have q : (cl.plan x dw now.val).last = s'.last ∧ (cl.plan x dw now.val).stage = s'.stage := by
      rw [pl.1, pl.2]
      simp only [Clerk.plan, o1, sm.2.2.2.2.2.1, sm.2.2.2.2.2.2.2.2]
      rcases hx with rfl | ⟨y, v, e, rfl⟩
      · rw [fa.2.1]
        refine ⟨?_, ?_⟩
        · rcases hd with e | e
          · rw [e]
          · revert e; cases s'.todo <;> simp [raises, Action.ends]
        · generalize s'.todo = a at rp
          cases rp <;> try rfl
          · rename_i o; rcases o with rfl | rfl | rfl <;> simp
          · simp
      · simp [e, counts, raises]
    have k0 : s'.op = 0 → s'.stage = .idle ∨ s'.stage = .pass := fun z => by
      have gd := m.sits.good
      rw [pl.2]
      rcases m.kind.1 z with e | e
      · rw [e] at gd; revert gd; cases s'.todo <;> simp [Good, ho z]
      · cases q : s'.pos <;> rw [q] at e gd <;> first | exact e.elim | skip
        · simp [show s'.todo = .readW from gd]
        · obtain ⟨_, _, e, -⟩ := gd; simp [e, z]
    have bz : s'.stage ≠ .idle → x = rust (erA s'.todo) ∧ (s'.stage ≠ .release → s'.todo.ends = false) ∧ (s'.started ∧ s'.op ≠ 0 ∨ s'.mem.shown) := fun z => by
      have e : s'.stage ≠ .release → s'.todo.ends = false := fun y => by
        rw [pl.2] at z y; revert z y; cases s'.todo <;> simp [Action.ends]
      refine ⟨?_, e, ?_⟩
      · rcases hx with rfl | ⟨y, v, e, rfl⟩
        · exact rp.rust.symm
        · by_cases o : s'.op = 0
          · rw [pl.2, e] at z; simp [ho o] at z
          · exact ((m.kind.2 o).2 _ e).elim
      · exact up fun o => e (by rcases k0 o with y | y <;> simp [y])
    have D : Desks (cfgV (completed cf.1)) h { f s' with dead } { f' (cl.plan x dw now.val) with dead } (T'.1.1 s.owner) := by
      cases bar
      · exact ⟨sm, ⟨q.1, rfl, q.2⟩, sl, me, ⟨⟨m.kind.1, m.kind.2, m.kind.3⟩, fun z => ⟨ho z, k0 z⟩⟩, fun z =>
          ⟨(bz z).1, ow ▸ ⟨m.sits.good, m.sits.mem, m.sits.busy⟩, (bz z).2⟩⟩
      · obtain ⟨a, b⟩ := hb rfl
        have z : s'.stage ≠ .idle := by rw [pl.2, b]; nofun
        exact ⟨sm, ⟨q.1, rfl, rfl⟩, sl, me, ⟨⟨m.kind.1, m.kind.2, m.kind.3⟩, fun z => by simp [f, a] at z⟩, fun _ =>
          ⟨(bz z).1, ow ▸ ⟨m.sits.good, m.sits.mem, m.sits.busy⟩, fun _ => by simp [f, b, Action.ends], (bz z).2.2⟩⟩
    refine ⟨D, W.set i st (by cases bar <;> exact ow) ih cu m.both
      (p.frame (h := h) (fun _ => rfl) rfl (fun j e => by simp [St.set, update_of_ne e]) (fun z e => .inr ⟨s', by simp [St.set], ?_⟩) le_rfl) D u
      ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩ (r.2.2.2.2 _)⟩
    simp only [St.set, update_self, Option.some.injEq] at e; subst e; cases bar <;> exact ⟨rfl, rfl, rfl, rfl⟩
  by_cases v : ∃ x, s'.todo = .header x
  · obtain ⟨x, v⟩ := v
    obtain ⟨a, b, p⟩ := m.token x v
    have o : s'.op = 0 := by_contra fun o => (m.kind.2 o).2 _ v
    obtain rfl : bar = false := by cases bar; exacts [rfl, by rw [(hb rfl).1] at o; cases o]
    have gd : CO x := by
      have gd := m.sits.good; rw [v] at gd
      revert gd; cases s'.pos <;> simp [Good]
    have sg : s'.stage = .idle := by rw [pl.2, v]; simp [ho o]
    have e : s'.emit {} now.val = some (.header (code x)) := by simp only [Seat.emit, sg, told, v]; rfl
    simp only [finish, f, Bool.false_eq_true, if_false, e, v, shows, dr, dress, (hv_val gd b 0).2, nonce, a, Option.elim, Ind.flat_map, Functor.map_map]
    erw [Ind.flat_coin, Functor.map_map, ← bind_pure_comp, ← bind_pure_comp]
    refine Lf.same _ fun ν _ => Lf.pure ?_
    have z := fin (.Header (hv x ν)) _ false (p ν) (.inr ⟨x, _, v, rfl⟩)
    have y : (cl.plan (.Header (hv x ν)) dw now.val).emit now = some (.header (written (code x) (List.ofFn ν))) := by
      rw [Clerk.emit, show (cl.plan (.Header (hv x ν)) dw now.val).stage = .idle from z.1.now.2.2.trans sg, ← (hv_val gd b ν).1]; rfl
    exact ⟨y.symm, by simp only [f', Bool.false_eq_true, if_false, y]; simpa only [f, f', v, Bool.false_eq_true, if_false, Option.isNone_some] using z.2⟩
  · have n : ∀ x, s'.todo ≠ .header x := fun x e => v ⟨x, e⟩
    have : shows s'.todo = pure r' := by rw [← rp.rust]; revert n; cases s'.todo <;> first | exact fun _ => rfl | simp
    have z := fun d => fin r' t d m.pure (.inl rfl)
    have y := emit_eq hc (z false).1 (by cases bar <;> exact m.sits.good) (by cases bar <;> exact rp.rust.symm) (by cases bar <;> exact n) now
    rw [this, map_pure]
    erw [y.2]
    refine Lf.pure ⟨y.1.symm, ?_⟩
    have y' : (f' (cl.plan r' dw now.val)).emit now = (f s').emit {} now.val := y.1
    simp only [y']; exact (z _).2

theorem cut_list (s : Seat L) (m p x y e now) : within (cutB s (Client.step c m (.list p x y) e) now).2.2 = false := by
  unfold cutB; split
  · rfl
  · simp only [Client.step, orStop, Client.listed]; (repeat' split) <;> rfl

/-- What `give` notes for `look`. -/
def noted (g : Hall lists) (n : ℕ) (todo : machine.Action) (key : Bytes) (fault : Option Bool) (p q : Option Pos) : Hall lists :=
  match p, q with
  | some (.list ..), some (.dueSwap p) => p.key.elim g fun e =>
      { g with issued := Function.update g.issued (p.now / day + 1) e.key, newest := e.key }
  | some (.keySwap _ e), _ => match todo with
    | .Swap _ old _ => if key = vV old ∧ fault ≠ some false then g.store n { g.users n with key := e.key } else g
    | _ => g
  | _, _ => g

theorem noted_eq {o p a r} (gd : Good c o p a) (rp : Rep a r) (n fault) (rec : ℕ → Bytes) (q : Ps) (en : Bool) (he : en → q = .idle) :
    let g' := noted g n r (rec 1) fault (some (hollow (erP p))) (if en then none else some (hollow (erP q)))
    (∀ i, (g'.users i).cfg = (g.users i).cfg ∧ (g'.users i).lease = (g.users i).lease ∧ (g'.users i).bar = (g.users i).bar ∧
      (g'.users i).key = if i = n then (match (generalizing := false) p, a with
        | .keySwap _ k, .swap r x _ => if rec r = x ∧ fault ≠ some false then some k.key else (g.users n).key
        | _, _ => (g.users n).key) else (g.users i).key) ∧
    g'.count = g.count ∧ g'.now = g.now ∧ g'.clerks = g.clerks ∧ (g'.issued, g'.newest) = ghost p q (g.issued, g.newest) := by
  have k (i) : (g.users i).key = if i = n then (g.users n).key else (g.users i).key := by split <;> simp [*]
  cases p
  case list =>
    cases en
    · cases q <;> try exact ⟨fun i => ⟨rfl, rfl, rfl, k i⟩, rfl, rfl, rfl, rfl⟩
      rename_i z; simp only [noted, erP, At.map, hollow, ghost, Bool.false_eq_true, if_false]
      cases z.key <;> exact ⟨fun i => ⟨rfl, rfl, rfl, k i⟩, rfl, rfl, rfl, rfl⟩
    · rw [he rfl]; exact ⟨fun i => ⟨rfl, rfl, rfl, k i⟩, rfl, rfl, rfl, rfl⟩
  case keySwap =>
    obtain ⟨-, -, x, y, -, -, rfl⟩ := gd
    generalize e : (Action.swap 1 x y : Act) = a at rp
    cases rp <;> simp only [reduceCtorEq, Action.swap.injEq] at e
    obtain ⟨e, rfl, rfl⟩ := e
    simp only [noted, erP, At.map, hollow, ghost, ← e]
    split
    · refine ⟨fun i => ?_, rfl, rfl, rfl, rfl⟩
      by_cases z : i = n <;> simp [Hall.store, z]
    · exact ⟨fun i => ⟨rfl, rfl, rfl, k i⟩, rfl, rfl, rfl, rfl⟩
  all_goals exact ⟨fun i => ⟨rfl, rfl, rfl, k i⟩, rfl, rfl, rfl, rfl⟩

theorem Good.ended {o p a} (g : Good c o p a) (e : a.ends) : p = .idle := by
  cases p <;> first | rfl | exact g.elim | (simp only [Good] at g; exfalso; revert e; simp only [Bool.not_eq_true, imp_false]; (repeat' obtain ⟨_, g⟩ := g) <;> first | rfl | (subst_vars; rfl))

theorem give_flat {cl : Clerk} {ev fault broken now T₂} {d : Toy machine.Action} {n i} (hn : cl.owner = n) (hi : 3 * h + cl.shelf = i)
    (e : (flat (Z mac hm).under (send n (.step true i ev fault now)) T >>= fun o => flat (Z mac hm).under (Desk.drive n i broken now 17 o.1) o.2) =
      (fun r => (some r, T₂)) <$> d) : flat (Z mac hm).under (Desk.give day g h cl ev fault broken now) T =
    (fun x => let c := cl.plan x (((T₂.1.1 n).seats true i).busy.any (·.drawn)) now.val; let o := c.emit now
      ((o, (noted g n cl.todo (T.1.1 n).key fault (((T.1.1 n).seats true i).busy.map (·.pos)) (((T₂.1.1 n).seats true i).busy.map (·.pos))).set h
        { c with dead := o.isNone }), T₂)) <$> d := by
  subst hn hi
  have uw (n) (T : Back) : flat (Z mac hm).under (whole n) T = pure (T.1.1 n, T) := rfl
  simp only [Desk.give, Ind.flat_bind, uw, pure_bind]
  rw [e, bind_map_left, ← bind_pure_comp]
  rfl

theorem gives {cl : Clerk} {cf} (W : World N (w.set h s) t (g.set h cl) T) (n : N + 288 < 2 ^ 63) (cu : (w.users s.owner).cfg = some cf)
    (sg : s.stage ≠ .idle ∧ s.stage ≠ .release) {now : U64} (rd : Ind.Reads 300 w.now cf.2 now) (lt : now.val ≤ s.last) (ev fault broken) :
    let o := give {} (cfgV (completed cf.1)) w h s (event ev) fault broken now.val
    Lf H (Ends (N + 288) o.2) (dr o.1 t) (flat (Z mac hm).under (Desk.give day g h cl ev fault broken now) T) := by
  obtain ⟨cl', cf', a, b, d⟩ := W.seats h s (by simp [St.set])
  obtain rfl : cl = cl' := by simpa [Hall.set] using a
  obtain rfl : cf = cf' := Option.some.inj (cu.symm.trans b)
  obtain ⟨hc, cs, -⟩ := valid_set (W.valid _ _ cu).1
  obtain ⟨td, si, ne, up⟩ := d.busy sg.1
  have ne := ne sg.2
  have m : Mid _ h N t w s T := ⟨W.both.unset, W.pure, si, d.kind.1, fun x e => by rw [e] at ne; cases ne⟩
  obtain ⟨T₁, e₁, m₁, s₁, p₁, d₁, z₁, i₁, k₁⟩ := moves (mac := mac) (hm := hm) hc m (by omega) ne d.small.1 cu rfl cs ev fault rd fun _ => lt
  obtain ⟨w₁, u, ho⟩ : ∃ w₁ u, move {} (cfgV (completed cf.1)) w s (event ev) fault now.val = (w₁, u) := ⟨_, _, rfl⟩
  have nw : ∀ p x y, s.pos = .list p x y → within u.todo = false := fun p x y e => by
    obtain ⟨e', w', s', h'⟩ : ∃ e w' s', perform {} w s (event ev) fault now.val = (e, w', s') := ⟨_, _, _, rfl⟩
    obtain rfl := (congrArg (·.2) ((move_eq h').symm.trans ho) :)
    rw [show (Seat.enter {} _ _ _).todo = _ from congrArg (·.2.2) (entered ..).1, e]
    exact cut_list ..
  simp only [ho] at e₁ m₁ s₁ p₁ d₁ z₁ i₁ k₁
  have ow := s₁.seat.1; have sf := s₁.seat.2.2.2.2.2.1
  obtain ⟨T₂, e₂, m₂, s₂, n₂, a₂, b₂, c₂, x₂⟩ := drives (mac := mac) (hm := hm) hc (sf ▸ d.small.1) (ow ▸ s₁.clerk.1.trans cu) rfl cs (s₁.rest.2.2 ▸ rd) broken 17 m₁ (by omega)
    ⟨p₁, by simpa only [busyAt, ow, sf] using d₁, by simpa only [busyAt, ow, sf] using z₁⟩
  obtain ⟨w₂, v, hv⟩ : ∃ w₂ v, drive {} (cfgV (completed cf.1)) broken now.val 17 (w₁, u) = (w₂, v) := ⟨_, _, rfl⟩
  simp only [hv, ow, sf] at e₂ m₂ s₂ n₂ a₂ b₂ c₂ x₂
  have st := s₁.trans s₂
  have q := st.seat
  simp only [give, ho, hv]
  rw [give_flat d.same.1 (congrArg _ d.same.2.2.2.2.1) (by rw [e₁, bind_map_left]; exact e₂)]
  obtain ⟨bz, hb, b₁, -⟩ := si.busy ne
  obtain ⟨r, rp⟩ := si.good.rep hc
  have z₂ := n₂.2.2
  simp only [busyAt, q.1, q.2.2.2.2.2.1] at z₂
  obtain ⟨nu, n₁, n₃, n₄, n₅⟩ := noted_eq (g := g) si.good rp s.owner fault (w.users s.owner).records v.pos v.todo.ends m₂.sits.good.ended
  rw [← z₂, ← b₁, ← (m.both.1 _).key, ← rp.rust, ← td, show some bz.pos = ((T.1.1 s.owner).seats true (3 * h + s.shelf)).busy.map (·.pos) by rw [hb]; rfl] at nu n₁ n₃ n₄ n₅
  refine finishes (bar := false) (g' := noted g s.owner cl.todo _ fault _ _) W cu _ (by have := d.small.1; omega) ⟨st.rest, st.others, st.clerk, st.tabs, by simp⟩ q.1 (N' := N + 288) m₂ n₂.1 (by simpa only [busyAt, q.1, q.2.2.2.2.2.1] using n₂.2.1)
    (by simp only [q]; exact d.same) (by simp only [q]; exact d.small) (by simp only [q]; exact fun z => (d.kind.2 z).1) (fun i l => ?_)
    (fun _ => by simp only [q]; exact up) (fun i => ?_) ?_ nofun
  · by_cases e : i = s.shelf
    · have := m₂.sits.mem; rw [q.1, q.2.2.2.2.2.1] at this; exact .inl (e ▸ this)
    · exact .inr ⟨by rw [q.2.2.2.2.2.1]; exact e, by simp only [q]; exact up⟩
  · refine ⟨(nu i).1, (nu i).2.1, (nu i).2.2.1, (nu i).2.2.2.trans ?_⟩
    split <;> rename_i e
    · rw [e, c₂, k₁, show (g.users s.owner).key = _ from (W.users s.owner).2.2.2]; rfl
    · rw [(st.others i e).1]; exact (W.users i).2.2.2
  · have : ghost s.pos v.pos (g.issued, g.newest) = (w₂.issued, w₂.newest) := by
      rw [a₂, b₂, i₁, show g.issued = _ from W.rest.2.2.1, show g.newest = _ from W.rest.2.2.2.1]
      cases e : s.pos <;> try rfl
      rw [(Prod.mk.inj (x₂ (nw _ _ _ e))).2]; rfl
    rw [this] at n₅
    exact ⟨n₁, n₃, (Prod.mk.inj n₅).1, (Prod.mk.inj n₅).2, fun x => by rw [n₄]; simp [Hall.set]⟩

end Sylvanite.Tok.Desk.Weak
