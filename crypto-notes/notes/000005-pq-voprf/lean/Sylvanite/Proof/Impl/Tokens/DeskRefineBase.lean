import Sylvanite.Proof.Impl.Tokens.DeskRefineRel
/-! Frames: what a step of one object leaves of the relation for the others. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)

set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

/-- The simulator of one client over the OPRF. -/
noncomputable abbrev Ctx.one (Z : Ctx S Λ) (i : In) (a : Whole) (σ : Ind.Notes) (c : Bl S Z.X) :=
  flat (core Z.X false Z.r) (simulate (M := rom Q R) (Leak := Leak) Z.l 300 (fun _ => True) Z.code Z.k Z.X.one Z.short Z.mac i a σ) c

theorem under_send (n i) (a : ℕ → Whole) (σ : Ind.Notes) (c : Bl S Z.X) : flat Z.under (send n i) ((a, σ), c) =
    (fun o => (o.1.1.head?, (Function.update a n o.1.2.1, o.1.2.2), o.2)) <$> Z.one i (a n) σ c := by
  unfold send
  erw [Ind.flat_map, Ind.flat_call]
  simp only [Ctx.under, Tok.Ind.right, stack, Simulator.ideal, Ind.simulator]
  erw [if_pos trivial, Ind.flat_map, Ind.flat_map, Functor.map_map, Functor.map_map, Functor.map_map]
  rfl

theorem under_whole (n) (a : ℕ → Whole) (σ : Ind.Notes) (c : Bl S Z.X) :
    flat Z.under (whole n) ((a, σ), c) = pure (a n, (a, σ), c) := rfl

theorem reading_val {t a j : ℕ} (h : t + a + j < 2 ^ 64) : (reading t a j).val = t + a + j := by
  simp only [reading, UScalar.val]; exact Nat.mod_eq_of_lt h

/-- Lists have selected one key for each period. -/
theorem Globe.whole {w σ c s σ' c'} (g : Globe Z w σ c s σ' c') : ¬ Split σ.chosen := fun ⟨_, _, _, a, b, n⟩ => by
  obtain ⟨m, rfl, x⟩ := (g.chosen ..).1 a
  obtain ⟨m', e, y⟩ := (g.chosen ..).1 b
  obtain rfl : m = m' := by have := Nat.eq_of_mul_eq_mul_right (by have := Z.sound.2.2.2.1; omega) e; omega
  exact n (Option.some.inj (x.symm.trans y))

/-- More keys are validated or issued; the time is the same. -/
structure Env.Le (e e' : Env) : Prop where
  t : e'.t = e.t
  issued : ∀ m r, e.issued m = some r → e'.issued m = some r
  held : ∀ r, e.held r → e'.held r

theorem Env.Le.refl (e : Env) : e.Le e := ⟨rfl, fun _ _ x => x, fun _ x => x⟩

theorem Records.more {e e' N N' c lead u a} (h : Records Z e N c lead u a) (l : e.Le e') (n : N ≤ N') : Records Z e' N' c lead u a :=
  ⟨l.t ▸ h.dir, l.t ▸ h.count, ⟨h.key.1, fun r x => let ⟨⟨m, p⟩, s, t⟩ := h.key.2 r x; ⟨⟨m, l.issued _ _ p⟩, l.held _ s, t⟩⟩,
    l.t ▸ h.lease, fun s => (h.version s).trans n,
    fun s x y => let ⟨p, q, m, a, b, d, r, f, g⟩ := h.tokens s x y; ⟨p, q, m, a, b, l.t ▸ d, r, l.issued _ _ f, g⟩, h.few⟩

/-- What the step of another object of the client may do. -/
structure Spares (e : Env) (u u' : Shelf) (a a' : Whole) (j : Job) (f : Rec → Bool) : Prop where
  no : a'.no = a.no
  dir : a'.dir = a.dir ∧ f .marks = j.fresh .marks ∨ f .marks = false ∧ marks Z e.t a.dir < marks Z e.t a'.dir
  own : a'.count = a.count ∧ a'.key = a.key ∨ ¬ (Holding j ∧ Live e.t j)
  lease : u'.lease = u.lease ∧ f .lease = j.fresh .lease ∨ f .lease = false ∧ u.lease.1 < u'.lease.1 ∧ ¬ (Holding j ∧ Live e.t j)
  bar : u'.bar = u.bar ∧ f .bar = j.fresh .bar ∨ u'.bar = true ∧ f .bar = false ∨ ¬ (Holding j ∧ Live e.t j)
  wallet : a'.stock j.shelf = a.stock j.shelf ∧ f .wallet = j.fresh .wallet ∨
    f .wallet = false ∧ (a.stock j.shelf).version < (a'.stock j.shelf).version

theorem Snap.spared {f f' old s s'} (h : Snap f old s) (w : s' = s ∧ f' = f ∨ f' = false ∧ s.version < s'.version) :
    Snap f' old s' := by
  rcases w with ⟨rfl, rfl⟩ | ⟨rfl, w⟩
  · exact h
  · unfold Snap at *; split at h
    · subst h; simpa using w
    · simpa using h.trans w

theorem Doing.spared {e e' c n u u' a a' j z b f} (h : Doing Z e c n a j z b) (l : e.Le e') (s : Spares (Z := Z) e u u' a a' j f) :
    Doing Z e' c n a' { j with fresh := f } z b := by
  have lv : Live e'.t { j with fresh := f } ↔ Live e.t j := by rw [l.t]; rfl
  have mk {old} (x : Live e.t j → if j.fresh .marks then old = a.dir else marks Z e.t old < marks Z e.t a.dir) :
      Live e.t j → if f .marks then old = a'.dir else marks Z e.t old < marks Z e.t a'.dir := fun y => by
    rcases s.dir with ⟨p, q⟩ | ⟨p, q⟩
    · simpa only [p, q] using x y
    · have := x y; simp only [p]; split at this
      · subst this; simpa using q
      · simpa using this.trans q
  have dm : marks Z e.t a.dir ≤ marks Z e.t a'.dir := s.dir.elim (fun x => x.1 ▸ le_rfl) fun x => x.2.le
  have ow (p : Holding j) (y : Live e.t j) := s.own.resolve_right (· ⟨p, y⟩)
  have rm (p : Holding j) (x : Live e.t j → counted Z (era Z.P e.t) a.count < marks Z e.t a.dir) :
      Live e.t j → counted Z (era Z.P e.t) a'.count < marks Z e.t a'.dir := fun y => (ow p y).1 ▸ (x y).trans_le dm
  have ky (p : Holding j) {old} (x : Live e.t j → old = a.key) : Live e.t j → old = a'.key := fun y => (ow p y).2 ▸ x y
  have ct (p : Holding j) {old} (x : Live e.t j → old = a.count) : Live e.t j → old = a'.count := fun y => (ow p y).1 ▸ x y
  have hd : Within' j.phase .unbar .release → Holding j := id
  unfold Doing at h ⊢
  simp only [l.t, s.no]
  generalize j.phase = p at h hd
  cases p <;> dsimp only at h ⊢
  case take => obtain ⟨x, o, p, q, r⟩ := h; exact ⟨x, o, p, q, r.spared s.wallet⟩
  case clear => obtain ⟨o, q, r⟩ := h; exact ⟨o, q, r.spared s.wallet⟩
  case list | peek | hold | unbar | mark => obtain ⟨o, q, r₁, r₂, r₃, r⟩ := h; exact ⟨o, q, r₁, r₂, r₃, mk r⟩
  case key | count => obtain ⟨k, p, q, r⟩ := h; exact ⟨k, p, q, rm (hd (by decide)) r⟩
  case fetch => obtain ⟨k, p, o, q, r, t, v⟩ := h; exact ⟨k, p, o, q, rm (hd (by decide)) r, t, ky (hd (by decide)) v⟩
  case keep =>
    obtain ⟨k, p, o, y, q, r, t, v, x₂, x₃⟩ := h
    exact ⟨k, p, o, y, q, rm (hd (by decide)) r, t, ky (hd (by decide)) v, l.held _ x₂, x₃⟩
  case raise => obtain ⟨k, p, o, q, r, t, v, x, y⟩ := h; exact ⟨k, p, o, q, rm (hd (by decide)) r, t, v, x, ct (hd (by decide)) y⟩
  case barred | add => obtain ⟨k, p, o, q, r, t⟩ := h; exact ⟨k, p, o, q, r, t.spared s.wallet⟩
  case refund => obtain ⟨y, o, p, q, r, t, v, x⟩ := h; exact ⟨y, o, p, q, r, t, v, ct (hd (by decide)) x⟩
  all_goals exact h

theorem Tab'.spared {e e' c lead u u' a a' h cl j z f} (t : Tab' Z e c lead u a h cl j z) (l : e.Le e')
    (s : Spares (Z := Z) e u u' a a' j f) (seats : ∀ i < 3, a'.seats true (3 * h + i) = a.seats true (3 * h + i)) :
    Tab' Z e' c lead u' a' h cl { j with fresh := f } z := by
  have e₁ := seats _ t.shelf
  refine ⟨t.same, t.stage, t.shelf, t.holds, fun o => ?_, fun o => ⟨(t.once o).1, fun x => ?_⟩, fun x => ?_⟩
  · have := t.visit o; dsimp only; split at this <;> rename_i y
    · rw [if_pos y, e₁]; exact this
    · rw [if_neg y]; exact fun i hi => seats i hi ▸ this i hi
  · obtain ⟨p, q, r⟩ := (t.once o).2 x; exact ⟨p, q, fun i hi => seats i hi ▸ r i hi⟩
  have b := t.busy x
  have lv : Live e'.t { j with fresh := f } ↔ Live e.t j := by rw [l.t]; rfl
  refine ⟨b.op, l.t ▸ b.began, b.shelf, b.last, b.cell, b.shown, b.due,
    fun y => ⟨(b.key y).1, fun k hk => let ⟨p, q, r⟩ := (b.key y).2 k hk; ⟨p, q, l.issued _ _ r⟩⟩, fun y => e₁ ▸ b.mem y, b.none,
    fun y => ?_, fun y v => ?_, fun y v => ?_, b.release, fun y => ?_⟩
  · have := b.hold y
    rcases s.lease with ⟨p, q⟩ | ⟨p, q, -⟩
    · simpa only [p, q, l.t] using this
    · simp only [p]; split at this
      · rw [this.1] at q; simpa using q
      · simpa using this.trans q
  · rcases s.lease with ⟨p, -⟩ | ⟨-, -, p⟩
    exacts [p ▸ b.lease y (lv.1 v), (p ⟨y, lv.1 v⟩).elim]
  · rcases s.bar with ⟨p, q⟩ | ⟨p, q⟩ | p
    · dsimp only; rw [p, q]; exact b.bar y (lv.1 v)
    · dsimp only; rw [p, q]; rfl
    · exact (p ⟨⟨le_trans (by decide) y.1, y.2.trans (by decide)⟩, lv.1 v⟩).elim
  · obtain ⟨x, p, q, r, v, d⟩ := b.doing y
    exact ⟨x, e₁ ▸ p, q, r, v, d.spared l s⟩

theorem Spares.refl {e u a j} : Spares (Z := Z) e u u a a j j.fresh :=
  ⟨rfl, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩

/-- Object `h` of client `n` has moved; the time is the same, and keys may have been issued or validated. -/
theorem Knit.move {N N' x y} (K : Knit Z N x y) {x' : Left Z.X Λ} {y' : Right Z.X Λ} {h n cl c lead cl' j' m'} (fr : Job → Rec → Bool)
    (hN : N ≤ N') (hc : x.1.clerks h = some cl) (hn : cl.owner = n) (hu : (x.1.users n).cfg = some (c, lead))
    (g : Globe Z x'.1 x'.2.1.2 x'.2.2 y'.1.1 y'.1.2.1 y'.2) (l : (env Z x).Le (env Z x')) (nw : x'.1.newest = x.1.newest)
    (users : ∀ i, i ≠ n → x'.1.users i = x.1.users i ∧ x'.2.1.1 i = x.2.1.1 i ∧ y'.1.1.clients i = y.1.1.clients i)
    (cfg : (x'.1.users n).cfg = (x.1.users n).cfg ∧ (x'.2.1.1 n).cfg = (x.2.1.1 n).cfg)
    (clerks : x'.1.clerks = Function.update x.1.clerks h (some cl')) (own : cl'.owner = n)
    (jobs : y'.1.1.jobs = Function.update (fun i => (y.1.1.jobs i).map fun j => { j with fresh := fr j }) h (some j'))
    (notes : ∀ i, i ≠ h → y'.1.2.2 i = y.1.2.2 i)
    (seats : ∀ i, i / 3 ≠ h → (x'.2.1.1 n).seats true i = (x.2.1.1 n).seats true i)
    (rc : Records Z (env Z x') N' c lead (x'.1.users n) (x'.2.1.1 n))
    (mem : y'.1.1.clients n = some (c, m') ∧ m' = (x'.1.users n).mem Z.P (x'.2.1.1 n) x'.1.newest x'.1.now.1 (c, lead))
    (tab : Tab' Z (env Z x') c lead (x'.1.users n) (x'.2.1.1 n) h cl' j' (y'.1.2.2 h))
    (apart : ∀ j, j.owner ≠ n → fr j = j.fresh)
    (spare : ∀ i j, i ≠ h → y.1.1.jobs i = some j → j.owner = n →
      Spares (Z := Z) (env Z x) (x.1.users n) (x'.1.users n) (x.2.1.1 n) (x'.2.1.1 n) j (fr j))
    (one : Holding j' → Live x.1.now.1 j' → ∀ i j, i ≠ h → y.1.1.jobs i = some j → j.owner = n → ¬ (Holding j ∧ Live x.1.now.1 j)) :
    Knit Z N' x' y' := by
  have tm : x'.1.now.1 = x.1.now.1 := l.t
  have sn {i s} (a : i ≠ h) (b : s < 3) : (3 * i + s) / 3 ≠ h := by omega
  refine ⟨g, fun i p => ?_, fun i c' lead' p => ?_, fun i p => ?_, fun i d p => ?_, fun i i' j j₂ p p' o a a' b b' => ?_⟩
  · have ne : i ≠ n := by rintro rfl; rw [cfg.1, hu] at p; cases p
    obtain ⟨a, b, d⟩ := users i ne
    rw [a] at p ⊢; rw [b, d]; exact K.bare i p
  · by_cases e : i = n
    · subst e
      rw [cfg.1, hu] at p; cases p
      obtain ⟨a, b, -⟩ := K.client i c lead hu
      exact ⟨cfg.2 ▸ a, b, rc, mem.2 ▸ mem.1⟩
    · obtain ⟨a, b, d⟩ := users i e
      rw [a] at p ⊢; rw [b, d, nw, tm]
      obtain ⟨q, r, s, t⟩ := K.client i c' lead' p
      exact ⟨q, r, s.more l hN, t⟩
  · have ne : i ≠ h := by rintro rfl; simp [clerks] at p
    rw [clerks, Function.update_of_ne ne] at p
    obtain ⟨a, b, d⟩ := K.free i p
    refine ⟨by simp [jobs, Function.update_of_ne ne, a], notes i ne ▸ b, fun m s hs => ?_⟩
    by_cases e : m = n
    · rw [e, seats _ (sn ne hs)]; exact d n s hs
    · rw [(users m e).2.1]; exact d m s hs
  · by_cases e : i = h
    · subst e
      simp only [clerks, Function.update_self, Option.some.injEq] at p; subst p
      exact ⟨j', c, lead, by simp [jobs], own ▸ cfg.1.trans hu, own ▸ tab⟩
    rw [clerks, Function.update_of_ne e] at p
    obtain ⟨j, c', lead', q, r, t⟩ := K.tab i d p
    refine ⟨{ j with fresh := fr j }, c', lead', by simp [jobs, Function.update_of_ne e, q], ?_⟩
    rw [notes i e]
    by_cases o : d.owner = n
    · rw [o] at r t ⊢
      exact ⟨cfg.1.trans r, t.spared l (spare i j e q (t.same.1.trans o)) fun s hs => seats _ (sn e hs)⟩
    · rw [(users _ o).1, (users _ o).2.1, apart j (t.same.1 ▸ o)]
      exact ⟨r, t.spared l .refl fun _ _ => rfl⟩
  · rw [tm] at b b'
    have old {i j} (e : i ≠ h) (p : y'.1.1.jobs i = some j) : ∃ j₀, y.1.1.jobs i = some j₀ ∧ j = { j₀ with fresh := fr j₀ } := by
      rw [jobs, Function.update_of_ne e] at p
      obtain ⟨j₀, q, rfl⟩ := Option.map_eq_some_iff.1 p; exact ⟨j₀, q, rfl⟩
    have new {j} (p : y'.1.1.jobs h = some j) : j = j' := by simpa [jobs] using p.symm
    have jo : j'.owner = n := tab.same.1.trans own
    by_cases e : i = h <;> by_cases e' : i' = h
    · rw [e, e']
    · subst e; obtain rfl := new p; obtain ⟨j₀, q, rfl⟩ := old e' p'
      exact (one a b i' j₀ e' q (o.symm.trans jo) ⟨a', b'⟩).elim
    · subst e'; obtain rfl := new p'; obtain ⟨j₀, q, rfl⟩ := old e p
      exact (one a' b' i j₀ e q (o.trans jo) ⟨a, b⟩).elim
    · obtain ⟨j₀, q, rfl⟩ := old e p; obtain ⟨j₁, q', rfl⟩ := old e' p'
      exact K.one i i' j₀ j₁ q q' o a a' b b'

/-! ### Unfolding a step -/

/-- The data of an object and its client. -/
theorem Knit.job {N x y} (K : Knit Z N x y) {h j c} (hj : y.1.1.jobs h = some j) (hc : y.1.1.clients j.owner = some c) :
    ∃ cl, x.1.clerks h = some cl ∧ cl.owner = j.owner ∧ (x.1.users j.owner).cfg = some (c.1, c.2.lead) ∧
      (x.2.1.1 j.owner).cfg = some (c.1, c.2.lead.val) ∧ Settings Z c.1 c.2.lead ∧
      Records Z (env Z x) N c.1 c.2.lead (x.1.users j.owner) (x.2.1.1 j.owner) ∧
      c.2 = (x.1.users j.owner).mem Z.P (x.2.1.1 j.owner) x.1.newest x.1.now.1 (c.1, c.2.lead) ∧
      Tab' Z (env Z x) c.1 c.2.lead (x.1.users j.owner) (x.2.1.1 j.owner) h cl j (y.1.2.2 h) := by
  rcases e : x.1.clerks h with _ | cl
  · rw [(K.free h e).1] at hj; cases hj
  obtain ⟨j', c', lead, p, q, t⟩ := K.tab h cl e
  cases hj.symm.trans p
  have o := t.same.1
  obtain ⟨a, b, d, f⟩ := K.client _ _ _ q
  rw [← o] at q a d f t
  cases hc.symm.trans f
  exact ⟨cl, rfl, o.symm, q, a, b, d, rfl, t⟩

theorem left_go {w : Hall Λ} {z h r cl s} (hc : w.clerks h = some cl) (hu : (w.users cl.owner).cfg = some s)
    (g : ¬ (cl.stage = .idle ∨ 300 < r.jitter ∨ cl.stage = .list ∧ ¬ Z.F.Admits w.now r)) :
    Z.left (.go h r) (w, z) = (fun o => (o.1.1, o.1.2, o.2)) <$>
      flat Z.under (answer Z.P w h cl s.1 r (reading w.now.1 s.2 r.jitter)) z := by
  simp only [Ctx.left, stack, hall, hc, hu, Option.bind_some, Option.map_some, if_neg g]

/-- A step of the machine that the rules on time admit. -/
theorem one_step {a : Whole} {σ c i ev fault now cf b} (hc : a.cfg = some cf) (hb : (a.seats true i).busy = some b)
    (r : Ind.Reads 300 σ.time cf.2 now) (l : ¬ Late 300 b.asked b.drawn b.todo now) :
    Z.one (.step true i ev fault now) a σ c =
      flat (core Z.X false Z.r) (Ind.perform (M := rom Q R) Z.k Z.short Z.mac (i % 3) a b ev fault σ b.todo) c >>= fun o =>
        flat (core Z.X false Z.r) (seated Z.X.one o.1.2.1 true i { o.1.2.2.1 with drawn := b.drawn || asks b.todo } now
          (o.1.2.2.2.keep (a.no, true, i) cf.1.sealed b.todo o.1.1) (Client.step (cfgV (completed cf.1)) (a.seats true i).mem
            (filled (cfgV (completed cf.1)) σ b (a.no, true, i)) o.1.1)) o.2 := by
  simp only [Ctx.one, simulate, hc, hb]
  rw [if_neg (by simp [r, l]), Ind.flat_bind]

/-- The object takes a result that is no token. -/
theorem flat_seated {a : Whole} {i b now σ} {c : Bl S Z.X} {y : Client.Next L Unit Unit Stock} (n : ∀ x, y.2.2 ≠ .header x) :
    flat (core Z.X false Z.r) (seated (M := rom Q R) (Leak := Leak) Z.X.one a true i b now σ y) c =
      pure (([rust (Visits.cut b now y).2.2], { a with seats := put a.seats true i (Visits.landed b now (Visits.cut b now y)) }, σ), c) := by
  have : ∀ x, (Visits.cut b now y).2.2 ≠ .header x := by unfold Visits.cut; split; exacts [nofun, n]
  unfold seated Visits.landed
  change flat _ ((fun o => ([o], _, σ)) <$> (match (Visits.cut b now y).2.2 with | .header x => _ | x => pure (rust x))) _ = _
  unfold Visits.cut at this ⊢
  generalize (if Stale b.began now ∧ timed b.drawn (rust y.2.2) then Client.stop y.1 .network else y) = z at this ⊢
  obtain ⟨_, _, x⟩ := z
  cases x <;> first | rfl | exact (this _ rfl).elim

open _root_.Classical in
/-- A step of a refill on the ideal side. -/
theorem right_refill {s : Ideal Λ} {σ zs c' h r j c} (hj : s.jobs h = some j) (hc : s.clients j.owner = some c)
    (p : opOf j.phase = some 1#u8) (o : j.op = 1#u8) (g : r.jitter ≤ 300) (ad : j.phase = .list → Z.F.Admits s.now r)
    (tm : s.now.1 + r.jitter ≤ j.began + life j.op) :
    let b := bit Z.P c.2 j s.now.1 r.jitter
    Z.right (.go h r) ((s, σ, zs), c') = (fun o =>
      let s' := s.effect Z.P Z.k h j c r.fault b (if j.phase.Next o.1.2.1 (((r.fault = none ∨ j.phase = .list) ∧ j.phase.wants b) ∧
        (j.phase = .mark → (s.issued (era Z.P s.now.1 + 1)).isSome)) then o.1.2.1 else .idle)
      (some o.1.1, (if j.phase = .list then (o.1.2.2.1.key.map (·.key)).elim s' (s'.issue Z.P Z.k) else s', o.1.2.2.2,
        Function.update zs h o.1.2.2.1), o.2)) <$>
      flat (core Z.X false Z.r) (refill (M := rom Q R) (Leak := Leak) Z.k Z.short c.1 j.cell j.began (s.now.1 + r.jitter) r b (zs h) σ j.phase) c' := by
  have n : ¬ (j.phase = .idle ∨ 300 < r.jitter ∨ j.phase = .list ∧ ¬ Z.F.Admits s.now r) := by
    rintro (x | x | x)
    · rw [x] at p; cases p
    · omega
    · exact x.2 (ad x.1)
  have m : ¬ (j.began + (if j.op = 1#u8 then 3600 else 300) < s.now.1 + r.jitter) := not_lt.2 tm
  simp only [Ctx.right, stack, ideal, hj, hc, Option.bind_some, Option.map_some, if_neg n, if_neg m]
  generalize j.phase = q at p
  cases q <;> first | (cases p; done) | skip
  all_goals
    dsimp only [simulation]
    erw [Ind.flat_map, Ind.flat_map, Functor.map_map, Functor.map_map]
    try rfl

end Sylvanite.Tok.Desk
