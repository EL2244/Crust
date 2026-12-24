import Sylvanite.Proof.Impl.Tokens.IndRealTab
/-! The relation between the users, and `top` with the host and the clients. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Client Impl Impl.Tok Impl.Tok.Cl Tok.Engine Impl.Tok.Engine Gate

variable {K St : Type} (l : Limits) (slack : ℕ) (code : U8) (k : Kind)

structure Global (h : Shared) (y : Tally) (H : Host) (W : Site K St) : Prop where
  shared : y.toShared = h
  objs : y.objs = W.objs.length
  guests : H.objs.length = W.objs.length
  headers : y.headers = W.headers.length
  free : ∀ j, h.users ≤ j → (∀ x, W.wallets (3 * j + x % 3) = []) ∧ H.count j = [] ∧ H.latest j = 0

structure Held (c : accept.Config) (no i : ℕ) (cur : Tok.Bytes) (H : Host) (W : Site K St) (t : Tab K St) (n : ℕ) : Prop where
  obj : ∃ f, W.objs[n]? = some ⟨t.now, f, t.todo, 3 * no + i % 3⟩
  guest : ∃ a e d, H.objs[n]? = some ⟨no, a, e, d⟩ ∧ ∀ x ∈ t.todo, a = some (redact x) ∧ e = t.asked ∧ d = t.drawn
  fine : Upright c cur t.now t.todo

structure Fixed' (h : Shared) (H : Host) (W : Site K St) (r : U8 → Tok.Bytes) (sh : ℕ → Tok.Bytes) (no : ℕ) (c : accept.Config × ℕ) : Prop where
  used : no < h.users
  room : no < l.stores ∧ c.1.failures.val ≤ l.failures
  plain : True ∧ (admitted code k c.1).isSome
  wallet : ∀ x, W.wallets (3 * no + x % 3) = sh (x % 3)
  count : H.count no = r 3#u8
  clock : H.latest no ≤ h.time + c.2 + slack

structure URel (h : Shared) (H : Host) (W : Site K St) (u : User K St) (s : Side) : Prop where
  whole : s.whole = u.whole
  stocked : ∀ x, Stocked (u.shelves x)
  unset : u.cfg = none → (∀ x, u.shelves x = []) ∧ u.records 3#u8 = []
  set : ∀ c ∈ u.cfg, Fixed' l slack code k h H W u.records u.shelves s.no c
  tabs : ∀ lane i, Option.Rel (fun t n => ∃ c ∈ u.cfg,
    Held (completed c.1) s.no i (u.shelves (i % 3)) H W t n) (u.tabs lane i) (s.obj lane i)
  inj : ∀ lane i lane' i' n, s.obj lane i = some n → s.obj lane' i' = some n → lane = lane' ∧ i = i'
  num : u.no = s.no

/-- What a call for one user leaves alone. -/
structure Moved (h : Shared) (H : Host) (W : Site K St) (u : User K St) (s : Side)
    (h' : Shared) (H' : Host) (W' : Site K St) (u' : User K St) (s' : Side) : Prop where
  objs : ∀ n < W.objs.length, (∀ lane i, s.obj lane i ≠ some n) → W'.objs[n]? = W.objs[n]? ∧ H'.objs[n]? = H.objs[n]?
  len : W.objs.length ≤ W'.objs.length
  new : ∀ lane i n, s'.obj lane i = some n → s.obj lane i = some n ∨ W.objs.length ≤ n
  stores : ∀ j, (u'.cfg.isSome → j ≠ s'.no) → (∀ x, W'.wallets (3 * j + x % 3) = W.wallets (3 * j + x % 3)) ∧ H'.count j = H.count j ∧ H'.latest j = H.latest j
  time : h'.time = h.time ∧ h.users ≤ h'.users
  no : s'.no = s.no ∧ u'.cfg = u.cfg ∨ u.cfg = none ∧ s'.no = h.users

variable {l slack code k} {h h' h'' : Shared} {H H' H'' : Host} {W W' W'' : Site K St} {u u' u'' v : User K St}
  {s s' s'' z : Side}

theorem Moved.refl : Moved h H W u s h H W u s :=
  ⟨fun _ _ _ => ⟨rfl, rfl⟩, le_rfl, fun _ _ _ => .inl, fun _ _ => ⟨fun _ => rfl, rfl, rfl⟩, ⟨rfl, le_rfl⟩,
    .inl ⟨rfl, rfl⟩⟩

theorem Held.lt {c no i cur} {t : Tab K St} {n} (x : Held c no i cur H W t n) : n < W.objs.length :=
  let ⟨_, e⟩ := x.obj; (List.getElem?_eq_some_iff.1 e).1

theorem Held.keep {c no i cur cur'} {t : Tab K St} {n} (x : Held c no i cur H W t n)
    (e : W'.objs[n]? = W.objs[n]? ∧ H'.objs[n]? = H.objs[n]?) (m : ∀ c p a, Sane c cur p a → Sane c cur' p a) :
    Held c no i cur' H' W' t n :=
  ⟨e.1 ▸ x.obj, e.2 ▸ x.guest, x.fine.cfg, fun a ha =>
    let ⟨i, a', p, q, r, o⟩ := x.fine.live a ha; ⟨i, a', p, q, m _ _ _ r, o⟩⟩

theorem URel.held (r : URel l slack code k h H W u s) {lane i n} (e : s.obj lane i = some n) : ∃ t c,
    u.tabs lane i = some t ∧ u.cfg = some c ∧ Held (completed c.1) s.no i (u.shelves (i % 3)) H W t n := by
  have := r.tabs lane i
  rw [e] at this
  generalize u.tabs lane i = x at this
  obtain ⟨c, a, b⟩ := this
  exact ⟨_, c, rfl, a, b⟩

/-- Another user. -/
theorem URel.other (r : URel l slack code k h H W v z) (r' : URel l slack code k h H W u s)
    (m : Moved h H W u s h' H' W' u' s') (ne : v.cfg.isSome → u.cfg.isSome → z.no ≠ s.no) :
    URel l slack code k h' H' W' v z ∧ (v.cfg.isSome → u'.cfg.isSome → z.no ≠ s'.no) := by
  have ne' : v.cfg.isSome → u'.cfg.isSome → z.no ≠ s'.no := fun a b => by
    rcases m.no with ⟨p, q⟩ | ⟨-, q⟩
    · exact p ▸ ne a (q ▸ b)
    · obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 a
      exact q ▸ (r.set c e).used.ne
  refine ⟨⟨r.whole, r.stocked, r.unset, fun c e => ?_, fun lane i => ?_, r.inj, r.num⟩, ne'⟩
  · have x := r.set c e
    obtain ⟨p, q, o⟩ := m.stores z.no (ne' (by simp [show v.cfg = _ from e]))
    exact ⟨x.used.trans_le m.time.2, x.room, x.plain, fun y => (p y).trans (x.wallet y), q ▸ x.count, o ▸ m.time.1 ▸ x.clock⟩
  · have := r.tabs lane i
    generalize v.tabs lane i = a, z.obj lane i = b at this
    rcases this with ⟨c, e, x⟩ | _
    · refine .some ⟨c, e, x.keep (m.objs _ x.lt fun _ _ y => ?_) fun _ _ _ => id⟩
      obtain ⟨_, _, -, e', x'⟩ := r'.held y
      obtain ⟨_, p⟩ := x.obj
      obtain ⟨_, q⟩ := x'.obj
      exact ne (by simp [show v.cfg = _ from e]) (by simp [e']) (by
        have := congrArg (·.wallet) (Option.some.inj (p.symm.trans q)); dsimp only at this; omega)
    · exact .none

theorem put_self {α} (f : Bool → ℕ → α) (a i x) : put f a i x a i = x := by simp [put]
theorem put_other {α} (f : Bool → ℕ → α) {a i b j} (x) (e : ¬ (b = a ∧ j = i)) : put f a i x b j = f b j := by
  by_cases p : b = a
  · subst p; simp [put, Function.update_of_ne fun q => e ⟨rfl, q⟩]
  · simp [put, Function.update_of_ne p]
theorem put_map {α β} (g : α → β) (f : Bool → ℕ → α) (a i x) :
    (fun b j => g (put f a i x b j)) = put (fun b j => g (f b j)) a i (g x) := by
  funext b j
  by_cases e : b = a ∧ j = i
  · obtain ⟨rfl, rfl⟩ := e; simp only [put_self]
  · simp only [put_other _ _ e]

def Whole.set (a : Whole) (r : U8 → Tok.Bytes) (sh : ℕ → Tok.Bytes) : Whole :=
  { a with stock := fun x => blanks (sh x), dir := r 0#u8, key := r 1#u8, count := r 3#u8 }

theorem of_set (u : User K St) (j r) : u.whole.of j r = u.whole.set r (Function.update u.shelves j (r 2#u8)) := by
  simp only [Whole.of, Whole.set, User.whole, Whole.mk.injEq, true_and, and_true]
  exact (Function.comp_update blanks ..).symm

/-- The slot gets the object `x`, if any, and the records become `rs`. -/
theorem URel.place (r : URel l slack code k h H W u s) {c} (hc : u.cfg = some c) (lane i) {rs : U8 → Tok.Bytes} {sh : ℕ → Tok.Bytes}
    {x : Option (Tab K St)} {n : Option ℕ} {w : Whole}
    (hw : w = { u.whole.set rs sh with seats := put u.whole.seats lane i (x.elim {} (·.seat)) }) (st : ∀ x, Stocked (sh x))
    (set : Fixed' l slack code k h' H' W' rs sh s.no c)
    (hx : Option.Rel (Held (completed c.1) s.no i (sh (i % 3)) H' W') x n)
    (hn : ∀ m ∈ n, s.obj lane i = some m ∨ W.objs.length ≤ m)
    (objs : ∀ m < W.objs.length, s.obj lane i ≠ some m → W'.objs[m]? = W.objs[m]? ∧ H'.objs[m]? = H.objs[m]?)
    (len : W.objs.length ≤ W'.objs.length)
    (stores : ∀ j ≠ s.no, (∀ x, W'.wallets (3 * j + x % 3) = W.wallets (3 * j + x % 3)) ∧ H'.count j = H.count j ∧ H'.latest j = H.latest j)
    (later : ∀ x c p a, Sane c (u.shelves x) p a → Sane c (sh x) p a) (time : h'.time = h.time ∧ h.users ≤ h'.users) :
    let u' := { u with records := rs, shelves := sh, tabs := put u.tabs lane i x }
    let s' := { s with whole := w, obj := put s.obj lane i n }
    URel l slack code k h' H' W' u' s' ∧ Moved h H W u s h' H' W' u' s' := by
  have new : ∀ b j m, put s.obj lane i n b j = some m → s.obj b j = some m ∨ W.objs.length ≤ m := fun b j m e => by
    by_cases p : b = lane ∧ j = i
    · obtain ⟨rfl, rfl⟩ := p; exact hn m (by rwa [put_self] at e)
    · exact .inl (by rwa [put_other _ _ p] at e)
  refine ⟨⟨?_, st, fun e => by simp [hc] at e, fun c' e => Option.some.inj (hc.symm.trans e) ▸ set, fun b j => ?_, ?_, r.num⟩,
    fun m lt e => objs m lt (e _ _), len, new, fun j e => stores j (e (by simp [hc])), time, .inl ⟨rfl, rfl⟩⟩
  · rw [hw]; simp only [User.whole, Whole.set, put_map fun t : Option (Tab K St) => t.elim {} (·.seat)]
  · dsimp only
    by_cases p : b = lane ∧ j = i
    · obtain ⟨rfl, rfl⟩ := p
      rw [put_self, put_self]
      rcases hx with y | _
      exacts [.some ⟨c, hc, y⟩, .none]
    · rw [put_other _ _ p, put_other _ _ p]
      have := r.tabs b j
      have inj := r.inj b j lane i
      generalize u.tabs b j = t, s.obj b j = m at this inj
      rcases this with ⟨c', e, y⟩ | _
      exacts [.some ⟨c', e, y.keep (objs _ y.lt fun q => p (inj _ rfl q)) (later _)⟩, .none]
  · intro b j b' j' m e e'
    dsimp only at e e'
    have old : ∀ {b j}, s.obj b j = some m → m < W.objs.length := fun y => let ⟨_, _, _, _, y⟩ := r.held y; y.lt
    by_cases p : b = lane ∧ j = i <;> by_cases q : b' = lane ∧ j' = i
    · exact ⟨p.1.trans q.1.symm, p.2.trans q.2.symm⟩
    · rw [put_other _ _ q] at e'
      exact (new _ _ _ e).elim (r.inj _ _ _ _ _ · e') fun y => absurd (old e') y.not_gt
    · rw [put_other _ _ p] at e
      exact (new _ _ _ e').elim (r.inj _ _ _ _ _ e) fun y => absurd (old e) y.not_gt
    · rw [put_other _ _ p] at e; rw [put_other _ _ q] at e'; exact r.inj _ _ _ _ _ e e'

theorem admitted_ok {c} (e : (admitted code k c).isSome) :
    admitted code k c = some (completed c) ∧ ConfigOk (cfgV (completed c)) ∧ (cfgV (completed c)).kind = k ∧
      (completed c).sealed = c.sealed := by
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 e
  have e' := e
  obtain ⟨x, a, e⟩ := Option.bind_eq_some_iff.1 e
  split at e <;> cases e
  obtain ⟨p, o, t⟩ := ‹_ ∧ _›
  have := config_ok_spec { c with kind := x }
  rw [val_some.1 o, WP.spec_ok] at this
  rw [show completed c = { c with kind := x } by simp [completed, a]]
  exact ⟨e', this rfl, t, rfl⟩

end Sylvanite.Tok.Ind
