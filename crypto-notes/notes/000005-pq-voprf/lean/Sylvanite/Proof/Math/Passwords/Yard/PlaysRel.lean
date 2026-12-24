import Sylvanite.Proof.Math.Passwords.Yard.PlaysKit
import Sylvanite.Spec.Math.Passwords.Yard.Defs
import Sylvanite.Proof.Math.Passwords.WebRaid.HallDefs
import Sylvanite.Proof.Math.Passwords.WebTieBegin
import Sylvanite.Proof.Math.Passwords.BridgeCostParty
/-! The relation between the whole web server and the layer over the hall, and rules for their steps. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α β γ δ ι : Type} (tenant : Bytes)

abbrev Act := Web.Act

def MadeOk (r : Sealed) (m : Raid.Made) : Prop := r.secret = m.secret ∧ m.secret.length = 32 ∧ m.tenant = tenant ∧
  ∃ R, Record.read.all m.record = .ok R ∧ R.kref = r.kref ∧ R.stretch = r.stretch ∧ R.handle = r.handle ∧ m.kref = R.kref ∧
    tag "harden" tenant R.handle = .ok m.tag

/-- What the layer knows of the raid. -/
structure Core (w : Ways K St) (u : Raid.Site K St SK) : Prop where
  keys : w.keys = u.keys
  refs : w.refs = u.secrets.map Prod.fst
  bad : w.bad = u.corrupt.map Prod.fst
  drawn : w.drawn = u.pw.isSome
  calls : w.calls = u.jobs.length
  opened : w.opened = u.opened.length
  small : ∀ d ∈ u.pw, d.2.length < 2 ^ 20
  made : List.Forall₂ (MadeOk tenant) w.made u.made
  some : u.made ≠ [] → u.pw.isSome
  stolen : u.stolen = w.stolen.map fun z => (tenant, z.1, z.2.1)
  known : ∀ z ∈ w.stolen, ∃ m ∈ u.made, m.record = z.2.1 ∧ m.secret = z.2.2

def Holds (made : List Raid.Made) (a : Bytes) (y : Option Bytes) (h : Option Bool) : Option (Bytes ⊕ ℕ) → Prop
  | none => y = none ∧ h = none
  | some (.inl b) => y = some b ∧ h = none
  | some (.inr i) => ∃ m, made[i]? = some m ∧ m.account = a ∧ y = some m.record ∧ h = some m.rogue

def Fit (p : Waiting St) : Prop :=
  Web.Fits p ∧ tag "harden" tenant p.record.handle = .ok p.tag ∧ p.record.envelope.length = num(64 + digestBytes)

def News (pw new : Option Bytes) (new' : Option (Option Bytes)) (next : Bool) : Prop :=
  new = new'.bind (·.or pw) ∧ (∀ q ∈ new', next = q.isNone) ∧ (new' = some none → pw.isSome)

/-- A move follows only a stale record, and is the raid's if the check is. -/
def Plans (pw new : Option Bytes) (new' : Option (Option Bytes)) (next mv raid st : Bool) : Prop :=
  if mv then new.isSome = new'.isSome ∧ (new.isSome → next = raid ∧ st) else News pw new new' next

inductive Pends (u : Raid.Site K St SK) : Account.Job St → Slip → Errand St → Prop
  | mine {p r new new' m nx mv st} : Fit tenant p → Plans (u.pw.map Prod.snd) new new' nx mv false st →
      Pends u (.check p r new mv) ⟨m, .other, nx⟩ ⟨p.account, m, p.record.kref, .check (.inl p) (r.map .inl) new' mv⟩
  | named {p st r r₀ new new' m nx n mv} : Fit tenant p → Plans (u.pw.map Prod.snd) new new' nx mv true st → u.pw.isSome →
      u.jobs[n]? = some (some ⟨tenant, m, p, .named r₀ st⟩) → r = r₀ ∨ r = none →
      Pends u (.check p r new mv) ⟨m, if r₀.isSome then .named else .decoy, nx⟩
        ⟨p.account, m, p.record.kref, .check (.inr n) (r.map .inl) new' mv⟩
  | again {p st new new' m nx n i hid y mv} : Fit tenant p → Plans (u.pw.map Prod.snd) new new' nx mv true st → u.pw.isSome →
      u.jobs[n]? = some (some ⟨tenant, m, p, .own i hid st⟩) → u.made[i]? = some y →
      Pends u (.check p (some y.record) new mv) ⟨m, if hid then .right else .guess, nx⟩
        ⟨p.account, m, p.record.kref, .check (.inr n) (some (.inr i)) new' mv⟩
  | other {p k old m h} : Fit tenant p →
      Pends u (.set p k old) ⟨m, .other, false⟩ ⟨p.account, m, p.record.kref, .set (.inl p) ⟨p.record.kref, p.record.stretch, h, k⟩⟩
  | sets {p k old m n} : Fit tenant p → k.length = 32 → u.pw.isSome → u.jobs[n]? = some (some ⟨tenant, m, p, .set k⟩) →
      Pends u (.set p k old) ⟨m, .sets, false⟩
        ⟨p.account, m, p.record.kref, .set (.inr n) ⟨p.record.kref, p.record.stretch, p.record.handle, k⟩⟩

def Renews (u : Raid.Site K St SK) (n : Account.Renewal × Bool) (x : Bytes × Option Bytes × Bytes × Option (Opened ⊕ ℕ)) : Prop :=
  n.1.account = x.1 ∧ n.1.secret = x.2.2.1 ∧ x.2.2.1.length = 32 ∧ match x.2.2.2 with
    | none => n.1.handle = none ∧ n.2 = x.2.1.isNone ∧ x.2.1.or (u.pw.map Prod.snd) = some n.1.pw
    | some v => ∃ h, n.1.handle = some h ∧ h.length = 32 ∧ let o : Opened := ⟨n.1.secret, n.1.account, h, n.1.stale⟩
      v.elim (fun y => y = o ∧ n.2 = false) fun i => u.opened[i]? = some o ∧ n.2 = true ∧ u.pw.isSome

/-- The book has the raid's service, password, lists, count of guesses and flag `lost`. -/
structure Agree (b u : Raid.Site K St SK) : Prop where
  share : u.share b = b
  pw : b.pw = u.pw
  mine : b.mine = u.mine
  exposed : b.exposed = u.exposed
  stolen : b.stolen = u.stolen
  tried : u.tried = b.tried
  lost : u.lost = b.lost

theorem Agree.fair {b u : Raid.Site K St SK} (h : Agree b u) {g g' p} (f : b.Fair false g g' p) : u.Fair false g g' p := by
  have e := h.share
  have e₁ : b.secrets = u.secrets := by rw [← e]; rfl
  have e₂ : b.asked = u.asked := by rw [← e]; rfl
  have e₃ : b.corrupt = u.corrupt := by rw [← e]; rfl
  refine ⟨le_trans ?_ f.1, h.pw ▸ f.2⟩
  simp only [Raid.Site.guesses, Raid.Site.online, e₁, e₂, e₃, h.mine, h.exposed, h.tried, h.lost, Bool.false_eq_true, if_false]
  rfl

def Stops (first : Option (Raid.Site K St SK)) (t : Hall K St SK) : Prop := t.slipped ∨
  first.elim (t.stop = none) fun b => ∃ v, t.stop = some (some v) ∧ v.forged ∧ Agree b v

structure Jobs (u : Raid.Site K St SK) (a : List (Option (Account.Job St × Slip))) (b : List (Option (Errand St))) : Prop where
  len : a.length = b.length
  each : ∀ j : ℕ, (a[j]?.join = none ∧ b[j]?.join = none) ∨ ∃ job y e, a[j]?.join = some (job, y) ∧
    b[j]?.join = some e ∧ Pends tenant u job y e
  apart : ∀ (j j' : ℕ) e e', b[j]?.join = some e → b[j']?.join = some e' → ∀ n ∈ e.number, n ∈ e'.number → j = j'

structure Rel (s : State K St SK) (w : Ways K St) (t : Hall K St SK) : Prop where
  core : Core tenant w t.site
  agree : Agree s.book t.site
  records : ∀ a, Holds t.site.made a (s.records a) (s.held a) (w.records a)
  past : List.Forall₂ (fun x z => x.1 = z.1 ∧ Holds t.site.made x.1 x.2.1 (some x.2.2) (some (.inr z.2))) s.past w.past
  jobs : Jobs tenant t.site s.jobs w.jobs
  renewals : List.Forall₂ (Option.Rel (Renews t.site)) s.renewals w.renewals
  stops : Stops s.first t

/-- What a step that closes at most call `j` of the raid leaves to the others. -/
structure Later (j : Option ℕ) (u u' : Raid.Site K St SK) : Prop where
  made : u.made <+: u'.made
  jobs : ∀ n, some n ≠ j → ∀ y ∈ u.jobs[n]?, u'.jobs[n]? = some y
  pw : u.pw.isSome → u'.pw = u.pw
  opened : u.opened <+: u'.opened

variable {tenant}
theorem Holds.later {l l' a y h r} (x : Holds l a y h r) (e : l <+: l') : Holds l' a y h r := by
  rcases r with _ | _ | i
  exacts [x, x, x.imp fun m x => ⟨by obtain ⟨_, rfl⟩ := e; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 x.1).1, x.1], x.2⟩]

theorem News.later {u u' : Raid.Site K St SK} {new new' nx} (x : News (u.pw.map Prod.snd) new new' nx)
    (e : u.pw.isSome → u'.pw = u.pw) : News (u'.pw.map Prod.snd) new new' nx := by
  rcases new' with _ | _ | _
  · exact ⟨x.1, x.2.1, nofun⟩
  · rw [e (by simpa using x.2.2 rfl)]; exact x
  · exact ⟨x.1, x.2.1, nofun⟩

theorem Plans.later {u u' : Raid.Site K St SK} {new new' nx mv rd st} (x : Plans (u.pw.map Prod.snd) new new' nx mv rd st)
    (e : u.pw.isSome → u'.pw = u.pw) : Plans (u'.pw.map Prod.snd) new new' nx mv rd st := by
  cases mv
  exacts [News.later x e, x]

theorem Renews.later {u u' : Raid.Site K St SK} {a b j} (x : List.Forall₂ (Option.Rel (Renews u)) a b)
    (l : Later j u u') : List.Forall₂ (Option.Rel (Renews u')) a b := by
  refine x.imp ?_
  rintro _ _ (@⟨n, ⟨_, q, _, _ | _ | i⟩, a, b, c, y⟩ | _)
  · refine .some ⟨a, b, c, y.1, y.2.1, ?_⟩
    cases q
    · rw [l.pw (by cases c : u.pw <;> simp [c] at y ⊢)]; exact y.2.2
    · exact y.2.2
  · exact .some ⟨a, b, c, y⟩
  · obtain ⟨h, d, e, f, g, k⟩ := y
    obtain ⟨_, o⟩ := l.opened
    exact .some ⟨a, b, c, h, d, e, by rw [← o, List.getElem?_append_left (List.getElem?_eq_some_iff.1 f).1, f], g, l.pw k ▸ k⟩
  · exact .none

theorem Pends.later {u u' : Raid.Site K St SK} {job x e j} (h : Pends tenant u job x e) (l : Later j u u')
    (hj : ∀ n ∈ e.number, some n ≠ j) : Pends tenant u' job x e := by
  have p (x : u.pw.isSome) : u'.pw.isSome := l.pw x ▸ x
  cases h with
  | mine f n => exact .mine f (n.later l.pw)
  | named f n s y z => exact .named f (n.later l.pw) (p s) (l.jobs _ (hj _ rfl) _ y) z
  | again f n s y z =>
    refine .again f (n.later l.pw) (p s) (l.jobs _ (hj _ rfl) _ y) ?_
    obtain ⟨_, e⟩ := l.made
    rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 z).1, z]
  | other f => exact .other f
  | sets f k s y => exact .sets f k (p s) (l.jobs _ (hj _ rfl) _ y)

theorem Pends.lt {u : Raid.Site K St SK} {job x e} (h : Pends tenant u job x e) : ∀ n ∈ e.number, n < u.jobs.length := by
  cases h with
  | mine | other => nofun
  | named _ _ _ y _ | again _ _ _ y | sets _ _ _ y => rintro _ ⟨⟩; exact (List.getElem?_eq_some_iff.1 y).1

namespace Jobs
variable {u u' : Raid.Site K St SK} {a b} (h : Jobs tenant u a b)
include h
theorem later {j} (l : Later j u u') (hj : ∀ (i : ℕ) e, b[i]?.join = some e → ∀ n ∈ e.number, some n ≠ j) :
    Jobs tenant u' a b :=
  ⟨h.len, fun i => (h.each i).imp_right fun ⟨job, y, e, p, r, s⟩ => ⟨job, y, e, p, r, s.later l (hj i e r)⟩, h.apart⟩
theorem close (j) : Jobs tenant u (a.set j none) (b.set j none) ∧
    ∀ e, b[j]?.join = some e → ∀ (i : ℕ) e', (b.set j none)[i]?.join = some e' → ∀ n ∈ e'.number, some n ≠ e.number := by
  have s {β} (l : List (Option β)) (i) : (l.set j none)[i]?.join = if j = i then none else l[i]?.join := by
    rw [List.getElem?_set]; split_ifs <;> simp
  refine ⟨⟨by simpa using h.len, fun i => ?_, fun i i' e e' p q => ?_⟩, fun e p i e' q n r c => ?_⟩
  · rw [s, s]; split
    exacts [.inl ⟨rfl, rfl⟩, h.each i]
  · rw [s] at p q; split at p; · cases p
    split at q; · cases q
    exact h.apart i i' e e' p q
  · rw [s] at q; split at q; · cases q
    exact ‹¬ _› (h.apart j i e e' p q n c.symm r)
theorem push {job y e} (p : Pends tenant u job y e) {k} (hk : ∀ (i : ℕ) e, b[i]?.join = some e → ∀ n ∈ e.number, n < k)
    (he : ∀ n ∈ e.number, k ≤ n) : Jobs tenant u (a ++ [some (job, y)]) (b ++ [some e]) := by
  have s {β} (l : List β) (z : β) (i) : (l ++ [z])[i]? = if i = l.length then some z else l[i]? := by
    rcases lt_trichotomy i l.length with c | rfl | c
    · rw [List.getElem?_append_left c, if_neg c.ne]
    · simp
    · rw [if_neg c.ne', List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none c.le]
  refine ⟨by simpa using h.len, fun i => ?_, fun i i' f f' q r n c c' => ?_⟩
  · rw [s, s, h.len]; split
    exacts [.inr ⟨_, _, _, rfl, rfl, p⟩, h.each i]
  · rw [s] at q r
    split at q <;> split at r
    · omega
    · cases q; exact absurd (hk _ _ r n c') (not_lt.2 (he n c))
    · cases r; exact absurd (hk _ _ q n c) (not_lt.2 (he n c'))
    · exact h.apart _ _ _ _ q r n c c'
theorem lt (i : ℕ) (e) (q : b[i]?.join = some e) : ∀ n ∈ e.number, n < u.jobs.length := by
  rcases h.each i with c | ⟨_, _, _, _, r, s⟩
  · rw [c.2] at q; cases q
  · rw [r] at q; cases q; exact s.lt
end Jobs

/-! ### Rules -/

variable [Raid.Channel] {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {win : ∀ {K St SK}, ι → Hall K St SK → Prop}

/-- The states of both sides. -/
structure Trio (K St SK : Type) where
  d : Desk
  l : Desk × Ways K St
  t : Hall K St SK

/-- The desks agree but for the records. -/
def Trio.desk (z : Trio K St SK) : Prop := z.l.1 = { z.d with records := z.l.1.records }

/-- Only the desks have changed: the first in its ledger, the numbers written to it and the list of faults, and
the second still agrees with it but for the records. -/
structure Trio.Calm (z z' : Trio K St SK) : Prop where
  desk : z'.desk
  t : z'.t = z.t
  w : z'.l.2 = z.l.2
  d : z'.d = { z.d with ledger := z'.d.ledger, written := z'.d.written, faults := z'.d.faults }

omit [Raid.Channel] in
theorem Trio.Calm.trans {z z' z'' : Trio K St SK} (a : z.Calm z') (b : z'.Calm z'') : z.Calm z'' :=
  ⟨b.desk, b.t.trans a.t, b.w.trans a.w, by rw [b.d, a.d]⟩

variable (shape rates win) in
/-- From `z`, both fail alike with `E`, or succeed with `Q`. -/
def V (z : Trio K St SK) (p : Act K St SK α) (x : Way K St SK β) (Q : α → β → Trio K St SK → Prop)
    (E : Why → Trio K St SK → Prop) : Prop :=
  Over (hall shape rates true @win) (fun o o' t => match o.1, o'.1 with
    | .ok a, .ok a' => Q a a' ⟨o.2, o'.2, t⟩
    | .error e, .error e' => e = e' ∧ E e ⟨o.2, o'.2, t⟩
    | _, _ => False) (p.run z.d) (x.run z.l) z.t

namespace V
variable {z : Trio K St SK} {p : Act K St SK α} {x : Way K St SK β} {Q : α → β → Trio K St SK → Prop}
  {E : Why → Trio K St SK → Prop}
theorem mono {Q' E'} (j : V shape rates @win z p x Q E) (q : ∀ a a' z, Q a a' z → Q' a a' z) (e : ∀ w z, E w z → E' w z) :
    V shape rates @win z p x Q' E' := Over.mono j fun o o' _ => by
  rcases o with ⟨_ | _, _⟩ <;> rcases o' with ⟨_ | _, _⟩ <;> dsimp only
  exacts [And.imp_right (e _ _), id, id, q _ _ _]
theorem pure {a a'} (q : Q a a' z) : V shape rates @win z (pure a) (pure a') Q E := Over.pure q
theorem throw {w} (e : E w z) : V shape rates @win z (throw w) (throw w) Q E := Over.pure ⟨rfl, e⟩
theorem cases {k : Except Why α → Act K St SK γ} {k' : Except Why β → Way K St SK δ} {Q' E'}
    (j : V shape rates @win z p x Q E) (q : ∀ a a' z, Q a a' z → V shape rates @win z (k (.ok a)) (k' (.ok a')) Q' E')
    (e : ∀ w z, E w z → V shape rates @win z (k (.error w)) (k' (.error w)) Q' E') :
    V shape rates @win z (ExceptT.lift p.run >>= k) (ExceptT.lift x.run >>= k') Q' E' := by
  have l : (ExceptT.lift p.run >>= k : Act K St SK γ).run z.d = p.run z.d >>= fun o => (k o.1).run o.2 := by
    simp only [ExceptT.run_bind_lift]; rfl
  have r : (ExceptT.lift x.run >>= k' : Way K St SK δ).run z.l = x.run z.l >>= fun o => (k' o.1).run o.2 := by
    simp only [ExceptT.run_bind_lift]; rfl
  rw [V, l, r]
  refine Over.bind j fun o o' t => ?_
  rcases o with ⟨_ | _, _⟩ <;> rcases o' with ⟨_ | _, _⟩ <;> dsimp only
  · rintro ⟨rfl, y⟩; exact e _ ⟨_, _, _⟩ y
  · exact False.elim
  · exact False.elim
  · exact q _ _ ⟨_, _, _⟩
theorem bind {k : α → Act K St SK γ} {k' : β → Way K St SK δ} {Q'} (j : V shape rates @win z p x Q E)
    (q : ∀ a a' z, Q a a' z → V shape rates @win z (k a) (k' a') Q' E) :
    V shape rates @win z (p >>= k) (x >>= k') Q' E := by
  rw [J.as_cases, J.as_cases x]; exact j.cases q fun _ _ => .throw
theorem map {f : α → γ} {f' : β → δ} {Q'} (j : V shape rates @win z p x Q E) (q : ∀ a a' z, Q a a' z → Q' (f a) (f' a') z) :
    V shape rates @win z (f <$> p) (f' <$> x) Q' E := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact j.bind fun _ _ _ y => .pure (q _ _ _ y)
end V

/-- `p` changes only the ledger, the numbers written to it and the list of faults, without looking at the
records; results have `P`. -/
structure Frames (P : α → Prop) (p : Act K St SK α) : Prop where
  run : ∀ d r, Pad (fun o o' => o.1 = o'.1 ∧ o'.2 = { o.2 with records := r } ∧ (∀ a, o.1 = .ok a → P a) ∧
    o.2 = { d with ledger := o.2.ledger, written := o.2.written, faults := o.2.faults }) (p.run d) (p.run { d with records := r })

theorem Frames.own {P} {p : Act K St SK α} (h : Frames P p) {z : Trio K St SK} (hd : z.desk) :
    V shape rates @win z p (Way.own p) (fun a a' z' => a = a' ∧ P a ∧ z.Calm z') fun _ => z.Calm := by
  obtain ⟨d, ⟨d', w⟩, t⟩ := z
  obtain ⟨r, rfl⟩ : ∃ r, d' = { d with records := r } := ⟨_, hd⟩
  refine Over.mapR (Over.own ((h.run d r).mono ?_))
  rintro ⟨_ | a, d₁⟩ ⟨_, _⟩ ⟨⟨⟩, ⟨⟩, x, y⟩
  exacts [⟨rfl, rfl, rfl, rfl, y⟩, ⟨rfl, x a rfl, rfl, rfl, rfl, y⟩]

namespace Frames
omit [Raid.Channel]
theorem pure {P : α → Prop} {a} (h : P a) : Frames P (pure a : Act K St SK α) :=
  ⟨fun _ _ => .pure ⟨rfl, rfl, by rintro _ ⟨⟩; exact h, rfl⟩⟩
theorem throw {P : α → Prop} (e) : Frames P (throw e : Act K St SK α) := ⟨fun _ _ => .pure ⟨rfl, rfl, nofun, rfl⟩⟩
theorem cases {P Q} {p : Act K St SK α} {k : Except Why α → Act K St SK β} (h : Frames P p)
    (q : ∀ a, P a → Frames Q (k (.ok a))) (e : ∀ w, Frames Q (k (.error w))) : Frames Q (ExceptT.lift p.run >>= k) := by
  have l (d) : (ExceptT.lift p.run >>= k : Act K St SK β).run d = p.run d >>= fun o => (k o.1).run o.2 := by
    simp only [ExceptT.run_bind_lift]; rfl
  refine ⟨fun d r => ?_⟩
  rw [l, l]
  refine (h.run d r).bind ?_
  rintro ⟨a, d₁⟩ ⟨_, _⟩ ⟨⟨⟩, ⟨⟩, x, y⟩
  have : Frames Q (k a) := by cases a; exacts [e _, q _ (x _ rfl)]
  exact (this.run d₁ r).mono fun _ _ z => ⟨z.1, z.2.1, z.2.2.1, by rw [z.2.2.2]; dsimp only at y ⊢; rw [y]⟩
theorem bind {P Q} {p : Act K St SK α} {k : α → Act K St SK β} (h : Frames P p) (q : ∀ a, P a → Frames Q (k a)) :
    Frames Q (p >>= k) := by rw [J.as_cases]; exact h.cases q throw
theorem read : Frames (fun _ => True) (read : Act K St SK _) := ⟨fun _ _ => .pure ⟨rfl, rfl, fun _ _ => trivial, rfl⟩⟩
theorem write (x) : Frames (fun _ => True) (write x : Act K St SK _) := ⟨fun _ _ => .pure ⟨rfl, rfl, fun _ _ => trivial, rfl⟩⟩
theorem charged (x) : Frames (fun _ => True) (charged x : Act K St SK _) := ⟨fun _ _ => .pure ⟨rfl, rfl, fun _ _ => trivial, rfl⟩⟩
theorem ready : Frames (fun _ => True) (ready : Act K St SK _) :=
  read.bind fun _ _ => (charged _).bind fun r _ => (write _).bind fun _ _ => by cases r; exacts [throw _, pure trivial]
theorem reserve : Frames (fun _ => True) (Way.reserve : Act K St SK _) :=
  read.bind fun _ _ => (charged _).bind fun r _ => by
    cases r; exacts [(write _).bind fun _ _ => throw _, write _]
theorem back : Frames (fun _ => True) (do Web.write ((← Web.read) - (← get).rate.every) : Act K St SK _) :=
  read.bind fun _ _ => ⟨fun _ _ => .pure ⟨rfl, rfl, fun _ _ => trivial, rfl⟩⟩
theorem heard (r) : Frames (fun a => r = .ok a ∧ a.length < 2 ^ 23) (Account.heard r : Act K St SK _) := by
  rcases r with (_ | _ | _ | _ | _ | _ | _ | _ | _) | a
  all_goals first | exact throw _ | skip
  simp only [Account.heard]; split
  exacts [pure ⟨rfl, ‹_›⟩, throw _]
theorem faulty_sp {P : α → Prop} {c : Hon K St SK α} {n} (h : Sp {} P c n) (f) :
    Pad (fun o o' => o = o' ∧ ∀ a ∈ o.1, P a) (faulty c f) (faulty c f) := by
  induction c generalizing n f with
  | pure a => exact .pure ⟨rfl, by rintro _ ⟨⟩; exact h⟩
  | sample p k ih => exact .sample p fun r e => ih r (h r e) f
  | query q k ih =>
    rcases q with _ | _ | _ | _
    case rand | hard =>
      simp only [faulty]
      split
      · exact .pure ⟨rfl, nofun⟩
      · exact .query _ fun r e => ih r (h.2 r e) _
    all_goals exact .query _ fun r e => ih r (h.2 r e) f
theorem party {P} {p : Party K St SK α} {n} (h : SpP {} P p n) : Frames P (party p) := .mk fun d r =>
  (faulty_sp h.run d.faults).map (by
    rintro ⟨_ | _ | a, f⟩ _ ⟨rfl, x⟩
    exacts [⟨rfl, rfl, nofun, rfl⟩, ⟨rfl, rfl, nofun, rfl⟩, ⟨rfl, rfl, by rintro _ ⟨⟩; exact x _ rfl, rfl⟩])
theorem guarded {P} {p : Party K St SK α} {n} (h : SpP {} P p n) : Frames P (guarded p) := by
  have bk {k : Act K St SK α} (y : Frames P k) : Frames P
      (discard (ExceptT.lift (do Web.write ((← Web.read) - (← get).rate.every) : Act K St SK Unit).run) >>= fun _ => k) := by
    simp only [discard, map_const, Function.comp, bind_map_left]
    exact back.cases (fun _ _ => y) fun _ => y
  refine read.bind fun _ _ => (charged _).bind fun r _ => ?_
  cases r
  · exact (write _).bind fun _ _ => throw _
  refine (write _).bind fun _ _ => (party h).cases (fun a x => bk (pure x)) fun w => ?_
  have := bk (throw w)
  rcases w with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact this | exact throw _
end Frames

end Sylvanite.Pw.Yard
