import Sylvanite.Proof.Math.Passwords.Yard.PlaysRun
import Sylvanite.Proof.Math.Passwords.HardenOblStep
/-! The steps that send a message. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α β γ ι : Type} {tenant : Bytes} {shape : Bytes → Option Shape}

variable (tenant) in
/-- Calls may have begun. -/
structure Kept (z z' : Trio K St SK) : Prop where
  desk : z'.desk
  d : z'.d = { z.d with ledger := z'.d.ledger, written := z'.d.written, faults := z'.d.faults }
  w : z'.l.2 = { z.l.2 with calls := z'.l.2.calls }
  core : Core tenant z'.l.2 z'.t.site
  later : Later none z.t.site z'.t.site
  site : z'.t.site = { z.t.site with jobs := z'.t.site.jobs, mine := z'.t.site.mine, exposed := z'.t.site.exposed }
  slipped : z'.t.slipped = z.t.slipped

/-- What a new message adds to the book. -/
def Adds (u u' : Raid.Site K St SK) (m : Bytes) (job : Account.Job St) (mark : Mark) : Prop :=
  u'.mine = (if mark = .other then [] else (((readMsg.all m).toOption.map (·.2.2)).getD []).map
    ((waiting job).record.kref, (waiting job).tag, ·)) ++ u.mine ∧
  u'.exposed = (if mark = .named then [((waiting job).record.kref, (waiting job).tag)] else []) ++ u.exposed

def Idle (u u' : Raid.Site K St SK) : Prop := u'.mine = u.mine ∧ u'.exposed = u.exposed

variable (tenant) in
def Emits (u : Raid.Site K St SK) (mark : Account.Job St → Mark) (next : Bool) (a : Account.Next St) (a' : Way.Next St)
    (u' : Raid.Site K St SK) : Prop := match a, a' with
  | .send m job, .send e => e.msg = m ∧ Pends tenant u' job ⟨m, mark job, next⟩ e ∧ (∀ n ∈ e.number, u.jobs.length ≤ n) ∧
      Adds u u' m job (mark job)
  | .passed n, .passed x => Renews u' (n, next) x ∧ Idle u u'
  | .done k, .done k' => k = k' ∧ Idle u u'
  | _, _ => False

theorem Later.refl (u : Raid.Site K St SK) : Later none u u := ⟨List.prefix_rfl, fun _ _ _ e => e, fun _ => rfl, List.prefix_rfl⟩

theorem Trio.Calm.kept {z z' : Trio K St SK} (c : z.Calm z') (h : Core tenant z.l.2 z.t.site) : Kept tenant z z' :=
  ⟨c.desk, c.d, by rw [c.w], by rw [c.w, c.t]; exact h, by rw [c.t]; exact .refl _, by rw [c.t], by rw [c.t]⟩

theorem Trio.Calm.then {z z' z'' : Trio K St SK} (c : z.Calm z') (h : Kept tenant z' z'') : Kept tenant z z'' :=
  ⟨h.desk, by rw [h.d, c.d], c.w ▸ h.w, h.core, c.t ▸ h.later, c.t ▸ h.site, c.t ▸ h.slipped⟩

theorem kept_began {z : Trio K St SK} (hd : z.desk) (h : Core tenant z.l.2 z.t.site) (r) {s} :
    Kept tenant z ⟨z.d, (z.l.1, { z.l.2 with calls := z.l.2.calls + 1 }), ⟨began z.t.site tenant r, s, z.t.slipped⟩⟩ :=
  ⟨hd, rfl, rfl, (began_core h r).1, (began_core h r).2, by rcases r with _ | ⟨_, _, _⟩ <;> rfl, rfl⟩

theorem began_job {w : Ways K St} {u : Raid.Site K St SK} (h : Core tenant w u) (m p k) :
    (began u tenant (.ok (m, p, k))).jobs[w.calls]? = some (some ⟨tenant, m, p, k⟩) := by simp [began, h.calls]

variable [Raid.Channel] {rates : Rate × Rate} {win : ∀ {K St SK}, ι → Hall K St SK → Prop}

/-- A call of the raid that begins with `p`. -/
theorem call_began {t : Hall K St SK} {q : Raid.Op} {h : q.Ans = Except Err Bytes} {p : Party K St SK (Bytes × Waiting St × γ)}
    {kind : γ → Raid.Kind} (e : Raid.Site.step shape rates false q t.site =
      (fun r => (_root_.cast h.symm (r.map (·.1)), began t.site tenant r)) <$> (Prod.map id (Prod.map id kind) <$> p).run) :
    Hall.step shape rates true (.call q) t = (fun r => (_root_.cast h.symm (r.map (·.1)),
      { t with site := began t.site tenant (r.map (Prod.map id (Prod.map id kind))) })) <$> p.run := by
  simp only [Hall.step, e, ExceptT.run_map, Functor.map_map]
  congr 1
  funext r
  rcases r with _ | ⟨_, _, _⟩ <;> simp [began, Except.map]

variable {z : Trio K St SK} {c : Cfg} {w : Web K} (g : Gave tenant c z.t.site.keys w) (hd : z.desk)
  (hc : Core tenant z.l.2 z.t.site)

variable (tenant) in
abbrev Went (z : Trio K St SK) (mark : Account.Job St → Mark) (next : Bool) (a : Account.Next St) (a' : Way.Next St) (z' : Trio K St SK) : Prop :=
  Kept tenant z z' ∧ z'.t.stop = z.t.stop ∧ Emits tenant z.t.site mark next a a' z'.t.site
variable (tenant) in
abbrev Fell (z : Trio K St SK) (_ : Why) (z' : Trio K St SK) : Prop :=
  Kept tenant z z' ∧ z'.t.stop = z.t.stop ∧ Idle z.t.site z'.t.site

omit [Raid.Channel] in
theorem enrol_step {u : Raid.Site K St SK} [Raid.Channel] (g : Gave tenant c u.keys w) {D x} (hp : u.pw = some (D, x)) (a) {k : Bytes}
    (hk : k.length = 32) : Raid.Site.step shape rates false (.enrol c a k k) u =
      (fun r => (r.map (·.1), began u tenant r)) <$> (Prod.map id (Prod.map id .set) <$> enrol shape w a x (some k)).run := by
  simp only [Raid.Site.step, begin_eq g, hp, hk, check, need, and_self, decide_true, if_true, pure_bind, ite_self]

theorem V.get {p : Act K St SK α} {k : _ → Way K St SK β} {Q E} (h : V shape rates @win z p (k z.l) Q E) :
    V shape rates @win z p (get >>= k) Q E := h

theorem V.lookup {a} {k : _ → Act K St SK α} {x : Way K St SK β} {Q E}
    (h₁ : z.d.get = .works → V shape rates @win z (k (z.d.records a)) x Q E)
    (h₂ : z.d.get = .fails → V shape rates @win z (MonadExcept.throw none) x Q E)
    (h₃ : z.d.get = .odd → V shape rates @win z (k ((z.d.records a).map fun _ => [])) x Q E) :
    V shape rates @win z (Web.lookup a >>= k) x Q E := by
  obtain ⟨⟨_, _, _, _ | _ | _, _, _, _, _, _⟩, _, _⟩ := z
  exacts [h₁ rfl, h₂ rfl, h₃ rfl]

include g hd hc

theorem set_V (a : Bytes) (pw : Option Bytes) {x} (hx : pw.or (z.t.site.pw.map Prod.snd) = some x) (keep old : Option Bytes)
    (hk : ∀ k ∈ keep, k.length = 32) {mark : Account.Job St → Mark}
    (hm : ∀ p k, mark (.set p k old) = if pw = none then .sets else .other) :
    V shape rates @win z (Account.set shape w a x keep old) (Way.set shape c w a pw keep)
      (Went tenant z mark false) (Fell tenant z) := by
  rcases pw with _ | pw
  swap
  · cases hx
    refine ((Frames.party (Says.enrol g.ok a x keep)).own hd).map ?_ |>.mono (fun _ _ _ y => y)
      fun _ _ y => ⟨y.kept hc, by rw [y.t], by rw [y.t]; exact ⟨rfl, rfl⟩⟩
    rintro ⟨m, p, k⟩ _ z' ⟨rfl, ⟨⟨f, rfl, e₁, e₂⟩, -⟩, y⟩
    refine ⟨y.kept hc, by rw [y.t], rfl, ?_, nofun, by rw [y.t, hm]; exact ⟨rfl, rfl⟩⟩
    rw [← e₁, ← e₂, hm]; exact .other f
  obtain ⟨⟨D, x'⟩, hp, e⟩ := Option.map_eq_some_iff.1 hx
  obtain rfl : x = x' := e.symm
  clear e
  have main (k : Bytes) (hk : k.length = 32) (z₀) (y₀ : z.Calm z₀) : V shape rates @win z₀
      ((fun o => Account.Next.send o.1 (.set o.2.1 o.2.2 old)) <$> party (enrol shape w a x (some k)))
      (do Way.luck
          let (m, j) ← Way.opens (.call (.enrol c a k k))
          pure (.send ⟨a, m, w.key.1, .set (.inr j) ⟨w.key.1, w.stretch, m.take 32, k⟩⟩))
      (Went tenant z mark false) (Fell tenant z) := by
    rw [party_enrol, map_bind]
    refine ((V.luck y₀.desk).mono (fun _ _ _ y => y₀.trans y) fun _ _ y => ?_).bind fun _ _ z₁ y => ?_
    · have y := y₀.trans y; exact ⟨y.kept hc, by rw [y.t], by rw [y.t]; exact ⟨rfl, rfl⟩⟩
    have hc₁ : Core tenant z₁.l.2 z₁.t.site := by rw [y.w, y.t]; exact hc
    rw [map_eq_pure_bind]
    refine ((V.opens (Says.enrol g.ok a x (some k)) (·.1) _ (call_began (tenant := tenant) (kind := .set) (h := rfl)
      (enrol_step (y.t ▸ g) (y.t ▸ hp) a hk))).mono (fun _ _ _ y => y) ?_).bind ?_
    · rintro _ _ ⟨e, rfl⟩
      exact ⟨y.then (kept_began y.desk hc₁ _), by rw [← y.t], by rw [← y.t]; exact ⟨rfl, rfl⟩⟩
    rintro ⟨m, p, _⟩ _ _ ⟨⟨⟨f, rfl, e₁, e₂⟩, e₃, rfl⟩, rfl, rfl⟩
    refine .pure ⟨y.then (kept_began y.desk hc₁ _), by rw [← y.t], rfl, ?_, ?_, by rw [← y.t, hm]; exact ⟨rfl, rfl⟩⟩
    · rw [← e₁, ← e₂, hm, show m.take 32 = p.record.handle from e₃]; exact .sets f hk (by rw [← y.t] at hp; simp [began, Except.map, hp]) (began_job hc₁ ..)
    · rintro _ ⟨⟩; rw [y.w, hc.calls]
  rcases keep with _ | k
  swap
  · exact main k (hk k rfl) z ⟨hd, rfl, rfl, rfl⟩
  have e : Account.set (St := St) (SK := SK) shape w a x none old = party (rand 32) >>= fun k =>
      (fun o => Account.Next.send o.1 (.set o.2.1 o.2.2 old)) <$> party (enrol shape w a x (some k)) := by
    have : party (K := K) (St := St) (SK := SK) (rand 32) = luckA >>= fun _ => Web.plain (rand 32) := by
      rw [← bind_pure (rand 32), party_rand, bind_pure]
      exact bind_congr fun _ => (bind_congr fun _ => (Web.Calm.pure _).party).trans (bind_pure _)
    rw [this, bind_assoc, Account.set, show enrol (St := St) (SK := SK) shape w a x none = rand 32 >>= fun k =>
      enrol shape w a x (some k) from rfl, party_rand, map_bind]
    exact bind_congr fun _ => map_bind ..
  rw [e]
  refine (((Frames.party (SpP.rand 32)).own hd).mono (fun _ _ _ y => y) fun _ _ y =>
    ⟨y.kept hc, by rw [y.t], by rw [y.t]; exact ⟨rfl, rfl⟩⟩).bind ?_
  rintro k _ z₀ ⟨rfl, hk, y⟩
  exact main k hk z₀ y

theorem move_V {n : Account.Renewal} {h v} (hh : h.length = 32) (hk : n.secret.length = 32) {b : Bool}
    (hv : let o : Opened := ⟨n.secret, n.account, h, n.stale⟩
      Sum.elim (fun y => y = o ∧ b = false) (fun i => z.t.site.opened[i]? = some o ∧ b = true ∧ z.t.site.pw.isSome) v) :
    V shape rates @win z (Account.move shape w n h) (Way.move shape c w n.account n.secret v)
      (Went tenant z (fun _ => if b then .sets else .other) false) (Fell tenant z) := by
  rcases v with _ | i
  · obtain ⟨rfl, rfl⟩ := hv
    refine ((Frames.party (Says.rekey g.ok _ hh)).own hd).map ?_ |>.mono (fun _ _ _ y => y)
      fun _ _ y => ⟨y.kept hc, by rw [y.t], by rw [y.t]; exact ⟨rfl, rfl⟩⟩
    rintro ⟨m, p, k⟩ _ z' ⟨rfl, ⟨⟨f, e₀, e₁, e₂⟩, -⟩, y⟩
    refine ⟨y.kept hc, by rw [y.t], rfl, ?_, nofun, by rw [y.t]; exact ⟨rfl, rfl⟩⟩
    dsimp only at e₀
    rw [← e₀, ← e₁, ← e₂]; exact .other f
  obtain ⟨ho, rfl, hp⟩ := hv
  rw [Account.move, (show Web.Calm (rekey (St := St) (SK := SK) shape w _) from (Web.Calm.enrolment ..).bind fun _ =>
    (Web.Calm.need ..).bind fun _ => (Web.Calm.start ..).bind fun _ => .pure _).party]
  refine ((V.opens (Says.rekey g.ok _ hh) (·.1) _ (call_began (tenant := tenant) (kind := .set) (h := rfl) (by
    simp only [Raid.Site.step, begin_eq g, ho, need, pure_bind]; rfl))).mono (fun _ _ _ y => y) ?_).map ?_
  · rintro _ _ ⟨e, rfl⟩; exact ⟨kept_began hd hc _, rfl, rfl, rfl⟩
  rintro ⟨m, p, _⟩ _ _ ⟨⟨⟨f, e₀, e₁, e₂⟩, e₃, rfl⟩, rfl, rfl⟩
  refine ⟨kept_began hd hc _, rfl, rfl, ?_, by rintro _ ⟨⟩; exact hc.calls.ge, rfl, rfl⟩
  dsimp only at e₀ e₃ ⊢
  rw [← e₀, ← e₁, ← e₂, e₃]
  exact .sets f hk (by simpa [began, Except.map] using hp) (began_job hc ..)

theorem against_V (a : Bytes) (pw : Option Bytes) {x} (hx : pw.or (z.t.site.pw.map Prod.snd) = some x) (y rc : Option Bytes)
    (hrc : rc = y ∨ rc = none) {kref new' nx mark mv} (nw : Bool → Option Bytes)
    (fk : ∀ {R : Record}, y.elim (R.kref = w.key.1 ∧ R.stretch = w.stretch) (Record.read.all · = .ok R) →
      kref = R.kref ∧ Plans (z.t.site.pw.map Prod.snd) (nw (R.kref ≠ w.key.1 ∨ R.stretch ≠ w.stretch)) new' nx mv pw.isNone
        (R.kref ≠ w.key.1 ∨ R.stretch ≠ w.stretch))
    (hm : ∀ p n, mark (.check p rc n mv) = if pw ≠ none then .other else if y.isSome then .named else .decoy) :
    V shape rates @win z ((fun o => .send o.1 (.check o.2.1 rc (nw o.2.2) mv)) <$> party (verify shape w a x y))
      (Way.against shape c w a pw y kref (rc.map .inl) new' mv) (Went tenant z mark nx) (Fell tenant z) := by
  rcases pw with _ | pw
  · obtain ⟨⟨D, _⟩, hp, rfl⟩ := Option.map_eq_some_iff.1 hx
    rw [(Web.Calm.verify ..).party]
    refine ((V.opens (Says.verify g.ok a _ y) (·.1) _ (call_began (tenant := tenant) (kind := .named y) (h := rfl) (by
      simp only [Raid.Site.step, begin_eq g, hp, need, pure_bind]; rfl))).mono (fun _ _ _ y => y) ?_).map ?_
    · rintro _ _ ⟨e, rfl⟩; exact ⟨kept_began hd hc _, rfl, rfl, rfl⟩
    rintro ⟨m, p, st⟩ _ _ ⟨⟨f, rfl, e, es⟩, rfl, rfl⟩
    dsimp only at es f e ⊢
    obtain ⟨rfl, hn⟩ := fk e
    obtain rfl : st = decide (p.record.kref ≠ w.key.1 ∨ p.record.stretch ≠ w.stretch) := es.trans (decide_eq_decide.2 .rfl)
    refine ⟨kept_began hd hc _, rfl, rfl, ?_, by rintro _ ⟨⟩; exact hc.calls.ge, ?_⟩
    · rw [hm, if_neg (by simp)]
      exact .named f hn (by simp [began, Except.map, hp]) (began_job hc ..) hrc
    · rw [Adds, hm]; cases y <;> exact ⟨rfl, rfl⟩
  · cases hx
    refine (((Frames.party (Says.verify g.ok a x y)).own hd).mono (fun _ _ _ y => y)
      fun _ _ y => ⟨y.kept hc, by rw [y.t], by rw [y.t]; exact ⟨rfl, rfl⟩⟩).map ?_
    rintro ⟨m, p, st⟩ _ z' ⟨rfl, ⟨f, rfl, e, es⟩, k⟩
    dsimp only at es f e ⊢
    obtain ⟨rfl, hn⟩ := fk e
    obtain rfl : st = decide (p.record.kref ≠ w.key.1 ∨ p.record.stretch ≠ w.stretch) := es.trans (decide_eq_decide.2 .rfl)
    refine ⟨k.kept hc, by rw [k.t], rfl, ?_, nofun, ?_⟩
    · rw [hm, if_pos (by simp)]; exact .mine f (k.t ▸ hn)
    · rw [Adds, hm, k.t]; exact ⟨rfl, rfl⟩

theorem test_V (a : Bytes) (pw : Option Bytes) {x} (hx : pw.or (z.t.site.pw.map Prod.snd) = some x) {new new' nx}
    (hn : News (z.t.site.pw.map Prod.snd) new new' nx) (s : State K St SK) (hn' : new' = none → nx = (pw.isNone || (s.held a).isSome))
    (hs : s.records a = z.d.records a) (hr : Holds z.t.site.made a (z.d.records a) (s.held a) (z.l.2.records a)) :
    V shape rates @win z (Account.test shape w a x new) (Way.test shape c w a pw new')
      (Went tenant z (s.tries a pw) nx) (Fell tenant z) := by
  have z0 : z.Calm z := ⟨hd, rfl, rfl, rfl⟩
  have hg : z.l.1.get = z.d.get := by rw [hd]
  have no (y) : Fell tenant z y z := ⟨z0.kept hc, rfl, rfl, rfl⟩
  have n0 {r t} : Plans (z.t.site.pw.map Prod.snd) none none nx false r t := ⟨rfl, nofun, nofun⟩
  have mv : new.isNone = new'.isNone := by
    obtain ⟨rfl, -, e₃⟩ := hn
    rcases new' with _ | _ | _
    · rfl
    · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (e₃ rfl); simp [e]
    · rfl
  have news (b : Prop) [Decidable b] {r} (hr : r = (pw.isNone || (s.held a).isSome)) :
      Plans (z.t.site.pw.map Prod.snd) (new.or (if decide b then some x else none))
      (new'.or (if b then some pw else none)) nx new'.isNone r b := by
    obtain ⟨rfl, e₂, e₃⟩ := hn
    rcases new' with _ | q
    · by_cases h : b <;> simp [Plans, h, hr, hn' rfl]
    · refine ⟨?_, e₂, e₃⟩
      rcases q with _ | q
      · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (e₃ rfl); simp [e]
      · rfl
  unfold Account.test
  rw [mv]
  have absent (e : z.d.records a = none) := against_V (shape := shape) (rates := rates) (win := @win) g hd hc a pw hx none none
    (.inl rfl) (mark := s.tries a pw) (fun _ => none) (fun e => ⟨e.1.symm, n0⟩) fun _ _ => by simp [State.tries, record, hs, e]
  have retired (b h) (hh : h.length = 32) (e : z.d.records a = some b) : V shape rates @win z
      (party (lift (w.blank h).bytes) >>= fun y => (fun o => .send o.1 (.check o.2.1 none none false)) <$> party (verify shape w a x (some y)))
      (Way.own (party (lift (w.blank h).bytes)) >>= fun y => Way.against shape c w a pw (some y) w.key.1 none none false)
      (Went tenant z (s.tries a pw) nx) (Fell tenant z) := by
    refine (((Frames.party (SpP.lift _)).own hd).mono (fun _ _ _ y => y)
      fun _ _ y => ⟨y.kept hc, by rw [y.t], by rw [y.t]; exact ⟨rfl, rfl⟩⟩).bind ?_
    rintro y _ z' ⟨rfl, ey, k⟩
    refine (against_V (k.t ▸ g) k.desk (k.kept hc).core a pw (k.t ▸ hx) (some y) none (.inr rfl) (fun _ => none)
      (fun {R} e' => ⟨?_, k.t ▸ n0⟩) fun _ _ => by simp [State.tries, record, hs, e]).mono
      (fun _ _ _ v => ⟨k.then v.1, k.t ▸ v.2⟩) fun _ _ v => ⟨k.then v.1, k.t ▸ v.2⟩
    cases (Record.read_eq_ok.2 ⟨hh, g.ok.2, List.length_replicate, ey⟩).symm.trans e'
    rfl
  refine V.lookup (fun e => V.get ?_) (fun e => V.get ?_) fun e => V.get ?_
  · rw [if_neg (by rw [hg, e]; decide)]
    revert hr
    rcases z.l.2.records a with _ | b | i
    · rintro ⟨p, -⟩; rw [p]; exact absent p
    · rintro ⟨p, q⟩
      rw [p]
      simp only [if_neg (show ¬ z.l.1.get = .odd by rw [hg, e]; decide), Sum.elim_inl, pure_bind]
      rcases hR : Record.read.all b with _ | R
      · exact .throw (no _)
      simp only [Except.toOption, Option.map_some]
      split
      · exact against_V g hd hc a pw hx (some b) (some b) (.inl rfl) (fun st => new.or (if st then some x else none))
          (fun e' => by cases hR.symm.trans e'; exact ⟨rfl, news _ (by simp [q])⟩) fun _ _ => by simp [State.tries, q, hs, p]
      · exact retired b _ (Record.read_eq_ok.1 hR).1 p
    rintro ⟨m, hm, rfl, p, q⟩
    obtain ⟨⟨D, y⟩, hp⟩ := Option.isSome_iff_exists.1 (hc.some (by rintro e; simp [e] at hm))
    obtain ⟨v, hq, -, -, ht, R, hR, e₁, e₂, e₃, -⟩ : ∃ q, z.l.2.made[i]? = some q ∧ MadeOk tenant q m := by
      have := Obl.forall₂_get hc.made i
      rw [hm] at this
      generalize z.l.2.made[i]? = o at this
      cases this; exact ⟨_, rfl, ‹_›⟩
    rw [p]
    simp only [if_neg (show ¬ z.l.1.get = .odd by rw [hg, e]; decide), Sum.elim_inr, pure_bind, hq, hR, Option.map_some,
      ← e₁, ← e₂, ← e₃]
    split
    swap
    · exact retired _ _ (Record.read_eq_ok.1 hR).1 p
    have hx' : pw.getD y = x := by rw [hp] at hx; cases pw <;> simpa using hx
    rw [(Web.Calm.verify ..).party]
    refine ((V.opens (Says.verify g.ok m.account x (some m.record)) (·.1) _ (call_began (tenant := tenant)
      (kind := .own i pw.isNone) (h := rfl) (by
        have : { c with tenant := m.tenant } = c := by rw [ht, ← g.named]
        simp only [Raid.Site.step, hm, Option.elim, this, begin_eq g, hp, need, pure_bind, hx']; rfl))).mono
        (fun _ _ _ y => y) ?_).map ?_
    · rintro _ _ ⟨e, rfl⟩; exact ⟨kept_began hd hc _, rfl, rfl, rfl⟩
    rintro ⟨msg, p, st⟩ _ _ ⟨⟨f, ea, e, es⟩, rfl, rfl⟩
    dsimp only at es f e ea
    obtain rfl : st = decide (p.record.kref ≠ w.key.1 ∨ p.record.stretch ≠ w.stretch) := es.trans (decide_eq_decide.2 .rfl)
    obtain rfl : R = p.record := Except.ok.inj (hR.symm.trans e)
    have mk (j : Account.Job St) (hj : (record j).isSome) : s.tries m.account pw j = if pw.isNone then .right else .guess := by
      simp only [State.tries, hj, q, Option.isSome_some, and_self, if_true, Option.isNone_iff_eq_none]
    refine ⟨kept_began hd hc _, rfl, rfl, ?_, by rintro _ ⟨⟩; exact hc.calls.ge, ?_⟩
    · rw [mk _ rfl, ← show p.account = m.account from ea]
      exact .again f (news _ (by simp [q])) (by simp [began, Except.map, hp]) (began_job hc ..) hm
    · rw [Adds, mk _ rfl]; cases pw <;> exact ⟨rfl, rfl⟩
  · rw [if_pos (hg.trans e)]
    exact .throw (no _)
  · rw [if_neg (by rw [hg, e]; decide)]
    revert hr
    have o := hg.trans e
    rcases z.l.2.records a with _ | b | i
    · rintro ⟨p, -⟩; rw [p]; exact absent p
    · rintro ⟨p, -⟩; rw [p]; simp only [if_pos o]; exact .throw (no _)
    · rintro ⟨_, _, _, p, -⟩; rw [p]; simp only [if_pos o]; exact .throw (no _)

end Sylvanite.Pw.Yard
