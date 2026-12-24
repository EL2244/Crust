import RobustTools.Proof.BatchToTurnsSpec
/-! The invariant that excludes acts out of turn, in three parts: courses and the runs behind them, tallies and locks, and the reasons
for verdicts and spoils. -/
noncomputable section
namespace RobustTools.Proof.Batch.Turns
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}

def ridOf : G.Run → Option G.Dg | .joining L | .live L => some L.view.rid | .passed rid _ => some rid | _ => none
theorem ridOf_living {r : G.Run} {L} (e : living r = some L) : ridOf r = some L.view.rid := by
  cases r <;> cases e <;> rfl
theorem hist_of_rid {m : Mid G} {Γ : Ghost G} {i n rid} (e : ridOf (realRun m Γ i n) = some rid) : ∃ h, Γ.hist i n = some h ∧ h.rid = rid := by
  unfold realRun at e
  split at e
  · exact ⟨_, ‹_›, Option.some.inj e⟩
  · exact ⟨_, ‹_›, Option.some.inj e⟩
  · split at e
    · exact ⟨_, ‹_›, Option.some.inj e⟩
    · cases e
  · cases e
theorem sane_one (hX : X.Ok M) {s} (h : Sane X M s) {i n n' rid} (e : ridOf (s.1.runs i n) = some rid) (e' : ridOf (s.1.runs i n') = some rid) :
    n = n' := by
  obtain ⟨m, Γ, u, k, e₁, -⟩ := h
  rw [← (congrArg Real.runs e₁ : realRun m Γ = s.1.runs)] at e e'
  obtain ⟨h, hh, a⟩ := hist_of_rid e
  obtain ⟨h', hh', b⟩ := hist_of_rid e'
  exact (k.same_run hX hh hh' (a.trans b.symm)).1
theorem sane_unused {s} (h : Sane X M s) {i} (e : (s.1.salt i).isSome) : s.1.runs i (s.1.count i) = .unused := by
  obtain ⟨m, Γ, u, k, e₁, -⟩ := h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 e
  rw [← (congrArg Real.salt e₁ : m.2.1.F.salt = s.1.salt)] at ha
  rw [← (congrArg Real.runs e₁ : realRun m Γ = s.1.runs), ← (congrArg Real.count e₁ : m.2.1.F.count = s.1.count)]
  have := (k.base.salt i a ha).2.2.2.2.1
  show realRun m Γ i (m.2.1.F.count i) = _
  unfold realRun
  rw [(k.idle _ _ this).1]
theorem sane_first (t : G.Table) : Sane X M (realFirst t, Tape.first) :=
  ⟨_, _, t, Inv.first (Classical.arbitrary _), rfl, rfl⟩

variable (G) in
abbrev Runs := G.H → ℕ → Option (Course G)
abbrev honest (P : G.Program) : Finset G.H := P.preparers \ G.corrupt
/-- The steps after a pass of Join, and those after a commit for the check. -/
def Joined (p : Phase) : Prop := p ≠ .joining ∧ p ≠ .over
def Past (p : Phase) : Prop := Joined p ∧ p ≠ .live
def Shut (p : Phase) : Prop := p = .closing ∨ p = .locked ∨ p = .ready
def Locked (p : Phase) : Prop := p = .locked ∨ p = .ready
/-- The run on another view, without its last message. -/
def bare (L : G.Live) (v : G.View) : G.Live := { L with view := v, sent := 0 }

variable (E X) in
structure Tied (h : E.Sim) (R : G.Real) (T : Tb G) (i : G.H) (n : ℕ) (u : Course G) : Prop where
  name : ∃ x, X.parse x = some u.req ∧ T (.name x) = some u.view.rid
  leads : Leads X T u.req.prog u.view.rid u.view
  mem : i ∈ honest u.req.prog
  rid : ridOf (R.runs i n) = some u.view.rid
  base : u.phase ≠ .ready → ∃ L, living (R.runs i n) = some L ∧ L.req = u.req ∧ (h.world u.view.rid = none → L.view = u.view ∧
    (u.phase = .joining → R.runs i n = .joining L) ∧ (Joined u.phase → R.runs i n = .live L))
  calm : h.world u.view.rid = none → h.runs i n = none ∧ u.phase ≠ .dead
  own : h.world u.view.rid ≠ none → u.phase ≠ .ready ∧ ∃ L, h.runs i n = some L ∧ L.req = u.req ∧ L.view = u.view
  zero : u.phase = .joining → u.view.len = 0
  live : u.phase = .live → u.view.len < u.req.prog.last
  shut : Shut u.phase → u.view.len = u.req.prog.last
  chain : 1 ≤ u.view.len → ∃ e a, T (.chain 1 u.view.rid e) = some a ∧ a.1 = (u.view.upto 1).now ∧ u.notes = E.notes e

variable (E X M) in
structure Link (c : Runs G) (h : E.Sim) (R : G.Real) (a : Aux G) (T : Tape G) : Prop where
  sane : Sane X M (R, T)
  copies : h.base.runs = mirrors R
  known : h.base.known = R.known
  spoiled : ∀ rid, a.spoiled rid ↔ h.world rid ≠ none
  store : R.store = fun _ _ => none
  las : ∀ i n L, living (R.runs i n) = some L → L.las = 0
  tied : ∀ i n u, c i n = some u → Tied E X h R T.tab i n u
  idle : ∀ i n, c i n = none → R.runs i n = .unused ∧ h.runs i n = none
  all : ∀ rid, h.world rid ≠ none → ∃ l n u, c l n = some u ∧ u.view.rid = rid ∧
    ∀ l' ∈ honest u.req.prog, ∃ n' u', c l' n' = some u' ∧ u'.view.rid = rid
  said : ∀ j v z msg, (j, v, z, msg) ∈ h.said → (∃ n u, c j n = some u ∧ u.view.rid = v.rid) ∧ ∀ n L, living (R.runs j n) = some L →
    L.view.rid = v.rid → (bare L v).message (R.table L.req.prog) j E.entry z = msg

def frameOf (E : Extra G) (X : G.Profile) (check : Bool) (P : G.Program) (rid : G.Dg) : E.tallies.Frame := frame X check P ⟨rid, []⟩
def Dead (c : Runs G) (rid : G.Dg) : Prop := ∃ l n u, c l n = some u ∧ u.view.rid = rid ∧ u.phase = .dead

variable (X) in
structure Book (m : E.Mem) : Prop where
  seat : ∀ κ l x, m.tally.seat κ l = some x → (x.full → m.tally.Others κ x.frame.P l) ∧ ∃ n u, m.runs l n = some u ∧ u.view.rid = κ.1 ∧
    x.frame = frameOf E X κ.2.isSome u.req.prog κ.1 ∧ ∀ g, κ.2 = some g → u.view.now = g ∧ u.view.len = u.req.prog.last ∧ Past u.phase
  shut : ∀ i n u, m.runs i n = some u → Shut u.phase → m.tally.seat (tag true u.view) i ≠ none
  joined : ∀ i n u, m.runs i n = some u → Joined u.phase → ∀ l ∈ honest u.req.prog, m.tally.seat (u.view.rid, none) l ≠ none
  locked : ∀ i n u, m.runs i n = some u → Locked u.phase → (∀ l ∈ honest u.req.prog, m.tally.seat (tag true u.view) l ≠ none) ∧
    (m.tally.tight (tag true u.view) ∨ m.tally.freed (u.view.rid, true))
  ready : ∀ i n u, m.runs i n = some u → u.phase = .ready → ∀ l ∈ honest u.req.prog, m.locks.locked (u.view.rid, true) l
  noted : ∀ i n u, m.runs i n = some u → 1 ≤ u.view.len → (m.locks.noted (u.view.rid, true) i).map (·.2) = some (u.notes i)
  lock : ∀ b l, m.locks.locked b l → ∃ n u, m.runs l n = some u ∧ (u.view.rid, true) = b ∧ Locked u.phase
  freed : ∀ b, m.tally.freed b → b.2 = true ∧ Dead m.runs b.1

variable (X) in
/-- The tested values are zero on the streams of the parties. -/
def Zero (E : Extra G) (R : G.Real) (P : G.Program) (v : G.View) : Prop :=
  ∀ c ∈ X.rings P, testedOn (E := E) P v (R.table P, carOf R P v.rid) c = 0

variable (X) in
structure Why (m : E.Mem) (h : E.Sim) (R : G.Real) : Prop where
  tight : ∀ rid g, m.tally.tight (rid, some g) → (∃ v, h.verdict rid = some (v, True) ∧ v.now = g) ∨ Dead m.runs rid
  verdict : ∀ rid v ok, h.verdict rid = some (v, ok) → v.rid = rid ∧ ∃ P, (honest P).Nonempty ∧
    (∀ l ∈ honest P, ∃ n u, m.runs l n = some u ∧ u.req.prog = P ∧ u.view = v ∧ Past u.phase) ∧
    (h.world rid = none → AllIn (mirrors R) P rid → (ok ↔ Zero X E R P v))
  world : ∀ rid, h.world rid ≠ none → (Dead m.runs rid ∨ ∃ v ok, h.verdict rid = some (v, ok) ∧ ¬ ok) ∧
    (h.shown rid ≠ none ∨ h.verdict rid ≠ none)
  shown : ∀ rid, h.shown rid ≠ none → h.world rid ≠ none ∧ Dead m.runs rid

section Facts
variable {c : Runs G} {m : E.Mem} {h : E.Sim} {R : G.Real} {a : Aux G} {T : Tape G} {i j : G.H} {n n' : ℕ} {u u' : Course G}
theorem Link.one (f : Fine E X M) (k : Link E X M c h R a T) (e : c i n = some u) (e' : c i n' = some u') (q : u.view.rid = u'.view.rid) :
    n = n' ∧ u = u' := by
  obtain rfl := sane_one f.profile k.sane (k.tied _ _ _ e).rid (q ▸ (k.tied _ _ _ e').rid)
  exact ⟨rfl, Option.some.inj (e.symm.trans e')⟩
theorem Link.req (k : Link E X M c h R a T) (e : c i n = some u) (e' : c j n' = some u') (q : u.view.rid = u'.view.rid) : u.req = u'.req := by
  obtain ⟨x, p, t⟩ := (k.tied _ _ _ e).name
  obtain ⟨x', p', t'⟩ := (k.tied _ _ _ e').name
  obtain rfl := k.sane.tidy.name_eq t (q ▸ t')
  exact Option.some.inj (p.symm.trans p')
theorem Link.view (k : Link E X M c h R a T) (e : c i n = some u) (e' : c j n' = some u') (q : u.view.now = u'.view.now) : u.view = u'.view := by
  obtain ⟨x, p, t⟩ := (k.tied _ _ _ e).name
  obtain ⟨x', p', t'⟩ := (k.tied _ _ _ e').name
  exact (Leads.unique k.sane.tidy p p' t t' (k.tied _ _ _ e).leads (k.tied _ _ _ e').leads q).2.2.2
theorem Link.notes (k : Link E X M c h R a T) (e : c i n = some u) (e' : c j n' = some u') (q : u.view = u'.view) (l : 1 ≤ u.view.len) :
    u.notes = u'.notes := by
  obtain ⟨s, b, t, d, r⟩ := (k.tied _ _ _ e).chain l
  obtain ⟨s', b', t', d', r'⟩ := (k.tied _ _ _ e').chain (q ▸ l)
  have := k.sane.tidy.once _ _ _ _ b.1 t t' rfl (congrArg some (d'.trans (q ▸ d.symm)))
  rw [r, r', (Setting.Hash.chain.inj this).2.2]
theorem Link.shape (f : Fine E X M) (k : Link E X M c h R a T) (e : c i n = some u) : u.req.prog.Shape X ∧ Robust u.req.prog := by
  obtain ⟨x, p, -⟩ := (k.tied _ _ _ e).name
  exact ⟨(f.profile.good x _ p).1.shape, f.robust x _ p⟩
theorem one_le_last {P : G.Program} (s : P.Shape X) : 1 ≤ P.last :=
  s.depth.trans ((Nat.le_add_right _ _).trans (le_max_right _ _))
theorem Link.lone (f : Fine E X M) (k : Link E X M c h R a T) (e : c i n = some u) : Lone c u := fun _ _ _ e' q =>
  ⟨k.req e' e q, fun _ _ e'' q' => (k.one f e'' e' (q'.trans q.symm)).1⟩
theorem Link.behind (k : Link E X M c h R a T) (e : c i n = some u) (p : u.phase ≠ .ready) : Behind h i n u := by
  obtain ⟨L, a, b, d⟩ := (k.tied _ _ _ e).base p
  refine ⟨⟨copy L, k.copies ▸ copied_mirror.2 ⟨L, a, rfl⟩, b, ?_, fun w => (d w).1⟩, fun w => ((k.tied _ _ _ e).own w).2⟩
  exact Option.some.inj ((ridOf_living a).symm.trans (k.tied _ _ _ e).rid)
/-- If all honest preparers have a course on the name and none is ready, all run on it. -/
theorem Link.allIn (k : Link E X M c h R a T) (e : c i n = some u)
    (all : ∀ l ∈ honest u.req.prog, ∃ n' u', c l n' = some u' ∧ u'.view.rid = u.view.rid ∧ u'.phase ≠ .ready) :
    AllIn (mirrors R) u.req.prog u.view.rid := ⟨⟨i, (k.tied _ _ _ e).mem⟩, fun l hl => by
  obtain ⟨n', u', e', q, p⟩ := all l hl
  obtain ⟨⟨d, a, b, r, -⟩, -⟩ := k.behind e' p
  exact ⟨n', d, k.copies ▸ a, by rw [b, k.req e' e q], r.trans q⟩⟩
/-- A seat has a course with the request of each course on its name. -/
theorem Book.course (b : Book X m) (k : Link E X M m.runs h R a T) (e : m.runs i n = some u) {g l} (s : m.tally.seat (u.view.rid, g) l ≠ none) :
    ∃ n' u', m.runs l n' = some u' ∧ u'.view.rid = u.view.rid ∧ u'.req = u.req ∧
      ∀ g', g = some g' → u'.view.now = g' ∧ u'.view.len = u'.req.prog.last ∧ Past u'.phase := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 s
  obtain ⟨-, n', u', e', q, -, r⟩ := b.seat _ _ _ hx
  exact ⟨n', u', e', q, k.req e' e q, r⟩
/-- Nobody is ready on the name of a course that has not locked. -/
theorem Book.unready (f : Fine E X M) (b : Book X m) (k : Link E X M m.runs h R a T) (e : m.runs i n = some u) (p : ¬ Locked u.phase)
    (e' : m.runs j n' = some u') (q : u'.view.rid = u.view.rid) : u'.phase ≠ .ready := fun r => by
  obtain ⟨n'', u'', e'', s, t⟩ := b.lock _ _ (b.ready _ _ _ e' r i (k.req e' e q ▸ (k.tied _ _ _ e).mem))
  exact p ((k.one f e'' e ((Prod.mk.inj s).1.trans q)).2 ▸ t)
/-- If all honest preparers have a seat for Join and the course has not locked, all run on its name. -/
theorem Book.allIn (f : Fine E X M) (b : Book X m) (k : Link E X M m.runs h R a T) (e : m.runs i n = some u) (p : ¬ Locked u.phase)
    (s : ∀ l ∈ honest u.req.prog, m.tally.seat (u.view.rid, none) l ≠ none) : AllIn (mirrors R) u.req.prog u.view.rid :=
  k.allIn e fun l hl => let ⟨n', u', e', q, _⟩ := b.course k e (s l hl); ⟨n', u', e', q, b.unready f k e p e' q⟩
/-- A verdict on the name means that the course is past its commit. -/
theorem Why.past (f : Fine E X M) (w : Why X m h R) (k : Link E X M m.runs h R a T) (e : m.runs i n = some u) {v ok}
    (s : h.verdict u.view.rid = some (v, ok)) : u.view = v ∧ Past u.phase := by
  obtain ⟨q, P, ⟨l, hl⟩, all, -⟩ := w.verdict _ _ _ s
  obtain ⟨n₀, u₀, e₀, rfl, v₀, -⟩ := all l hl
  obtain ⟨n', u', e', -, v', p⟩ := all i (k.req e₀ e (by rw [v₀, q]) ▸ (k.tied _ _ _ e).mem)
  obtain ⟨-, rfl⟩ := k.one f e' e (by rw [v', q])
  exact ⟨v', p⟩
end Facts
end RobustTools.Proof.Batch.Turns
