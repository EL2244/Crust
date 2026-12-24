import RobustTools.Proof.BatchToTurnsInv
/-! How the three parts of the invariant move. -/
noncomputable section
namespace RobustTools.Proof.Batch.Turns
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}
  {c : Runs G} {m m' : E.Mem} {h h' : E.Sim} {R R' : G.Real} {a a' : Aux G} {T T' : Tape G} {i j : G.H} {n n' : ℕ} {u u' : Course G}

theorem put_cases {β : Type} {s : G.H → ℕ → β} {b x : β} (e : put s i n b j n' = x) : (j = i ∧ n' = n ∧ b = x) ∨ (¬ (j = i ∧ n' = n) ∧ s j n' = x) := by
  by_cases q : j = i ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := q
    exact .inl ⟨rfl, rfl, by rwa [Plain.put_self] at e⟩
  · exact .inr ⟨q, by rwa [Plain.put_ne _ _ q] at e⟩
theorem put_eq {A B C : Type} (g : A → B → C) (a b c a' b') :
    update g a (update (g a) b c) a' b' = if a' = a ∧ b' = b then c else g a' b' := by
  by_cases k : a' = a
  · subst k
    by_cases l : b' = b <;> simp [l]
  · simp [k]
theorem put_same {β : Type} (s : G.H → ℕ → β) : put s i n (s i n) = s := by simp [put]
/-- A course that is there stays, or gives way to the new one. -/
theorem put_keeps (e : c i n = some u) {w} (e' : c j n' = some w) :
    ∃ w', put c i n (some u') j n' = some w' ∧ (w' = w ∨ (w = u ∧ w' = u')) := by
  by_cases q : j = i ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := q
    exact ⟨u', Plain.put_self .., .inr ⟨Option.some.inj (e'.symm.trans e), rfl⟩⟩
  · exact ⟨w, by rwa [Plain.put_ne _ _ q], .inl rfl⟩
theorem put_new (e : c i n = none) {w} (e' : c j n' = some w) : put c i n (some u') j n' = some w := by
  rw [Plain.put_ne _ _ fun q => (by rw [q.1, q.2, e] at e'; cases e'), e']

theorem Tied.congr {t t' : Tb G} (k : Tied E X h R t i n u) (g : Grows t t') (r : R'.runs i n = R.runs i n) (s : h'.runs i n = h.runs i n)
    (w : h'.world u.view.rid = h.world u.view.rid) : Tied E X h' R' t' i n u :=
  ⟨k.name.imp fun _ x => ⟨x.1, g _ _ x.2⟩, k.leads.mono g, k.mem, r ▸ k.rid, r ▸ w ▸ k.base, s ▸ w ▸ k.calm, s ▸ w ▸ k.own, k.zero, k.live, k.shut,
    fun l => let ⟨e, b, x, y⟩ := k.chain l; ⟨e, b, g _ _ x, y⟩⟩

/-- Each run that lives has lived before, with the same secrets. -/
def Back (R R' : G.Real) : Prop := R'.hid = R.hid ∧ R'.known = R.known ∧ R'.store = R.store ∧ ∀ j n L', living (R'.runs j n) = some L' →
  ∃ L, living (R.runs j n) = some L ∧ L.view.rid = L'.view.rid ∧ ∀ v, bare L v = bare L' v
theorem Back.table (b : Back R R') (P : G.Program) : R'.table P = R.table P := by simp only [Real.table, b.1, b.2.1]
theorem Back.of_runs (a : R'.hid = R.hid) (b : R'.known = R.known) (s : R'.store = R.store) (r : R'.runs = R.runs) : Back R R' :=
  ⟨a, b, s, fun _ _ L e => ⟨L, r ▸ e, rfl, fun _ => rfl⟩⟩
theorem Back.put {r} (a : R'.hid = R.hid) (b : R'.known = R.known) (s : R'.store = R.store) (e : R'.runs = put R.runs i n r)
    (k : ∀ L', living r = some L' → ∃ L, living (R.runs i n) = some L ∧ L.view.rid = L'.view.rid ∧ ∀ v, bare L v = bare L' v) : Back R R' :=
  ⟨a, b, s, fun j n' L' q => by
    rw [e] at q
    rcases put_cases (rfl : Setting.put R.runs i n r j n' = _) with ⟨rfl, rfl, z⟩ | ⟨-, z⟩
    exacts [k L' (z ▸ q), ⟨L', z ▸ q, rfl, fun _ => rfl⟩]⟩

theorem Link.move (k : Link E X M c h R a T) (e : c i n = some u) (sane : Sane X M (R', T')) (g : Grows T.tab T'.tab) (back : Back R R')
    (runs : ∀ j n', ¬ (j = i ∧ n' = n) → R'.runs j n' = R.runs j n' ∧ h'.runs j n' = h.runs j n') (copies : h'.base.runs = mirrors R')
    (known : h'.base.known = h.base.known) (world : h'.world = h.world) (rid : u'.view.rid = u.view.rid) (req : u'.req = u.req)
    (tied : Tied E X h' R' T'.tab i n u') (said : ∀ j v z msg, (j, v, z, msg) ∈ h'.said → (j, v, z, msg) ∈ h.said ∨ (j = i ∧
      v.rid = u.view.rid ∧ ∀ n L, living (R'.runs i n) = some L → L.view.rid = v.rid →
        (bare L v).message (R'.table L.req.prog) i E.entry z = msg)) : Link E X M (put c i n (some u')) h' R' a T' := by
  have keep {j n' w} (q : c j n' = some w) : ∃ w', put c i n (some u') j n' = some w' ∧ w'.view.rid = w.view.rid ∧ w'.req = w.req := by
    obtain ⟨w', a, rfl | ⟨rfl, rfl⟩⟩ := put_keeps (u' := u') e q
    exacts [⟨_, a, rfl, rfl⟩, ⟨_, a, rid, req⟩]
  refine ⟨sane, copies, known.trans (k.known.trans back.2.1.symm), world ▸ k.spoiled, back.2.2.1.trans k.store, fun j n' L' q => ?_,
    fun j n' w q => ?_, fun j n' q => ?_, fun r q => ?_, fun j v z msg q => ?_⟩
  · obtain ⟨L, a, -, b⟩ := back.2.2.2 j n' L' q
    exact (congrArg Live.las (b L.view)).symm.trans (k.las j n' L a)
  · rcases put_cases q with ⟨rfl, rfl, z⟩ | ⟨z, q⟩
    · exact Option.some.inj z ▸ tied
    · exact (k.tied j n' w q).congr g (runs _ _ z).1 (runs _ _ z).2 (by rw [world])
  · rcases put_cases q with ⟨-, -, z⟩ | ⟨z, q⟩
    · cases z
    · rw [(runs _ _ z).1, (runs _ _ z).2]; exact k.idle _ _ q
  · obtain ⟨l, n', w, b, d, all⟩ := k.all r (world ▸ q)
    obtain ⟨w', b', d', r'⟩ := keep b
    refine ⟨l, n', w', b', d'.trans d, fun l' hl => ?_⟩
    obtain ⟨n'', w'', x, y⟩ := all l' (r' ▸ hl)
    obtain ⟨w₃, x', y', -⟩ := keep x
    exact ⟨n'', w₃, x', y'.trans y⟩
  · rcases said j v z msg q with q | ⟨rfl, r, s⟩
    · obtain ⟨⟨n', w, b, d⟩, s⟩ := k.said j v z msg q
      obtain ⟨w', b', d', -⟩ := keep b
      refine ⟨⟨n', w', b', d'.trans d⟩, fun n'' L' x y => ?_⟩
      obtain ⟨L, x', y', z'⟩ := back.2.2.2 j n'' L' x
      rw [← z' v, back.table, ← show L.req = L'.req from (congrArg Live.req (z' v) :)]
      exact s n'' L x' (y'.trans y)
    · exact ⟨⟨n, u', Plain.put_self .., rid.trans r.symm⟩, s⟩

/-- No course changes, and no run. -/
theorem Link.stay (k : Link E X M c h R a T) (sane : Sane X M (R', T')) (g : Grows T.tab T'.tab) (runs : R'.runs = R.runs)
    (store : R'.store = R.store) (table : R.known.isSome → ∀ P, R'.table P = R.table P) (copies : h'.base.runs = mirrors R')
    (known : h'.base.known = R'.known) (world : h'.world = h.world) (own : h'.runs = h.runs) (said : h'.said = h.said) :
    Link E X M c h' R' a T' :=
  ⟨sane, copies, known, world ▸ k.spoiled, store.trans k.store, runs ▸ k.las, fun j n' w q => (k.tied j n' w q).congr g (by rw [runs])
    (by rw [own]) (by rw [world]), runs ▸ own ▸ k.idle, world ▸ k.all, fun j v z msg q => ⟨(k.said j v z msg (said ▸ q)).1, fun n L x y => by
      obtain ⟨_, -, -, -, -, -, kn⟩ := k.sane.run (runs ▸ x : living (R.runs j n) = some L)
      rw [table kn]
      exact (k.said j v z msg (said ▸ q)).2 n L (runs ▸ x) y⟩⟩

/-- A change of the step of a course alone. -/
theorem Link.phase (k : Link E X M c h R a T) (e : c i n = some u) (rid : u'.view.rid = u.view.rid) (req : u'.req = u.req)
    (tied : Tied E X h R T.tab i n u') : Link E X M (put c i n (some u')) h R a T :=
  k.move e k.sane (.refl _) (.of_runs rfl rfl rfl rfl) (fun _ _ _ => ⟨rfl, rfl⟩) k.copies rfl rfl rid req tied fun _ _ _ _ q => .inl q

/-! ## Tallies and locks -/

/-- How a course may move. -/
structure Moves (u u' : Course G) : Prop where
  req : u'.req = u.req
  rid : u'.view.rid = u.view.rid
  past : Past u.phase → u'.view = u.view ∧ Past u'.phase
  locked : Locked u.phase → Locked u'.phase
  dead : u.phase = .dead → u'.phase = .dead
theorem Moves.refl : Moves u u := ⟨rfl, rfl, fun p => ⟨rfl, p⟩, id, id⟩
theorem put_moves (e : c i n = some u) (mv : Moves u u') {w} (e' : c j n' = some w) :
    ∃ w', put c i n (some u') j n' = some w' ∧ Moves w w' := by
  obtain ⟨w', a, rfl | ⟨rfl, rfl⟩⟩ := put_keeps (u' := u') e e'
  exacts [⟨_, a, .refl⟩, ⟨_, a, mv⟩]
/-- Each course stays or moves. -/
def Onward (c c' : Runs G) : Prop := ∀ j n w, c j n = some w → ∃ w', c' j n = some w' ∧ Moves w w'
theorem Dead.mono {c' : Runs G} {rid} (o : Onward c c') (d : Dead c rid) : Dead c' rid :=
  let ⟨l, n, w, a, b, p⟩ := d; let ⟨w', a', mv⟩ := o l n w a; ⟨l, n, w', a', mv.rid.trans b, mv.dead p⟩

/-- What the book asks of one course. -/
structure Filed (m : E.Mem) (i : G.H) (u : Course G) : Prop where
  shut : Shut u.phase → m.tally.seat (tag true u.view) i ≠ none
  joined : Joined u.phase → ∀ l ∈ honest u.req.prog, m.tally.seat (u.view.rid, none) l ≠ none
  locked : Locked u.phase → (∀ l ∈ honest u.req.prog, m.tally.seat (tag true u.view) l ≠ none) ∧
    (m.tally.tight (tag true u.view) ∨ m.tally.freed (u.view.rid, true))
  ready : u.phase = .ready → ∀ l ∈ honest u.req.prog, m.locks.locked (u.view.rid, true) l
  noted : 1 ≤ u.view.len → (m.locks.noted (u.view.rid, true) i).map (·.2) = some (u.notes i)
theorem Book.filed (b : Book X m) (e : m.runs i n = some u) : Filed m i u :=
  ⟨b.shut _ _ _ e, b.joined _ _ _ e, b.locked _ _ _ e, b.ready _ _ _ e, b.noted _ _ _ e⟩

theorem Book.put (b : Book X m) (o : Onward m.runs (m.put i n u').runs) (k : Filed m i u') : Book X (m.put i n u') := by
  have each {j n' w} (q : (m.put i n u').runs j n' = some w) : Filed m j w := by
    rcases put_cases q with ⟨rfl, rfl, z⟩ | ⟨-, q⟩
    exacts [Option.some.inj z ▸ k, b.filed q]
  refine ⟨fun κ l x q => ?_, fun _ _ _ q => (each q).shut, fun _ _ _ q => (each q).joined, fun _ _ _ q => (each q).locked,
    fun _ _ _ q => (each q).ready, fun _ _ _ q => (each q).noted, fun d l q => ?_, fun d q => (b.freed d q).imp_right (Dead.mono o)⟩
  · obtain ⟨s, n', w, e, r, fr, t⟩ := b.seat κ l x q
    obtain ⟨w', e', mv⟩ := o _ _ _ e
    refine ⟨s, n', w', e', mv.rid.trans r, mv.req ▸ fr, fun g z => ?_⟩
    obtain ⟨t₁, t₂, t₃⟩ := t g z
    exact ⟨(mv.past t₃).1 ▸ t₁, mv.req ▸ (mv.past t₃).1 ▸ t₂, (mv.past t₃).2⟩
  · obtain ⟨n', w, e, r, p⟩ := b.lock d l q
    obtain ⟨w', e', mv⟩ := o _ _ _ e
    exact ⟨n', w', e', mv.rid ▸ r, mv.locked p⟩

/-- One seat is written, and all seats stay. -/
theorem Book.seated (b : Book X m) {κ x} {tight : E.tallies.Key → Prop} (full : x.full → m.tally.Others κ x.frame.P j)
    (new : ∃ n u, m.runs j n = some u ∧ u.view.rid = κ.1 ∧ x.frame = frameOf E X κ.2.isSome u.req.prog κ.1 ∧
      ∀ g, κ.2 = some g → u.view.now = g ∧ u.view.len = u.req.prog.last ∧ Past u.phase)
    (same : ∀ i n u, m.runs i n = some u → Locked u.phase → m.tally.tight (tag true u.view) → tight (tag true u.view)) :
    Book X { m with tally := Committing.State.put { m.tally with tight := tight } κ j x } := by
  have up {κ' l} (q : m.tally.seat κ' l ≠ none) : (Committing.State.put { m.tally with tight := tight } κ j x).seat κ' l ≠ none := by
    simp only [Committing.State.put, put_eq]
    split_ifs
    exacts [nofun, q]
  refine ⟨fun κ' l y q => ?_, fun _ _ _ q p => up (b.shut _ _ _ q p), fun _ _ _ q p l hl => up (b.joined _ _ _ q p l hl),
    fun _ _ _ q p => ⟨fun l hl => up ((b.locked _ _ _ q p).1 l hl), (b.locked _ _ _ q p).2.imp_left (same _ _ _ q p)⟩, b.ready, b.noted,
    b.lock, b.freed⟩
  simp only [Committing.State.put, put_eq] at q
  split_ifs at q with z
  · obtain ⟨rfl, rfl⟩ := z
    obtain rfl := Option.some.inj q
    exact ⟨fun s l hl => up (full s l hl), new⟩
  · exact ⟨fun s l' hl => up ((b.seat _ _ _ q).1 s l' hl), (b.seat _ _ _ q).2⟩
/-- A seat is written again, with its frame. -/
theorem Book.again (b : Book X m) {κ x x'} (e : m.tally.seat κ j = some x) (fr : x'.frame = x.frame)
    (full : x'.full → x.full ∨ m.tally.Others κ x.frame.P j) : Book X { m with tally := m.tally.put κ j x' } :=
  b.seated (tight := m.tally.tight) (fun s => fr ▸ (full s).elim (b.seat _ _ _ e).1 id) (fr ▸ (b.seat _ _ _ e).2) fun _ _ _ _ _ => id
theorem Book.locks (b : Book X m) {v : E.locks.State} (noted : ∀ d l y, m.locks.noted d l = some y → v.noted d l = some y)
    (more : ∀ d l, m.locks.locked d l → v.locked d l)
    (new : ∀ d l, v.locked d l → m.locks.locked d l ∨ ∃ n u, m.runs l n = some u ∧ (u.view.rid, true) = d ∧ Locked u.phase) :
    Book X { m with locks := v } :=
  ⟨b.seat, b.shut, b.joined, b.locked, fun _ _ _ q p l hl => more _ _ (b.ready _ _ _ q p l hl), fun _ _ _ q p => by
    obtain ⟨y, s, t⟩ := Option.map_eq_some_iff.1 (b.noted _ _ _ q p)
    exact Option.map_eq_some_iff.2 ⟨y, noted _ _ _ s, t⟩, fun d l q => (new d l q).elim (b.lock d l) id, b.freed⟩
theorem Book.free (b : Book X m) {rid} (d : Dead m.runs rid) :
    Book X { m with tally := { m.tally with freed := update m.tally.freed (rid, true) True } } :=
  ⟨b.seat, b.shut, b.joined, fun _ _ w q p => ⟨(b.locked _ _ _ q p).1, (b.locked _ _ _ q p).2.imp_right fun z => by
    by_cases s : (w.view.rid, true) = (rid, true)
    · simp only [s, update_self]
    · simp only [update_of_ne s, z]⟩, b.ready, b.noted, b.lock, fun k q => by
    by_cases s : k = (rid, true)
    · subst s; exact ⟨rfl, d⟩
    · exact b.freed k (by simpa only [update_of_ne s] using q)⟩

/-! ## Reasons -/

theorem Back.zero (f : Fine E X M) (b : Back R R') (s : Sane X M (R, T)) (s' : Sane X M (R', T')) {P v} (all : AllIn (mirrors R') P v.rid) :
    AllIn (mirrors R) P v.rid ∧ (Zero X E R' P v ↔ Zero X E R P v) := by
  have one (l) (hl : l ∈ honest P) : ∃ n L L', living (R.runs l n) = some L ∧ living (R'.runs l n) = some L' ∧ L.req.prog = P ∧
      L.view.rid = v.rid ∧ L'.view.rid = v.rid ∧ L.car = L'.car := by
    obtain ⟨n, L', e, p, q⟩ := AllIn.run (s := (R', T')) all hl
    obtain ⟨L, x, y, z⟩ := b.2.2.2 l n L' e
    exact ⟨n, L, L', x, e, (congrArg (·.req.prog) (z v)).trans p, y.trans q, q, (congrArg Live.car (z v) :)⟩
  refine ⟨⟨all.1, fun l hl => let ⟨n, L, _, x, _, p, q, _⟩ := one l hl; ⟨n, copy L, copied_mirror.2 ⟨L, x, rfl⟩, p, q⟩⟩, ?_⟩
  have car : carOf R' P v.rid = carOf R P v.rid := by
    funext k d
    simp only [carOf, carAt, SeedEngine.lagrange]
    refine congrArg (Option.getD · 0) (congrArg (Option.map · _) (funext fun _ => sum_congr rfl fun l hl => ?_))
    obtain ⟨n, L, L', x, x', -, q, q', z⟩ := one l hl
    have e₁ : runOn R v.rid l = some L := q ▸ s.runOn f.profile x
    have e₂ : runOn R' v.rid l = some L' := q' ▸ s'.runOn f.profile x'
    rw [e₁, e₂, Option.map_some, Option.map_some, z]
  rw [Zero, Zero, car, b.table]

theorem Why.move (f : Fine E X M) (w : Why X m h R) (s : Sane X M (R, T)) (s' : Sane X M (R', T')) (b : Back R R') (o : Onward m.runs m'.runs)
    (tight : ∀ rid g, m'.tally.tight (rid, some g) → m.tally.tight (rid, some g)) (verdict : h'.verdict = h.verdict)
    (world : h'.world = h.world) (shown : h'.shown = h.shown) : Why X m' h' R' := by
  refine ⟨fun rid g q => verdict ▸ (w.tight rid g (tight _ _ q)).imp_right (Dead.mono o), fun rid v ok q => ?_,
    fun rid q => verdict ▸ shown ▸ (w.world rid (world ▸ q)).imp_left (Or.imp_left (Dead.mono o)),
    fun rid q => world ▸ (w.shown rid (shown ▸ q)).imp_right (Dead.mono o)⟩
  obtain ⟨rfl, P, ne, all, z⟩ := w.verdict rid v ok (verdict ▸ q)
  refine ⟨rfl, P, ne, fun l hl => ?_, fun x y => ?_⟩
  · obtain ⟨n, u, e, p, t, r⟩ := all l hl
    obtain ⟨u', e', mv⟩ := o _ _ _ e
    exact ⟨n, u', e', mv.req ▸ p, (mv.past r).1.trans t, (mv.past r).2⟩
  · rw [(b.zero f s s' y).2]
    exact z (world ▸ x) (b.zero f s s' y).1

end RobustTools.Proof.Batch.Turns
