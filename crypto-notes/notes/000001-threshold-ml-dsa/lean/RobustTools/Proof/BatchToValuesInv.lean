import RobustTools.Proof.BatchToValuesReal
import RobustTools.Proof.BatchToValuesSums
/-! The invariant between the log of entries and the state of the layer, and the steps that add no entry. -/
noncomputable section
namespace RobustTools.Proof.Batch.Values
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G}

variable (G) in
abbrev Courses := G.H → ℕ → Option (Course G)
/-- The run that the party holds. -/
def cur (h : E.Sim) (R : G.Real) (i : G.H) (n : ℕ) : Option G.Live := h.runs i n <|> living (R.runs i n)
/-- The course takes no further reply. -/
def Shut (p : Phase) : Prop := p ≠ .joining ∧ p ≠ .live

/-- The values of a spoiled name, and the runs that were built from them. -/
structure Built (c : Courses G) (h : E.Sim) (R : G.Real) (rid : G.Dg) (P : G.Program) (t : G.Table) (car : G.Cars) (T : G.Track) : Prop where
  any : (P.preparers \ G.corrupt).Nonempty
  table : t = R.table P
  known : R.known.isSome
  mem : ∀ k b, car k b ∈ (G.kind k).W
  vals : T.vals = P.open' fun k b => (P.reads k b).map fun _ => car k b
  all : ∀ l ∈ P.preparers \ G.corrupt, ∃ n u Lr Lv x, c l n = some u ∧ u.view.rid = rid ∧ h.runs l n = some Lr ∧
    living (R.runs l n) = some Lv ∧ Lv.req.prog = P ∧ Lv.view.rid = rid ∧ Stays (rebuilt T car l (copy Lv) x) Lr

variable (X : G.Profile) (M : G.Program → G.Matching) (c : Courses G) (h : E.Sim) (R : G.Real)
structure Base : Prop where
  firm : ∃ T, Sane X M (R, T)
  copies : h.base.runs = mirrors R
  known : h.base.known = R.known ∧ (R.known.isSome → h.marks.isSome)
  store : R.store = fun _ _ => none
  las : ∀ i n L, living (R.runs i n) = some L → L.las = 0
  used : ∀ i n, c i n ≠ none → R.runs i n ≠ .unused
  course : ∀ i n L, living (R.runs i n) = some L → ∃ u, c i n = some u ∧ u.view.rid = L.view.rid
  runs : ∀ i n L, h.runs i n = some L → ∃ u, c i n = some u ∧ u.view.rid = L.view.rid ∧ h.world L.view.rid ≠ none
  world : ∀ rid t car T, h.world rid = some (t, car, T) → ∃ P, Built c h R rid P t car T
  verdict : ∀ rid v ok, h.verdict rid = some (v, ok) → v.rid = rid ∧ ∃ q : G.Request, (q.prog.preparers \ G.corrupt).Nonempty ∧
    ∀ l ∈ q.prog.preparers \ G.corrupt, ∃ n u, c l n = some u ∧ u.view = v ∧ u.req = q ∧ Shut u.phase
  shown : ∀ rid, h.shown rid ≠ none → h.world rid ≠ none

/-- The part of a sender at Join. -/
def JoinOwn (κ : E.tallies.Key) (l : G.H) (a : E.tallies.Frame) (d : E.tallies.Own) : Prop :=
  ∃ P v W, κ = tag false v ∧ a = frame X false P v ∧ d = ownWith X h.bare false P v W l
/-- Its part at the check. -/
def CheckOwn (κ : E.tallies.Key) (l : G.H) (a : E.tallies.Frame) (d : E.tallies.Own) : Prop :=
  ∃ n u, c l n = some u ∧ Shut u.phase ∧ κ = tag true u.view ∧ a = frame X true u.req.prog u.view ∧
    ∀ L, cur h R l n = some L → d = ownWith X h.bare true u.req.prog u.view (L.world (R.table u.req.prog)) l

structure Kept (seat : E.tallies.Key → G.H → Option E.commits.Seat) (L : E.tallies.Log) : Prop where
  fair : ¬ L.foul
  seats : ∀ κ l, (L.made κ l).map (fun z => (z.1, z.2.2)) = (seat κ l).map fun x => (x.frame, x.m)
  shown : ∀ rid, L.shown (rid, true) = h.shown rid ∧ L.shown (rid, false) = none
  own : ∀ κ l a d e, L.made κ l = some (a, d, e) → R.known.isSome ∧ l ∈ a.P \ G.corrupt ∧ (∀ l' z, L.made κ l' = some z → z.1 = a) ∧
    (JoinOwn X h κ l a d ∨ CheckOwn X c h R κ l a d)
  done : ∀ κ rid r, L.Done κ (rid, true) r → h.shown rid = none → ∃ v ok, h.verdict rid = some (v, ok) ∧ κ = tag true v

variable {X M c h R}
/-- How courses move. -/
structure Moves (c c' : Courses G) (R' : G.Real) : Prop where
  old : ∀ j k u, c j k = some u → ∃ u', c' j k = some u' ∧ u'.req = u.req ∧ u'.view.rid = u.view.rid ∧
    (Shut u.phase → u'.view = u.view ∧ Shut u'.phase)
  new : ∀ j k, c' j k ≠ none → c j k ≠ none ∨ R'.runs j k ≠ .unused
theorem Moves.refl (c : Courses G) (R : G.Real) : Moves c c R := ⟨fun _ _ u e => ⟨u, e, rfl, rfl, fun s => ⟨rfl, s⟩⟩, fun _ _ => .inl⟩
theorem Moves.put {i n u u'} (e : c i n = some u) (q : u'.req = u.req) (r : u'.view.rid = u.view.rid)
    (s : Shut u.phase → u'.view = u.view ∧ Shut u'.phase) (R : G.Real) : Moves c (Setting.put c i n (some u')) R := by
  refine ⟨fun j k w hw => ?_, fun j k hw => ?_⟩ <;> by_cases a : j = i ∧ k = n
  · obtain ⟨rfl, rfl⟩ := a
    obtain rfl := Option.some.inj (e.symm.trans hw)
    exact ⟨u', Plain.put_self .., q, r, s⟩
  · exact ⟨w, (Plain.put_ne _ _ a).trans hw, rfl, rfl, fun s => ⟨rfl, s⟩⟩
  · obtain ⟨rfl, rfl⟩ := a
    exact .inl (by rw [e]; nofun)
  · exact .inl (by rwa [Plain.put_ne _ _ a] at hw)
theorem Moves.fresh {i n u} (e : c i n = none) (used : R.runs i n ≠ .unused) : Moves c (Setting.put c i n (some u)) R := by
  refine ⟨fun j k w hw => ?_, fun j k hw => ?_⟩ <;> by_cases a : j = i ∧ k = n
  · obtain ⟨rfl, rfl⟩ := a
    rw [e] at hw; cases hw
  · exact ⟨w, (Plain.put_ne _ _ a).trans hw, rfl, rfl, fun s => ⟨rfl, s⟩⟩
  · obtain ⟨rfl, rfl⟩ := a
    exact .inr used
  · exact .inl (by rwa [Plain.put_ne _ _ a] at hw)

/-- A step that adds no entry, verdict or spoil. -/
structure Quiet (c' : Courses G) (h h' : E.Sim) (R R' : G.Real) : Prop where
  hid : R'.hid = R.hid
  known : R.known.isSome → R'.known = R.known ∧ h'.marks = h.marks
  link : h'.base.known = R'.known ∧ (R'.known.isSome → h'.marks.isSome)
  store : R'.store = R.store
  same : h'.verdict = h.verdict ∧ h'.world = h.world ∧ h'.shown = h.shown
  empty : ∀ j k, h.runs j k = none → h'.runs j k = none
  runs : ∀ j k L, h.runs j k = some L → ∃ L', h'.runs j k = some L' ∧ Stays L L'
  used : ∀ j k, R.runs j k ≠ .unused → R'.runs j k ≠ .unused
  frozen : ∀ j k, h.runs j k ≠ none → R'.runs j k = R.runs j k
  alive : ∀ j k L', living (R'.runs j k) = some L' → (∃ L, living (R.runs j k) = some L ∧ Stays L L') ∨
    (R.runs j k = .unused ∧ L'.las = 0 ∧ ∃ u, c' j k = some u ∧ u.view.rid = L'.view.rid)

variable {c' : Courses G} {h' : E.Sim} {R' : G.Real}
theorem Stays.trans {L L' L'' : G.Live} (a : Stays L L') (b : Stays L' L'') : Stays L L'' :=
  ⟨b.req.trans a.req, b.rid.trans a.rid, b.vals.trans a.vals, b.car.trans a.car, b.las.trans a.las⟩
theorem Quiet.table (q : Quiet c' h h' R R') (k : R.known.isSome) (P : G.Program) : R'.table P = R.table P := by
  simp only [Real.table, q.hid, (q.known k).1]
theorem Quiet.bare (q : Quiet c' h h' R R') (k : R.known.isSome) : h'.bare = h.bare := by simp only [Sim.bare, (q.known k).2]

theorem Base.step (b : Base X M c h R) (q : Quiet c' h h' R R') (mv : Moves c c' R') (firm : ∃ T, Sane X M (R', T))
    (copies : h'.base.runs = mirrors R') : Base X M c' h' R' := by
  refine ⟨firm, copies, q.link, q.store.trans b.store, fun i n L e => ?_, fun i n e => ?_, fun i n L e => ?_, fun i n L e => ?_,
    fun rid t car T e => ?_, fun rid v ok e => ?_, fun rid => by rw [q.same.2.2, q.same.2.1]; exact b.shown rid⟩
  · rcases q.alive i n L e with ⟨L₀, e₀, s⟩ | k
    exacts [s.las.trans (b.las _ _ _ e₀), k.2.1]
  · exact (mv.new i n e).elim (fun k => q.used _ _ (b.used _ _ k)) id
  · rcases q.alive i n L e with ⟨L₀, e₀, s⟩ | k
    · obtain ⟨u, a, r⟩ := b.course _ _ _ e₀
      obtain ⟨u', a', -, r', -⟩ := mv.old _ _ _ a
      exact ⟨u', a', r'.trans (r.trans s.rid.symm)⟩
    · exact k.2.2
  · cases e₀ : h.runs i n with
    | none => rw [q.empty _ _ e₀] at e; cases e
    | some L₀ =>
      obtain ⟨L', e', s⟩ := q.runs _ _ _ e₀
      obtain rfl := Option.some.inj (e.symm.trans e')
      obtain ⟨u, a, r, w⟩ := b.runs _ _ _ e₀
      obtain ⟨u', a', -, r', -⟩ := mv.old _ _ _ a
      exact ⟨u', a', r'.trans (r.trans s.rid.symm), by rw [q.same.2.1, s.rid]; exact w⟩
  · obtain ⟨P, k⟩ := b.world rid t car T (q.same.2.1 ▸ e)
    refine ⟨P, k.any, k.table.trans (q.table k.known P).symm, (q.known k.known).1 ▸ k.known, k.mem, k.vals, fun l hl => ?_⟩
    obtain ⟨n, u, Lr, Lv, x, a, r, e₁, e₂, p, r', s⟩ := k.all l hl
    obtain ⟨u', a', -, r'', -⟩ := mv.old _ _ _ a
    obtain ⟨L', e', s'⟩ := q.runs _ _ _ e₁
    exact ⟨n, u', L', Lv, x, a', r''.trans r, e', by rw [q.frozen _ _ (by rw [e₁]; nofun)]; exact e₂, p, r', s.trans s'⟩
  · obtain ⟨r, y, ne, all⟩ := b.verdict rid v ok (q.same.1 ▸ e)
    refine ⟨r, y, ne, fun l hl => ?_⟩
    obtain ⟨n, u, a, w, p, s⟩ := all l hl
    obtain ⟨u', a', p', -, s'⟩ := mv.old _ _ _ a
    exact ⟨n, u', a', (s' s).1.trans w, p'.trans p, (s' s).2⟩

/-- The parts in the log stay true if the runs that parties hold stay. -/
theorem Kept.carry {seat seat' L} (k : Kept X c h R seat L) (mv : Moves c c' R') (known : R.known.isSome → R'.known.isSome ∧
      h'.bare = h.bare ∧ ∀ P, R'.table P = R.table P)
    (held : ∀ j n L', c j n ≠ none → cur h' R' j n = some L' → ∃ L, cur h R j n = some L ∧ ∀ t, L'.world t = L.world t)
    (same : h'.verdict = h.verdict ∧ h'.shown = h.shown)
    (seats : ∀ κ l, (seat' κ l).map (fun x => (x.frame, x.m)) = (seat κ l).map fun x => (x.frame, x.m)) : Kept X c' h' R' seat' L := by
  refine ⟨k.fair, fun κ l => (k.seats κ l).trans (seats κ l).symm, same.2 ▸ k.shown, fun κ l a d e m => ?_, same.1 ▸ same.2 ▸ k.done⟩
  obtain ⟨kn, hl, fr, o⟩ := k.own κ l a d e m
  obtain ⟨kn', br, tb⟩ := known kn
  refine ⟨kn', hl, fr, o.imp (fun o => by unfold JoinOwn; rwa [br]) ?_⟩
  rintro ⟨n, u, a₁, s, a₂, a₃, a₄⟩
  obtain ⟨u', e', p, -, s'⟩ := mv.old _ _ _ a₁
  refine ⟨n, u', e', (s' s).2, by rw [(s' s).1, a₂], by rw [(s' s).1, p, a₃], fun L' e'' => ?_⟩
  obtain ⟨L₀, e₀, w⟩ := held l n L' (by rw [a₁]; nofun) e''
  rw [(s' s).1, p, br, tb, w, a₄ L₀ e₀]

theorem Kept.step {seat seat' L} (k : Kept X c h R seat L) (b : Base X M c h R) (q : Quiet c' h h' R R') (mv : Moves c c' R')
    (seats : ∀ κ l, (seat' κ l).map (fun x => (x.frame, x.m)) = (seat κ l).map fun x => (x.frame, x.m)) : Kept X c' h' R' seat' L := by
  refine k.carry mv (fun kn => ⟨(q.known kn).1 ▸ kn, q.bare kn, q.table kn⟩) (fun j n L' a e => ?_) ⟨q.same.1, q.same.2.2⟩ seats
  unfold cur at e ⊢
  cases e₀ : h.runs j n with
  | none =>
    rw [q.empty _ _ e₀] at e
    rcases q.alive j n L' e with ⟨L₀, e₁, s⟩ | u
    exacts [⟨L₀, e₁, s.world⟩, absurd u.1 (b.used _ _ a)]
  | some L₀ =>
    obtain ⟨L₁, e₁, s⟩ := q.runs _ _ _ e₀
    rw [e₁] at e
    cases e
    exact ⟨L₀, rfl, s.world⟩

/-! ## Quiet steps -/

theorem Quiet.still (b : Base X M c h R) (known : h'.base.known = h.base.known) (marks : h'.marks = h.marks)
    (same : h'.verdict = h.verdict ∧ h'.world = h.world ∧ h'.shown = h.shown) (empty : ∀ j k, h.runs j k = none → h'.runs j k = none)
    (runs : ∀ j k L, h.runs j k = some L → ∃ L', h'.runs j k = some L' ∧ Stays L L') (hid : R'.hid = R.hid) (kn : R'.known = R.known)
    (store : R'.store = R.store) (rr : R'.runs = R.runs) : Quiet c' h h' R R' :=
  ⟨hid, fun _ => ⟨kn, marks⟩, by rw [known, marks, kn]; exact b.known, store, same, empty, runs, fun _ _ => rr ▸ id, fun _ _ _ => by rw [rr],
    fun j k L e => .inl ⟨L, rr ▸ e, .refl _⟩⟩

theorem Quiet.edits (b : Base X M c h R) {i n L} (e : living (R.runs i n) = some L) (d : Edits R R' i n L) (free : h.runs i n = none)
    (known : h'.base.known = h.base.known) (marks : h'.marks = h.marks)
    (same : h'.verdict = h.verdict ∧ h'.world = h.world ∧ h'.shown = h.shown) (runs : h'.runs = h.runs) : Quiet c' h h' R R' := by
  refine ⟨d.hid, fun _ => ⟨d.known, marks⟩, by rw [known, marks, d.known]; exact b.known, d.store, same, fun _ _ => runs ▸ id,
    fun _ _ L e => ⟨L, runs ▸ e, .refl _⟩, fun j k u => ?_, fun j k u => d.other _ _ ?_, fun j k L' e' => .inl ?_⟩
  · by_cases a : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := a; exact d.used
    · rwa [d.other _ _ a]
  · rintro ⟨rfl, rfl⟩; exact u free
  · by_cases a : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := a; exact ⟨L, e, d.stays _ e'⟩
    · exact ⟨L', d.other _ _ a ▸ e', .refl _⟩

theorem put_runs {i n L L'} (e : h.runs i n = some L) (s : Stays L L') :
    (∀ j k, h.runs j k = none → Setting.put h.runs i n (some L') j k = none) ∧
    ∀ j k L₀, h.runs j k = some L₀ → ∃ L₁, Setting.put h.runs i n (some L') j k = some L₁ ∧ Stays L₀ L₁ := by
  refine ⟨fun j k a => ?_, fun j k L₀ a => ?_⟩ <;> by_cases q : j = i ∧ k = n
  · obtain ⟨rfl, rfl⟩ := q; rw [e] at a; cases a
  · rwa [Plain.put_ne _ _ q]
  · obtain ⟨rfl, rfl⟩ := q
    obtain rfl := Option.some.inj (e.symm.trans a)
    exact ⟨L', Plain.put_self .., s⟩
  · exact ⟨L₀, (Plain.put_ne _ _ q).trans a, .refl _⟩

end RobustTools.Proof.Batch.Values
