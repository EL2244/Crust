import RobustTools.Proof.BatchToCellsReads
/-! What holds of the box while no call has met a clash: each cell has the name whose chain holds its digest as owner, and the tests of a
name say what its parties have sent. -/
noncomputable section
namespace RobustTools.Proof.Batch.Boxed
open Finset Function Classical Common
open SeedEngine (Setting parts lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open Cells (Agree Local)
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {T T' : Tb G} {v v' : G.View} {L L' C : G.Live}
  {B B' : Bx G} {sim sim' : E.Sim} {real real' : G.Real} {aux : Aux G} {rid : G.Dg} {P : G.Program} {i j : G.H} {n : ℕ} {T₀ : Tape G}

variable (X) in
def Named (T : Tb G) (v : G.View) : Prop := ∃ x y, X.parse x = some y ∧ T (.name x) = some v.rid ∧ Leads X T y.prog v.rid v
variable (X) in
def NamedL (T : Tb G) (L : G.Live) : Prop := ∃ x, X.parse x = some L.req ∧ T (.name x) = some L.view.rid ∧ Leads X T L.req.prog L.view.rid L.view
theorem Named.mono (h : Named X T v) (g : Grows T T') : Named X T' v := let ⟨x, y, a, b, c⟩ := h; ⟨x, y, a, g _ _ b, c.mono g⟩
theorem NamedL.mono (h : NamedL X T L) (g : Grows T T') : NamedL X T' L := let ⟨x, a, b, c⟩ := h; ⟨x, a, g _ _ b, c.mono g⟩
theorem NamedL.named (h : NamedL X T L) : Named X T L.view := let ⟨x, a, b, c⟩ := h; ⟨x, _, a, b, c⟩
theorem Named.upto (h : Named X T v) (r : ℕ) : Named X T (v.upto r) := let ⟨x, y, a, b, c⟩ := h; ⟨x, y, a, b, c.upto r⟩
theorem Named.same (k : Tidy X T) (h : Named X T v) (h' : Named X T v') (e : v.now = v'.now) : v.rid = v'.rid :=
  let ⟨_, _, a, b, c⟩ := h; let ⟨_, _, a', b', c'⟩ := h'; (Leads.unique k a a' b b' c c' e).2.2.1
theorem _root_.RobustTools.Proof.Batch.Sane.namedL (h : Sane X M (real, T₀)) (e : living (real.runs i n) = some L) : NamedL X T₀.tab L :=
  let ⟨x, a, b, c, _⟩ := h.run e; ⟨x, a, b, c⟩
variable (X) in
/-- The cells lie on the chain of the name. -/
def Along (T : Tb G) (rid : G.Dg) (S : Set G.Dg) : Prop := ∀ g ∈ S, ∃ v, Named X T v ∧ v.rid = rid ∧ v.now = g
theorem Named.first (h : Named X T v) : Along X T v.rid {v.rid} := fun _ e => ⟨v.upto 0, h.upto 0, rfl, Eq.symm e⟩
theorem Named.both (h : Named X T v) : Along X T v.rid {v.rid, v.now} := fun g e => e.elim (h.first g) fun e => ⟨v, h, rfl, Eq.symm e⟩

def bare (L : G.Live) : G.Live := { L with view := ⟨L.view.rid, []⟩, sent := 0, got := fun _ => none }
def St (real : G.Real) (j : G.H) (C : G.Live) : Prop := ∃ n L, living (real.runs j n) = some L ∧ bare L = C
def carFrom (P : G.Program) (f : G.H → G.Live) : G.Cars := fun k a => ((P.reads k a).map fun b =>
  lagrange (G.kind k).pts.x (P.preparers \ G.corrupt) (fun j => (f j).car k a) ((G.kind k).slot b.slot)).getD 0
def Full (real : G.Real) (P : G.Program) (rid : G.Dg) (f : G.H → G.Live) : Prop :=
  (P.preparers \ G.corrupt).Nonempty ∧ ∀ j ∈ P.preparers \ G.corrupt, St real j (f j) ∧ (f j).req.prog = P ∧ (f j).view.rid = rid
variable (X) in
def Says (sim : E.Sim) (real : G.Real) (rid : G.Dg) (t : G.Table) : Prop :=
  (∀ j v z m C, (j, v, z, m) ∈ sim.said → v.rid = rid → St real j C → C.view.rid = rid →
    Live.message { C with view := v } (t.mix (sim.base.table C.req.prog)) j E.entry z = m) ∧
  ∀ v ok P f, sim.verdict rid = some (v, ok) → Full real P rid f → (ok ↔ Zero X P v (carFrom P f) (t.mix (sim.base.table P)))
def NoPass (real : G.Real) (rid : G.Dg) : Prop := ∀ j n out, real.runs j n ≠ .passed rid out
variable (X) in
structure Logs (sim : E.Sim) (real : G.Real) (B : Bx G) (rid : G.Dg) : Prop where
  said : ∀ j v z m, (j, v, z, m) ∈ sim.said → v.rid = rid → ∃ C, St real j C ∧ C.view.rid = rid
  verdict : sim.verdict rid ≠ none → ∃ P f, Full real P rid f
  log : ∀ t, B.log rid t ↔ Says X sim real rid t
variable (X) in
structure Kept (T : Tb G) (sim : E.Sim) (real : G.Real) (aux : Aux G) (B : Bx G) : Prop where
  fair : ¬ B.foul
  owned : ∀ g n, B.own g = some n → Along X T n {g}
  lives : ∀ i n L, sim.runs i n = some L → NamedL X T L ∧ sim.world L.view.rid ≠ none
  verdicts : ∀ rid v ok, sim.verdict rid = some (v, ok) → v.rid = rid
  cur : ∀ rid, B.cur rid ≠ none ∨ aux.spoiled rid → sim.world rid ≠ none
  known : sim.base.known = real.known
  las : real.store = (fun _ _ => none) ∧ ∀ i n L, living (real.runs i n) = some L → L.las = 0
  logs : ∀ rid, sim.world rid = none → NoPass real rid → Logs X sim real B rid

theorem Kept.mono (k : Kept X T sim real aux B) (g : Grows T T') : Kept X T' sim real aux B :=
  { k with owned := fun a b c d e => let ⟨v, h, r⟩ := k.owned a b c d e; ⟨v, h.mono g, r⟩
           lives := fun i n L e => ⟨(k.lives i n L e).1.mono g, (k.lives i n L e).2⟩ }
theorem Logs.frame (h : Logs X sim real B rid) (said : ∀ y ∈ sim'.said, y.2.1.rid = rid → y ∈ sim.said)
    (said' : ∀ y ∈ sim.said, y.2.1.rid = rid → y ∈ sim'.said) (ver : sim'.verdict rid = sim.verdict rid) (kn : sim'.base.known = sim.base.known)
    (st : ∀ j C, C.view.rid = rid → (St real' j C ↔ St real j C)) (log : ∀ t, B'.log rid t ↔ B.log rid t) : Logs X sim' real' B' rid := by
  have tb (P) : sim'.base.table P = sim.base.table P := by simp only [Setting.Sim.table, kn]
  have full (P f) : Full real' P rid f ↔ Full real P rid f :=
    and_congr_right fun _ => forall₂_congr fun j _ => and_congr_left fun c => st _ _ c.2
  refine ⟨fun j v z m a b => ?_, fun a => ?_, fun t => ?_⟩
  · obtain ⟨C, c, d⟩ := h.said j v z m (said _ a b) b
    exact ⟨C, (st j C d).2 c, d⟩
  · simpa only [full] using h.verdict (ver ▸ a)
  · rw [log, h.log]
    simp only [Says, tb, ver, full]
    exact and_congr_left fun _ => ⟨fun k j v z m C a b c d => k j v z m C (said _ a b) b ((st j C d).1 c) d,
      fun k j v z m C a b c d => k j v z m C (said' _ a b) b ((st j C d).2 c) d⟩
/-- Reads on the chain of their owner are no foul. -/
theorem Kept.reads (k : Kept X T sim real aux B) (td : Tidy X T) {S D} (r : Reads B B' rid S D) (al : Along X T rid S) :
    ¬ B'.foul ∧ ∀ g n, B'.own g = some n → Along X T n {g} := by
  refine ⟨fun f => (r.foul f).elim k.fair ?_, fun g n e => ?_⟩
  · rintro ⟨g, hg, m, e, q⟩
    obtain ⟨v, a, rfl, rfl⟩ := al g hg
    obtain ⟨v', a', rfl, c⟩ := k.owned _ m e _ rfl
    exact q (a'.same td a c)
  · rcases r.own g with q | q
    · exact k.owned g n (q ▸ e)
    · obtain rfl := Option.some.inj (q.2.2.symm.trans e)
      rintro _ rfl
      exact al _ q.1
/-- Reads of a spoiled name, or reads that add no test. -/
theorem Kept.quiet (k : Kept X T sim real aux B) (td : Tidy X T) {S D} (r : Reads B B' rid S D) (al : Along X T rid S)
    (h : sim.world rid ≠ none ∨ ∀ t, D t) : Kept X T sim real aux B' :=
  { k with
    fair := (k.reads td r al).1, owned := (k.reads td r al).2, cur := r.cur ▸ k.cur
    logs := fun n a b => (k.logs n a b).frame (fun _ c _ => c) (fun _ c _ => c) rfl rfl (fun _ _ _ => .rfl) fun t => by
      by_cases q : n = rid
      · subst q; rw [r.log, and_iff_left (h.resolve_left (· a) t)]
      · rw [r.other n q] }

theorem put_is {γ : Type} (f : G.H → ℕ → γ) (i n b j k) : Setting.put f i n b j k = if j = i ∧ k = n then b else f j k := by
  by_cases q : j = i
  · subst q; by_cases q' : k = n <;> simp [Setting.put, q']
  · simp [Setting.put, q]
/-- A run goes on. -/
theorem st_put {x : G.Run} (e : living (real.runs i n) = some L) (e' : living x = some L') (b : bare L' = bare L) (r : real'.runs = put real.runs i n x) :
    St real' j C ↔ St real j C := by
  simp only [St, r, put_is]
  refine ⟨fun ⟨k, L₁, a, c⟩ => ?_, fun ⟨k, L₁, a, c⟩ => ?_⟩ <;> by_cases q : j = i ∧ k = n
  · obtain ⟨rfl, rfl⟩ := q
    rw [if_pos ⟨rfl, rfl⟩, e'] at a
    exact ⟨k, L, e, by rw [← b, Option.some.inj a, c]⟩
  · exact ⟨k, L₁, by rwa [if_neg q] at a, c⟩
  · obtain ⟨rfl, rfl⟩ := q
    exact ⟨k, L', by rw [if_pos ⟨rfl, rfl⟩, e'], by rw [b, ← c, Option.some.inj (e.symm.trans a)]⟩
  · exact ⟨k, L₁, by rw [if_neg q, a], c⟩
theorem noPass_put {x : G.Run} (e : ∀ g out, real.runs i n ≠ .passed g out) (r : real'.runs = put real.runs i n x) (h : NoPass real' rid) :
    NoPass real rid := fun j k out q => by
  refine h j k out ?_
  rw [r, put_is, if_neg, q]
  rintro ⟨rfl, rfl⟩
  exact e _ _ q
theorem table_eq (k : sim.base.known = real.known) (s : real.known.isSome) (P : G.Program) (t : G.Table) :
    (plugR real t).table P = t.mix (sim.base.table P) := by
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 s
  simp only [plugR, Real.table, Setting.Sim.table, k, e, Option.getD_some]
theorem St.one (hX : X.Ok M) (h : Sane X M (real, T₀)) (e : living (real.runs i n) = some L) (s : St real i C) (q : C.view.rid = L.view.rid) :
    C = bare L := by
  obtain ⟨k, L₁, a, rfl⟩ := s
  rw [(h.same_run hX a e q).2]
theorem full_of (a : AllIn (mirrors real) P rid) : ∃ f, Full real P rid f := by
  have (j : G.H) : ∃ C, j ∈ P.preparers \ G.corrupt → St real j C ∧ C.req.prog = P ∧ C.view.rid = rid := by
    obtain ⟨j₀, h₀⟩ := a.1
    by_cases c : j ∈ P.preparers \ G.corrupt
    · obtain ⟨n, L, e, p, q⟩ := AllIn.run (s := (real, Tape.first)) a c
      exact ⟨bare L, fun _ => ⟨⟨n, L, e, rfl⟩, p, q⟩⟩
    · obtain ⟨n, L, -⟩ := AllIn.run (s := (real, Tape.first)) a h₀
      exact ⟨L, fun d => absurd d c⟩
  choose f hf using this
  exact ⟨f, a.1, hf⟩
theorem Full.eq (hX : X.Ok M) (h : Sane X M (real, T₀)) (a : AllIn (mirrors real) P rid) {P' f} (b : Full real P' rid f) :
    P' = P ∧ carFrom P f = carOf real P rid := by
  obtain ⟨j, hj⟩ := a.1
  obtain ⟨n, L, e, p, q⟩ := AllIn.run (s := (real, T₀)) a hj
  obtain ⟨j', hj'⟩ := b.1
  obtain ⟨⟨n', L', e', c⟩, p', q'⟩ := b.2 j' hj'
  obtain rfl : P' = P := by rw [← p, ← p', ← c, h.same_req e e' (by rw [q, ← q', ← c]; rfl)]; rfl
  refine ⟨rfl, funext fun k => funext fun w => ?_⟩
  simp only [carFrom, carOf, carAt, lagrange]
  refine congrArg (Option.getD · 0) (congrArg (Option.map · _) (funext fun _ => sum_congr rfl fun l hl => ?_))
  obtain ⟨⟨m, L₁, e₁, c₁⟩, -, q₁⟩ := b.2 l hl
  have := h.runOn hX e₁
  rw [show L₁.view.rid = rid by rw [← q₁, ← c₁]; rfl] at this
  rw [this, ← c₁]; rfl
/-- While all run on a name, none has taken its outputs. -/
theorem noPass_of (fine : Fine E X M) (h : Sane X M (real, T₀)) (a : AllIn (mirrors real) P rid) : NoPass real rid := by
  intro j n out e
  have h₀ := h
  obtain ⟨m, Γ, u, k, e₁, -⟩ := h
  have runs : realRun m Γ = real.runs := congrArg Real.runs e₁
  have : ∃ h, Γ.hist j n = some h ∧ h.rid = rid := by
    rw [← runs] at e
    unfold realRun at e
    split at e
    · cases e
    · cases e
    · split at e
      · cases e; exact ⟨_, ‹_›, rfl⟩
      · cases e
    · cases e
  obtain ⟨h, hh, q⟩ := this
  obtain ⟨B, T, -, -, r⟩ := k.run j n h hh
  obtain ⟨j₀, h₁⟩ := a.1
  obtain ⟨n₀, L₀, e₀, p₀, q₀⟩ := AllIn.run (s := (real, T₀)) a h₁
  obtain ⟨h', hh', rfl⟩ := hist_of_living (runs ▸ e₀)
  have p : h.P = P := by rw [← p₀]; exact congrArg (·.prog) (k.same_req hh hh' (q.trans q₀.symm)).2
  obtain ⟨n₁, L₁, e₂, -, q₂⟩ := AllIn.run (s := (real, T₀)) a (j := j) (mem_sdiff.2
    ⟨by rw [← p, ← (fine.robust _ _ r.name.1).2.1]; exact r.honest.2.2.1, r.honest.1⟩)
  obtain ⟨h'', hh'', rfl⟩ := hist_of_living (runs ▸ e₂)
  obtain ⟨rfl, -⟩ := k.same_run fine.profile hh hh'' (q.trans q₂.symm)
  rw [e] at e₂
  cases e₂
theorem unused_of (h : Sane X M (real, T₀)) (e : (real.salt i).isSome) : real.runs i (real.count i) = .unused := by
  obtain ⟨g, e⟩ := Option.isSome_iff_exists.1 e
  obtain ⟨m, Γ, u, k, e₁, -⟩ := h
  have a : m.2.1.F.salt = real.salt := congrArg Real.salt e₁
  have b : m.2.1.F.count = real.count := congrArg Real.count e₁
  rw [← (congrArg Real.runs e₁ : realRun m Γ = real.runs), ← b]
  have := (k.base.salt i g (a ▸ e)).2.2.2.2.1
  show realRun m Γ i (m.2.1.F.count i) = _
  unfold realRun
  rw [this, (k.idle _ _ this).1]

end RobustTools.Proof.Batch.Boxed
