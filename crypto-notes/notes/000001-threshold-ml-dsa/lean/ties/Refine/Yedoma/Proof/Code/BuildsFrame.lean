import Refine.Yedoma.Proof.Code.Reads
import Refine.Yedoma.Proof.Code.Word
import Refine.Yedoma.Proof.Sets
import Refine.SeedEngine.Proof.Full.Rules.Built
/-! # What a call leaves of a program that shows a net -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Result Rust yedoma Classical Function Refine.SeedEngine Refine.SeedEngine.Batch
open _root_.seed_engine.program (Program Plan Wire Public Line)
open Full (Firm Marks Adds lineWires has_iff prefix_get get_left mem_get spent)
variable {c d : Program} {n : Net} {z z' m k : ℕ}

/-- d holds all that c holds. -/
structure Step (c d : Program) : Prop where
  fixed : d.plan.terms = c.plan.terms ∧ d.plan.parties = c.plan.parties ∧ d.plan.run = c.plan.run
  lists : c.plan.nodes.val <+: d.plan.nodes.val ∧ c.plan.steps.val <+: d.plan.steps.val ∧ c.plan.publics.val <+: d.plan.publics.val ∧
    c.plan.ties.val <+: d.plan.ties.val
  fresh : ∀ s ∈ d.plan.steps.val, s ∈ c.plan.steps.val ∨
    (∀ a ∈ spent s, c.plan.nodes.val.length ≤ a.val) ∧ ∀ a ∈ s.also.val, a.1.val < d.plan.nodes.val.length
  checks : c.plan.checks.val.length ≤ d.plan.checks.val.length ∧
    (∀ i < c.plan.checks.val.length, d.plan.checks.val[i]!.verdict = c.plan.checks.val[i]!.verdict) ∧ ∀ k ∈ d.plan.checks.val,
      (∃ j ∈ c.plan.checks.val, j.wires = k.wires) ∨ c.plan.nodes.val.length ≤ k.wires.1.val ∧ k.wires.2.val ≤ d.plan.nodes.val.length
  ahead : c.growth.ahead.val.length ≤ d.growth.ahead.val.length ∧ ∀ e < c.growth.ahead.val.length,
    let (a, b) := (c.growth.ahead.val[e]!, d.growth.ahead.val[e]!)
    b.place = a.place ∧ b.dot = a.dot ∧ b.inner = a.inner ∧ b.linear = a.linear
  refused : d.refused = false → c.refused = false
  seals : Full.guarding d.plan = Full.guarding c.plan ∧ (c.plan.run → wordOf d.plan = wordOf c.plan ∧
    ∀ S ∈ c.plan.seals, ∃ T ∈ d.plan.seals, S.forced.val <+: T.forced.val)
/-- Sources and values of sets stay as they are. -/
def Still (c d : Program) : Prop := d.growth.nodes = c.growth.nodes ∧ c.plan.regions.val.length ≤ d.plan.regions.val.length ∧
  ∀ r < c.plan.regions.val.length, (region d.plan r).stream = (region c.plan r).stream
/-- All that the line reads stands after round r. -/
def Rowed (d : Program) (r : ℕ) (L : Line) : Prop :=
  (∀ w ∈ lineWires L, (node d.plan w).ready.val ≤ r) ∧ ∀ u ∈ L.public, (shown d.plan u.val).ready.val ≤ r
def tiedAll (c : Program) : ℕ := ((List.range c.plan.ties.val.length).map (tied c.plan)).sum

theorem Shows.firm (h : Shows c n z) : Firm c (2 ^ 28 + 2 ^ 26 + z) ∧ 2 ^ 28 + 2 ^ 26 + z < 2 ^ 31 := h.built.1.firm
theorem Step.node (s : Step c d) {w} (hw : w < c.plan.nodes.val.length) : node d.plan w = node c.plan w := prefix_get s.lists.1 hw
theorem Step.shown (s : Step c d) {u} (hu : u < c.plan.publics.val.length) : shown d.plan u = shown c.plan u := prefix_get s.lists.2.2.1 hu
theorem Step.step (s : Step c d) {p} (hp : p < c.plan.steps.val.length) : step d.plan p = step c.plan p := prefix_get s.lists.2.1 hp
theorem Step.has (s : Step c d) {w} (h : Full.Has c w) : Full.Has d w := by
  obtain ⟨a, b, e⟩ := has_iff.1 h
  refine has_iff.2 ⟨a.trans_le s.lists.1.length_le, fun t ht => (s.fresh t ht).elim (b t) fun x => Full.not_spent fun y hy e => ?_, fun j hj => ?_⟩
  · have := x.1 y hy; omega
  · rcases s.checks.2.2 j hj with ⟨i, hi, e'⟩ | x
    · exact e' ▸ e i hi
    · exact .inl (a.trans_le x.1)
theorem Step.pictures (s : Step c d) (h : Pictures c.plan n) : Pictures d.plan n := by
  refine ⟨⟨s.fixed.1.trans h.fixed.1, s.fixed.2.1.trans h.fixed.2.1, s.fixed.2.2.trans h.fixed.2.2⟩, fun w y hy => ?_, fun u y hy => ?_, fun p y hy => ?_,
    s.seals.1.trans h.guards⟩
  · obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := h.nodes w y hy
    refine ⟨⟨a1.trans_le s.lists.1.length_le, s.node a1 ▸ a2⟩, a3, a4, ?_⟩
    unfold Comes at *
    rw [s.node a1]
    refine ⟨a5.1, a5.2.1, ?_⟩
    have := a5.2.2
    split at this <;> first | exact this | exact ⟨this.1, this.2.1, this.2.2.imp fun _ x => ⟨s.lists.2.1.subset x.1, x.2⟩⟩
  · obtain ⟨a1, a2⟩ := h.shown u y hy
    rw [s.shown a1]
    exact ⟨a1.trans_le s.lists.2.2.1.length_le, a2.1, a2.2.1, a2.2.2.1, a2.2.2.2.1, a2.2.2.2.2.1,
      fun r => (a2.2.2.2.2.2 r).imp fun _ x => ⟨s.lists.2.1.subset x.1, x.2⟩⟩
  · obtain ⟨⟨a1, a2⟩, a3⟩ := h.sums p y hy
    exact ⟨⟨a1.trans_le s.lists.2.1.length_le, s.step a1 ▸ a2⟩, s.step a1 ▸ a3⟩
theorem Step.tied (s : Step c d) (h : Firm c m) {t} (ht : t < c.plan.ties.val.length) : tied d.plan t = tied c.plan t := by
  have e : sides d.plan t = sides c.plan t := congrArg (fun v : alloc.vec.Vec Usize => nats v.val) (prefix_get s.lists.2.2.2 ht)
  unfold Batch.tied
  rw [e]
  exact congrArg _ (List.map_congr_left fun w hw => by rw [s.node ((h.ties t ht).2 w hw)])
theorem Step.tiedAll (s : Step c d) (h : Firm c m) (e : d.plan.ties = c.plan.ties) : tiedAll d = tiedAll c := by
  unfold Joined.tiedAll
  rw [e]
  exact congrArg _ (List.map_congr_left fun t ht => s.tied h (List.mem_range.1 ht))
theorem Step.rowed (s : Step c d) (h : Firm c m) {r r' L L'} (hL : L ∈ c.plan.lines.val) (x : Rowed c r L) (e : Full.Alike L L') (hr : r ≤ r') :
    Rowed d r' L' := by
  obtain ⟨_, _, rfl⟩ := e
  obtain ⟨-, -, -, a, b, -⟩ := h.lines L hL
  exact ⟨fun w hw => by rw [s.node (a w hw)]; exact (x.1 w hw).trans hr, fun u hu => by rw [s.shown (b u hu)]; exact (x.2 u hu).trans hr⟩

/-- The program after a call shows the old net, with a later last round. -/
theorem Shows.step (h : Shows c n z) (s : Step c d) (b : Full.Built d (2 ^ 28 + 2 ^ 26 + z') ∧ z' ≤ room) (t : tiedAll d ≤ z') (r j : ℕ)
    (hr : r ≤ n.last ∨ ∃ s ∈ d.plan.steps.val, s.round.val = r)
    (hl : ∀ L ∈ d.plan.lines.val, (∃ L' ∈ c.plan.lines.val, Full.Alike L' L) ∨ Rowed d (max n.last r) L)
    (hs : Still c d ∨ (d.refused = false → ∀ w, ∀ y ∈ n.node w, y.made ≠ .ofSet ∧ ∀ G a, (node d.plan w.val).op ≠ .Drawn G a)) :
    Shows d { n.sends r with calls := j } z' := by
  have f := h.firm.1
  have p := s.pictures h.plan.1
  have le : n.last ≤ max n.last r := le_max_left ..
  refine ⟨b, ⟨⟨p.1, p.2, p.3, p.4, p.5⟩, fun w x => s.has (h.plan.2 w x)⟩, ⟨fun x y => (h.ties.1 x y).trans_le s.lists.2.2.2.length_le, t⟩,
    fun e y hy => ?_, ⟨fun i v hv => ?_, fun x => ?_⟩, ⟨?_, fun L hL => ?_⟩, fun ok w y hy => ?_, ⟨fun x hx => ?_, fun i hi => ?_⟩, fun o => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.early e y hy
    obtain ⟨b1, b2, b3, b4⟩ := s.ahead.2 _ a1
    have pl := (f.ahead _ (mem_get a1)).1
    dsimp only at *
    rw [b1, b2, b3, b4, s.step pl]
    refine ⟨a1.trans_le s.ahead.1, a2, a3, a4, a5.trans le, a6, fun w hw => ⟨(a7 w hw).1, (a7 w hw).2.trans le⟩, fun u hu => ?_⟩
    rw [s.shown ((f.steps _ (mem_get pl)).2.2.2.2.2 u hu)]
    exact (a8 u hu).trans le
  · obtain ⟨a1, a2⟩ := h.checks.1 i v hv
    exact ⟨a1.trans_le s.checks.1, by rw [s.checks.2.1 _ a1, a2]⟩
  · by_contra e
    have := s.refused (by simpa using e)
    simp [h.checks.2 x] at this
  · show max n.last r = 0 ∨ ∃ s ∈ _, _ = max n.last r
    rcases le_total r n.last with e | e
    · rw [max_eq_left e]; exact h.last.1.imp id fun ⟨x, hx, y⟩ => ⟨x, s.lists.2.1.subset hx, y⟩
    · rw [max_eq_right e]
      rcases hr with hr | hr
      · exact (le_antisymm e hr) ▸ h.last.1.imp id fun ⟨x, hx, y⟩ => ⟨x, s.lists.2.1.subset hx, y⟩
      · exact .inr hr
  · exact (hl L hL).elim (fun ⟨L', m, e⟩ => s.rowed f m (h.last.2 L' m) e le) id
  · rcases hs with ⟨e1, e2, e3⟩ | hs
    · obtain ⟨a1, a2⟩ := h.sources (s.refused ok) w y hy
      rw [e1, s.node (h.plan.1.nodes w y hy).1.1]
      exact ⟨a1, fun G a e => ⟨(a2 G a e).1.trans_le e2, (e3 _ (a2 G a e).1).trans (a2 G a e).2⟩⟩
    · exact ⟨fun e => ((hs ok w y hy).1 e).elim, fun G a e => ((hs ok w y hy).2 G a e).elim⟩
  · exact (s.fresh x hx).elim (fun o a ha => (h.spent.1 x o a ha).trans_le s.lists.1.length_le) (·.2)
  · rcases s.checks.2.2 i hi with ⟨y, hy, e⟩ | x
    · exact e ▸ (h.spent.2 y hy).trans s.lists.1.length_le
    · exact x.2
  · obtain ⟨a1, a2⟩ := s.seals.2 (h.plan.1.fixed.2.2.trans o)
    obtain ⟨b1, b2⟩ := h.sealing o
    refine ⟨Eq.trans ?_ b1, fun u hu => ?_⟩
    · simpa only [wordOf, Option.elim_map, Function.comp_def, id] using congrArg (·.elim false id) a1
    · obtain ⟨S, hS, i, hi, lt, e⟩ := b2 u hu
      obtain ⟨T, hT, pre⟩ := a2 S hS
      exact ⟨T, hT, i, pre.subset hi, lt.trans_le s.lists.2.1.length_le, s.step lt ▸ e⟩

/-! ## New names in a net -/
/-- New wires with the same picture y. -/
theorem Shows.nodes (h : Shows d n z) (ws : List Wire) (y : Node) (h0 : ∀ w ∈ ws, n.node w = none)
    (hw : ∀ w ∈ ws, IsWire d.plan w.val y.ring y.count ∧ (node d.plan w.val).ready.val = y.ready ∧ Comes d.plan w y ∧ Full.Has d w.val ∧
      (d.refused = false → (y.made = .ofSet → d.growth.nodes.val ≤ w.val) ∧ ∀ G a, (node d.plan w.val).op = .Drawn G a →
        G.val < d.plan.regions.val.length ∧ (region d.plan G.val).stream = .Source))
    (hy : (y.ring = .Bit ∨ y.ring = .Residue ∨ y.ring = .Short) ∧ y.count < lanes ∧ y.output = false) :
    Shows d { n with node := fun w => if w ∈ ws then some y else n.node w } z := by
  have old {v} (x : n.Has v) : v ∉ ws := fun m => x (h0 v m)
  have has {v} (x : n.Has v) : Net.Has { n with node := fun w => if w ∈ ws then some y else n.node w } v := by
    show (if v ∈ ws then _ else _) ≠ none; rwa [if_neg (old x)]
  have p := h.plan.1
  refine ⟨h.built, ⟨⟨p.1, fun w x hx => ?_, p.3, p.4, p.5⟩, fun w x => ?_⟩, h.ties, fun e x hx => ?_, h.checks, h.last, fun ok w x hx => ?_, h.spent, h.sealing⟩
  · by_cases m : w ∈ ws
    · obtain rfl : y = x := by simpa [m] using hx
      obtain ⟨a1, a2, a3, -⟩ := hw w m
      exact ⟨a1, hy.1, hy.2.1, a2, by simp [hy.2.2], a3⟩
    · exact p.nodes w x (by simpa [m] using hx)
  · by_cases m : w ∈ ws
    · exact (hw w m).2.2.2.1
    · exact h.plan.2 w (by simpa [Net.Has, m] using x)
  · obtain ⟨a1, a2, ⟨b1, b2, b3, b4⟩, a4, a5, a6, a7, a8⟩ := h.early e x hx
    refine ⟨a1, a2, ⟨has b1, has b2, b3, by
      rwa [show Net.ring { n with node := fun w => if w ∈ ws then some y else n.node w } x.1.wire = n.ring x.1.wire by simp [Net.ring, old b1]]⟩, a4, a5, a6, fun w m => ⟨has (a7 w m).1, ?_⟩, a8⟩
    simpa [Net.ready, old (a7 w m).1] using (a7 w m).2
  · by_cases m : w ∈ ws
    · obtain rfl : y = x := by simpa [m] using hx
      exact (hw w m).2.2.2.2 ok
    · exact h.sources ok w x (by simpa [m] using hx)
theorem update_one (f : Wire → Option Node) (w y) : update f w (some y) = fun v => if v ∈ [w] then some y else f v :=
  funext fun v => by simp [update_apply]
theorem Shows.shown (h : Shows d n z) (u : Public) (y : Shown) (hu : let x := shown d.plan u.val
    u.val < d.plan.publics.val.length ∧ x.ring = y.ring ∧ x.count.val = y.count ∧ y.count < lanes ∧ x.ready.val = y.ready ∧ x.given = !y.reply ∧
      (y.reply → ∃ s ∈ d.plan.steps.val, s.public = some u ∧ s.mask = none ∧ (s.kind = .Open ∨ s.kind = .Sum) ∧ s.round.val = y.ready))
    (hf : n.run → n.sealing → y.reply → ∃ S ∈ d.plan.seals, ∃ i ∈ S.forced.val, i.val < d.plan.steps.val.length ∧
      (Batch.step d.plan i.val).public = some u ∧ (Batch.step d.plan i.val).round.val = y.ready) :
    Shows d { n with shown := update n.shown u (some y), forced := if n.sealing ∧ y.reply then (u, y.ready) :: n.forced else n.forced } z := by
  have p := h.plan.1
  refine ⟨h.built, ⟨⟨p.1, p.2, fun v x hx => ?_, p.4, p.5⟩, h.plan.2⟩, h.ties, h.early, h.checks, h.last, h.sources, h.spent,
    fun o => ⟨(h.sealing o).1, fun v hv => ?_⟩⟩
  swap
  · dsimp only at hv
    split at hv
    · exact (List.mem_cons.1 hv).elim (· ▸ hf o ‹_ ∧ _›.1 ‹_ ∧ _›.2) ((h.sealing o).2 v)
    · exact (h.sealing o).2 v hv
  by_cases e : v = u
  · subst e
    obtain rfl : y = x := by simpa using hx
    exact hu
  · exact p.shown v x (by simpa [e] using hx)
theorem Shows.sum (h : Shows d n z) (q : Usize) (y : ℕ × ℕ) (hq : IsPlace d.plan q.val .Sum .Residue y.1 ∧ (Batch.step d.plan q.val).round.val = y.2) :
    Shows d { n with sum := update n.sum q (some y) } z := by
  have p := h.plan.1
  refine ⟨h.built, ⟨⟨p.1, p.2, p.3, fun v x hx => ?_, p.5⟩, h.plan.2⟩, h.ties, h.early, h.checks, h.last, h.sources, h.spent, h.sealing⟩
  by_cases e : v = q
  · subst e
    obtain rfl : y = x := by simpa using hx
    exact hq
  · exact p.sums v x (by simpa [e] using hx)
theorem Shows.tie (h : Shows d n z) (t : Usize) (y) (ht : t.val < d.plan.ties.val.length) : Shows d { n with tie := update n.tie t (some y) } z := by
  have p := h.plan.1
  refine ⟨h.built, ⟨⟨p.1, p.2, p.3, p.4, p.5⟩, h.plan.2⟩, ⟨fun v x => ?_, h.ties.2⟩, h.early, h.checks, h.last, h.sources, h.spent, h.sealing⟩
  by_cases e : v = t
  · exact e ▸ ht
  · exact h.ties.1 v (by simpa [e] using x)

/-! ## What the net tells of the program -/
theorem Shows.lt (h : Shows c n z) {w} (x : n.Has w) : w.val < c.plan.nodes.val.length := (h.plan.2 w x).lt
theorem Shows.unused (h : Shows c n z) {w : Wire} (hw : c.plan.nodes.val.length ≤ w.val) : n.node w = none := by
  by_contra x; have := h.lt x; omega
theorem Shows.wire (h : Shows c n z) {w} (x : n.Has w) : let y := node c.plan w.val
    y.ring = n.ring w ∧ y.count.val = n.count w ∧ y.ready.val = n.ready [w] ∧ n.count w < lanes ∧
      (n.ring w = .Bit ∨ n.ring w = .Residue ∨ n.ring w = .Short) := by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 x
  obtain ⟨⟨-, a1, a2⟩, a3, a4, a5, -⟩ := h.plan.1.nodes w y e
  simp only [Net.ring, Net.count, Net.ready, e, Option.elim_some, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.max_zero]
  exact ⟨a1, a2, a5, a4, a3⟩
theorem Shows.most (h : Shows c n z) {l : List Wire} (x : ∀ w ∈ l, n.Has w) :
    Build.most (l.map fun w => (node c.plan w.val).ready.val) = n.ready l :=
  congrArg (List.foldr max 0) (List.map_congr_left fun w hw => by simpa [Net.ready] using (h.wire (x w hw)).2.2.1)
theorem Shows.ready_le (h : Shows c n z) {l : List Wire} (x : ∀ w ∈ l, n.Has w) : n.ready l < 2 ^ 31 := by
  rw [← h.most x]
  exact (h.firm.1.most_ready fun w hw => h.lt (x w hw)).trans_lt h.firm.2
/-- A new wire is no mask and no wire of a check. -/
theorem Shows.has (h : Shows c n z) (s : Step c d) {w} (h1 : c.plan.nodes.val.length ≤ w) (h2 : w < d.plan.nodes.val.length)
    (h3 : ∀ t ∈ d.plan.steps.val, t ∈ c.plan.steps.val ∨ ∀ a ∈ Full.spent t, a.val ≠ w) (h4 : d.plan.checks = c.plan.checks) : Full.Has d w := by
  refine has_iff.2 ⟨h2, fun t ht => Full.not_spent ((h3 t ht).elim (fun o a ha e => ?_) id), fun j hj => .inr ((h.spent.2 j (h4 ▸ hj)).trans h1)⟩
  rcases List.mem_append.1 ha with ha | ha
  · have := (h.firm.1.steps t o).2.2.2.2.1 a (by simpa using ha); omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    have := h.spent.1 t o x hx; omega
/-- A call with a price. -/
theorem Shows.may (h : Shows c n z) (hz : z + (64 + k) ≤ room) (x : Full.Call) (ok : x.Ok c) (h1 : x.cost c ≤ 2 ^ 28 + 2 ^ 26 + (64 + k))
    (h2 : x.adds c ≤ 64 + k) : Full.May c x ∧ (Full.Built (x.next c) (2 ^ 28 + 2 ^ 26 + (z + (64 + k))) ∧ z + (64 + k) ≤ room) ∧
      2 ^ 28 + 2 ^ 26 + z + x.cost c < 2 ^ 31 := by
  have r : room = 2 ^ 30 - 64 := rfl
  exact ⟨⟨_, h.built.1, ok, by omega⟩, ⟨.within x h.built.1 ok (by omega) (by omega) (by omega) (by omega), hz⟩, by omega⟩
theorem step_of (a : Marks c d m) (b : Adds c d k) (e1 : c.plan.ties.val <+: d.plan.ties.val)
    (e2 : c.growth.ahead.val.length ≤ d.growth.ahead.val.length ∧ ∀ e < c.growth.ahead.val.length,
      let (a, b) := (c.growth.ahead.val[e]!, d.growth.ahead.val[e]!)
      b.place = a.place ∧ b.dot = a.dot ∧ b.inner = a.inner ∧ b.linear = a.linear)
    (e3 : ∀ s ∈ d.plan.steps.val, s ∈ c.plan.steps.val ∨ ∀ a ∈ s.also.val, a.1.val < d.plan.nodes.val.length)
    (e4 : d.growth.nodes = c.growth.nodes) (sp : ∀ s ∈ c.plan.steps.val, ∀ a ∈ s.also.val, a.1.val < c.plan.nodes.val.length)
    (f : Full.Forced c.plan) (e5 : wordOf d.plan = wordOf c.plan) : Step c d ∧ Still c d := by
  have e := a.fixed.2.2.1
  have l : d.plan.checks.val.length = c.plan.checks.val.length := by simpa [bareChecks] using congrArg List.length e
  refine ⟨⟨⟨b.fixed.1, b.fixed.2.1, b.fixed.2.2.1⟩, ⟨b.lists.1, b.lists.2.1, b.lists.2.2.1, e1⟩, fun s hs => (a.fresh s hs).imp id fun x =>
    ⟨x, (e3 s hs).elim (fun o y hy => (sp s o y hy).trans_le b.lists.1.length_le) id⟩, ⟨l.ge, fun i hi => ?_, fun j hj => .inl ?_⟩, e2, a.refused,
      (extends_seals (b.seals f).1).1, fun _ => ⟨e5, (extends_seals (b.seals f).1).2⟩⟩,
    e4, b.regions.1, fun r hr => ?_⟩
  · have := congrArg (fun l : List seed_engine.program.runs.Checked => l[i]!.verdict) e
    simpa [bareChecks, hi, l] using this
  · obtain ⟨y, hy, x⟩ := List.mem_map.1 (show { j with rule := 0#u64 } ∈ bareChecks c.plan by rw [← e]; exact List.mem_map.2 ⟨j, hj, rfl⟩)
    exact ⟨y, hy, congrArg (·.wires) x⟩
  · have := a.regions r (hr.trans_le b.regions.1)
    rw [if_pos hr] at this; exact this.1

end Refine.Yedoma.Joined
