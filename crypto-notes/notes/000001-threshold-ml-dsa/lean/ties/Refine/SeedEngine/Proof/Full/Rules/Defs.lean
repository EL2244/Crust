import Refine.SeedEngine.Proof.Full.Rules.Wider
import Refine.SeedEngine.Proof.Full.Keeps
/-! # The rules that a program keeps as long as it is not refused -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most need Within card Rowed)

/-- The masks of a place, and the wires that it gives. -/
def spent (s : Step) : List Wire := s.mask.toList ++ s.also.val.map (·.1)
def gives (s : Step) : List Wire := s.out.toList ++ s.also.val.map (·.2)
/-- The copies of an open region follow it and have its length. -/
def Copied (P : Plan) (r : ℕ) : Prop := let G := region P r
  G.copy = none → G.apart = false → ∀ k < (listed G.also.val).length, let H := region P (r + 1 + k)
    H.len = G.len ∧ H.copy.isSome ∧ H.unit = G.unit ∧ H.family = G.family ∧ H.stream = G.stream
/-- The rules on regions. Each ends with its last wire. -/
structure Regional (P : Plan) : Prop where
  regions : ∀ r < P.regions.val.length, let G := region P r
    G.slot.val < P.terms.slots.val ∧ (∀ p V, G.family = .Known p V → p.val < 32) ∧ (∀ i ∈ G.copy, (region P i.val).unit = G.unit) ∧
    (P.run = false → G.«name» = (0#usize, 0#usize))
  copied : ∀ r < P.regions.val.length, Copied P r
  filled : ∀ r < P.regions.val.length, ∃ w < P.nodes.val.length, ∃ G a, (node P w).op = .Drawn G a ∧ G.val = r ∧
    a.val + pieces (node P w) = (region P r).len.val
  wide : ∀ r < P.regions.val.length, let G := region P r; (∃ k, Numbered k G.unit) → G.family = .All ∧ ∀ i ∈ G.copy,
    let H := region P i.val; H.copy = none ∧ H.apart = true ∧ G.apart = true ∧ { H with slot := G.slot, copy := G.copy } = G
  lone : ∀ r < P.regions.val.length, let G := region P r; G.copy.isSome → G.also.val ≠ 0 ∨ plainUse G.stream ≠ .Mask
variable [M : Mode]
/-- The rules that the parts of calls keep. -/
structure Core (c : Program) : Prop where
  parties : let p := c.plan.parties; let t := c.plan.terms
    p.preparers.val ||| p.outsiders.val < 2 ^ t.n.val ∧ p.preparers.val &&& p.outsiders.val = 0 ∧ Within p.wide p.preparers ∧
    Within p.narrow p.preparers ∧ 2 * t.f.val < card p.wide ∧ t.f.val < card p.narrow ∧
    (t.slots.val = 1 ∨ p.folds = false ∧ card p.preparers = t.n.val ∨ M.firm = true)
  slot : c.slot.val < c.plan.terms.slots.val
  nodes : ∀ w < c.plan.nodes.val.length, NodeOk c.plan w
  steps : ∀ p < c.plan.steps.val.length, Fits c.plan p
  publics : ∀ u ∈ c.plan.publics.val, WireRing u.ring
  regions : Regional c.plan
  order : ∀ w w' r a a', w < w' → w' < c.plan.nodes.val.length → (node c.plan w).op = .Drawn r a → (node c.plan w').op = .Drawn r a' →
    a.val + pieces (node c.plan w) ≤ a'.val
  owned : ∀ w < c.plan.nodes.val.length, ∀ G a, (node c.plan w).op = .Drawn G a → ∀ j < c.plan.terms.n.val,
    (Knows c.plan w j ↔ Owns (region c.plan G.val).family j)
  shown : ∀ w < c.plan.nodes.val.length, (node c.plan w).op = .Shown → ∃ s ∈ c.plan.steps.val, w ∈ nats (gives s) ∧
    ∀ j < c.plan.terms.n.val, Knows c.plan w j → ∃ i, s.kind = .Input i ∧ i.val = j
  masks : (c.plan.steps.val.flatMap spent).Nodup ∧ ∀ s ∈ c.plan.steps.val, ∀ a ∈ spent s,
    a.val < c.plan.nodes.val.length ∧ Spends c.plan a.val
  checks : ∀ k ∈ c.plan.checks.val, k.wires.2.val ≤ c.plan.nodes.val.length
  batch : c.plan.run = false → c.«name» = (0#usize, 0#usize) ∧ c.plan.checks.val = [] ∧ c.growth.ahead.val = [] ∧
    ∀ s ∈ c.plan.steps.val, s.inner = none
  tallied : ∀ k ∈ tallies c.plan, k.wires.2.val ≤ c.plan.nodes.val.length

/-- The round whose coins weigh the rows of a batch. -/
def reach (c : Program) : ℕ := max (max 1 (most ((c.plan.steps.val.filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val))))
  (most ((formed c).map fun L => readyOf c L.form))
/-- The reply of a line is that of an open place, or a copy in an audit. -/
def Answers (P : Plan) (L : Line) (u : Public) : Prop := (u.val < P.publics.val.length ∧ (shown P u.val).ring = L.ring ∧
  (shown P u.val).count.val = L.count.val) ∧ (¬ IsPicks (shown P u.val) ∧ (∃ t ∈ P.steps.val, t.kind = .Open ∧ t.public = some u) ∨
    M.firm = true ∧ P.run = true ∧ (shown P u.val).given = true ∧ (shown P u.val).ready.val = 0)
theorem answers_of {P L u} (a : IsShown P u.val L.ring L.count.val) (b : ∃ t ∈ P.steps.val, t.kind = .Open ∧ t.public = some u) :
    Answers P L u := ⟨⟨a.1, a.2.1, a.2.2.1⟩, .inl ⟨a.2.2.2, b⟩⟩
theorem Answers.told {P L u} (a : Answers P L u) (h : M.firm = false ∨ P.run = false) :
    IsShown P u.val L.ring L.count.val ∧ ∃ t ∈ P.steps.val, t.kind = .Open ∧ t.public = some u :=
  let y := a.2.resolve_right fun z => by simp [z.1, z.2.1] at h
  ⟨⟨a.1.1, a.1.2.1, a.1.2.2, y.1⟩, y.2⟩
def LineFits (c : Program) (L : Line) : Prop := (∀ w ∈ lineWires L, Own c w ∧ (node c.plan w).ready.val ≤ reach c) ∧
  (∀ d ∈ L.dot, DotFits c.plan L.ring d ∧ SideOk c.plan L.ring d d.right ∧ L.count.val = d.rows.val * d.cols.val * d.outer.val ∧
    L.form.products.val = [] ∧ L.parts.val = [] ∧ (L.wire = none ∨ L.public = none)) ∧
  (∀ a ∈ L.parts.val, LaneRing L.ring ∧ IsWire c.plan a.val L.ring L.count.val ∧ L.parts.val.length < 32) ∧ match L.slot with
  | some s => (s.val < c.plan.terms.slots.val ∧ FormRing L.ring ∧ (∀ w ∈ starWires L.form, Own c w ∧ (node c.plan w).ready.val ≤ reach c) ∧
      (c.plan.run = true → L.form.products.val ≠ [] → (∃ t ∈ c.plan.steps.val, t.form = some L.form) ∨ L.wire = none ∧ L.public = none)) ∧
      (Whole L.ring → s.val = 0) ∧ FormOk c.plan L.form L.ring L.count.val ∧
      (∀ a ∈ L.wire, IsWire c.plan a.val L.ring L.count.val ∧ L.public = none ∧
        (Build.Binary L.ring → ∃ t ∈ c.plan.steps.val, t.kind = .Kept ∧ t.ring = L.ring)) ∧
      ∀ u ∈ L.public, Answers c.plan L u
  | none => L.ring = .K ∧ L.count.val = 1 ∧ L.form.products.val = [] ∧ L.wire = none ∧ L.public = none ∧
      ∃ a ∈ L.form.linear, IsWire c.plan a.val .K c.plan.terms.slots.val ∧ L.form.star = none
def NumbersFit (c : Program) (x : Numbers) : Prop := let m := x.modulus.val
  x.owner.val < 32 ∧ c.plan.parties.preparers.val.testBit x.owner.val ∧
  (∀ b ∈ x.bits.val, Own c b.1.val ∧ IsWire c.plan b.1.val .Bit x.count.val ∧ Knows c.plan b.1.val x.owner.val) ∧
  (x.bits.val.map (·.2.val)).sum < 2 ^ widthN m ∧ match x.factors with
  | .Direct i a => i.val < c.plan.ties.val.length ∧ a.val < modValue m ∧ x.count.val = tied c.plan i.val ∧ m = modOf c.plan i.val
  | .Given s => s.val < c.plan.factors.val.length ∧ x.count = c.plan.factors.val[s.val]! ∧ m = 0
/-- An early place, whose line comes later. -/
def AheadFits (c : Program) (a : runs.Ahead) : Prop := let s := step c.plan a.place.val
  s.kind = .Open ∧ s.form = some (lone (some a.linear)) ∧ s.dot = some a.dot ∧ s.inner = some a.inner ∧
  a.dot = outerDot a.dot.left a.inner a.linear ∧ a.inner.outer.val = 1 ∧
  ∀ w ∈ [a.linear, a.dot.left.wire, a.inner.left.wire, a.inner.right.wire], Own c w.val
/-- The rules that whole calls keep. -/
structure Rest (c : Program) : Prop where
  lines : ∀ L ∈ c.plan.lines.val, LineFits c L
  forms : ∀ s ∈ c.plan.steps.val, ∀ f ∈ s.form, s.inner = none →
    ∃ L ∈ c.plan.lines.val, L.form = f ∧ L.dot = s.dot ∧ L.parts = s.parts ∧ Rowed s L
  ties : ∀ t < c.plan.ties.val.length, sides c.plan t ≠ [] ∧ ∀ w ∈ sides c.plan t, Own c w ∧ (node c.plan w).ring = tieRing (modOf c.plan t)
  numbers : ∀ x ∈ c.plan.numbers.val, NumbersFit c x
  ahead : ∀ a ∈ c.growth.ahead.val, AheadFits c a
  named : ∀ s ∈ c.plan.steps.val, ∀ f ∈ s.form, ∀ w ∈ reads f ++ dotWires s ++ nats s.parts.val, Own c w
/-- Firm, and the rules as long as the program is not refused. -/
def Inv (c : Program) (n : ℕ) : Prop := Firm c n ∧ (c.refused = false → Core c ∧ Rest c)
/-- What holds between whole calls of a program that is not refused: no link and no check of a batch, and a run has one panel. -/
structure Unclosed (c : Program) : Prop where
  none : c.plan.folds.val = [] ∧ c.plan.link = none
  streams : c.plan.run = false → ∀ G ∈ c.plan.regions.val, G.stream = .Source ∨ G.stream = .Mask
  uses : ∀ w < c.plan.nodes.val.length, ∀ G a, (node c.plan w).op = .Drawn G a → From c.plan w .Source ∨
    (∃ s ∈ c.plan.steps.val, w ∈ nats (spent s)) ∨ (∃ k ∈ c.plan.checks.val, k.wires.1.val ≤ w ∧ w < k.wires.2.val) ∨
    ∃ k ∈ tallies c.plan, k.wires.1.val ≤ w ∧ w < k.wires.2.val
  panel : c.plan.run = true → let p := c.plan.parties; p.outsiders = 0#u32 ∧ p.wide = p.preparers ∧ p.narrow = p.preparers
  inner : ∀ w < c.plan.nodes.val.length, ∀ n, (node c.plan w).ring = .L n → ∃ k ∈ tallies c.plan, k.wires.1.val ≤ w ∧ w < k.wires.2.val

/-- All rules between whole calls. -/
def Ruled (c : Program) : Prop := c.refused = false → Core c ∧ Rest c ∧ Unclosed c

/-- d is c with these wires, public vectors, places and lines appended, and with regions that have grown. -/
structure Appends (c d : Program) (N : List Node) (U : List Shown) (T : List Step) (L : List Line) : Prop where
  wider : Wider c.plan d.plan
  nodes : d.plan.nodes.val = c.plan.nodes.val ++ N
  publics : d.plan.publics.val = c.plan.publics.val ++ U
  steps : d.plan.steps.val = c.plan.steps.val ++ T
  lines : d.plan.lines.val = c.plan.lines.val ++ L
  same : d.plan.ties = c.plan.ties ∧ d.plan.numbers = c.plan.numbers ∧ d.plan.factors = c.plan.factors ∧
    d.plan.factors_ready = c.plan.factors_ready ∧ d.plan.own_wires = c.plan.own_wires ∧ d.plan.weighed = c.plan.weighed ∧
    d.plan.link = c.plan.link ∧ d.plan.folds = c.plan.folds ∧ d.plan.checks = c.plan.checks ∧ d.plan.rounds = c.plan.rounds
  modes : d.slot = c.slot ∧ d.follows = c.follows ∧ d.packs = c.packs ∧ d.«name» = c.«name» ∧ d.growth = c.growth
  streams : ∀ r < c.plan.regions.val.length, (region d.plan r).stream = (region c.plan r).stream
  refused : d.refused = false → c.refused = false
  firm : d.plan.firm = c.plan.firm
  wide : d.wide = c.wide
/-- The new places use new wires and new public vectors. -/
def Newer (c : Program) (T : List Step) : Prop := ∀ s ∈ T, (∀ w ∈ spent s ++ gives s, c.plan.nodes.val.length ≤ w.val) ∧
  ∀ u ∈ s.public.toList ++ s.voids.toList, c.plan.publics.val.length ≤ u.val

variable {c d e : Program} {n : ℕ} {N N' U U' T T' L L'}
omit M in
theorem Appends.refl (c : Program) : Appends c c [] [] [] [] :=
  ⟨.refl _, by simp, by simp, by simp, by simp, by simp, by simp, fun _ _ => rfl, id, rfl, rfl⟩
omit M in
theorem Appends.trans (a : Appends c d N U T L) (b : Appends d e N' U' T' L') : Appends c e (N ++ N') (U ++ U') (T ++ T') (L ++ L') := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := a.same
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := b.same
  obtain ⟨c1, c2, c3, c4, c5⟩ := a.modes
  obtain ⟨d1, d2, d3, d4, d5⟩ := b.modes
  exact ⟨a.wider.trans b.wider, by rw [b.nodes, a.nodes, List.append_assoc], by rw [b.publics, a.publics, List.append_assoc],
    by rw [b.steps, a.steps, List.append_assoc], by rw [b.lines, a.lines, List.append_assoc],
    ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10⟩,
    ⟨d1.trans c1, d2.trans c2, d3.trans c3, d4.trans c4, d5.trans c5⟩,
    fun r hr => (b.streams r (hr.trans_le a.wider.regions)).trans (a.streams r hr), fun h => a.refused (b.refused h),
    b.firm.trans a.firm, b.wide.trans a.wide⟩
omit M in
theorem Appends.node (a : Appends c d N U T L) {w : ℕ} (hw : w < c.plan.nodes.val.length) : node d.plan w = node c.plan w := by
  unfold Batch.node; rw [a.nodes, get_left _ hw]
omit M in
theorem Appends.node_new (a : Appends c d N U T L) (i : ℕ) : Batch.node d.plan (c.plan.nodes.val.length + i) = N[i]! := by
  unfold Batch.node; rw [a.nodes, get_right]
omit M in
theorem Appends.step_new (a : Appends c d N U T L) (i : ℕ) : step d.plan (c.plan.steps.val.length + i) = T[i]! := by
  unfold step; rw [a.steps, get_right]
omit M in
theorem Appends.shown_new (a : Appends c d N U T L) (i : ℕ) : shown d.plan (c.plan.publics.val.length + i) = U[i]! := by
  unfold shown; rw [a.publics, get_right]
omit M in
theorem Appends.lengths (a : Appends c d N U T L) : d.plan.nodes.val.length = c.plan.nodes.val.length + N.length ∧
    d.plan.publics.val.length = c.plan.publics.val.length + U.length ∧ d.plan.steps.val.length = c.plan.steps.val.length + T.length ∧
    d.plan.lines.val.length = c.plan.lines.val.length + L.length := by simp [a.nodes, a.publics, a.steps, a.lines]
omit M in
theorem Newer.append (a : Appends c d N U T L) (x : Newer c T) (y : Newer d T') : Newer c (T ++ T') := fun s hs => by
  have := a.lengths
  exact (List.mem_append.1 hs).elim (x s) fun h => ⟨fun w hw => le_trans (by omega) ((y s h).1 w hw), fun u hu => le_trans (by omega) ((y s h).2 u hu)⟩
omit M in
theorem newer_nil (c : Program) : Newer c [] := fun _ h => absurd h List.not_mem_nil
omit M in
theorem has_iff {w : ℕ} : Has c w ↔ w < c.plan.nodes.val.length ∧ (∀ s ∈ c.plan.steps.val, (s.out.isSome → s.mask.map (·.val) ≠ some w) ∧
    ∀ x ∈ s.also.val, x.1.val ≠ w) ∧ ∀ k ∈ c.plan.checks.val, w < k.wires.1.val ∨ k.wires.2.val ≤ w :=
  ⟨fun h => ⟨h.1.1, fun s hs => ⟨h.1.2 s hs, h.2.1 s hs⟩, h.2.2⟩, fun h => ⟨⟨h.1, fun s hs => (h.2.1 s hs).1⟩, fun s hs => (h.2.1 s hs).2, h.2.2⟩⟩
omit M in
theorem not_spent {s : Step} {w : ℕ} (h : ∀ a ∈ spent s, a.val ≠ w) : (s.out.isSome → s.mask.map (·.val) ≠ some w) ∧ ∀ x ∈ s.also.val, x.1.val ≠ w :=
  ⟨fun _ e => by
    obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 e
    exact h a (List.mem_append_left _ (by simp [ha])) e, fun x hx => h _ (List.mem_append_right _ (List.mem_map_of_mem hx))⟩
omit M in
theorem Has.append (a : Appends c d N U T L) (x : Newer c T) {w : ℕ} (h : Has c w) : Has d w := by
  obtain ⟨h1, h2, h3⟩ := has_iff.1 h
  refine has_iff.2 ⟨h1.trans_le a.wider.nodes, fun s hs => ?_, a.same.2.2.2.2.2.2.2.2.1 ▸ h3⟩
  rw [a.steps] at hs
  exact (List.mem_append.1 hs).elim (h2 s) fun hs => not_spent fun b hb => by
    have := (x s hs).1 b (List.mem_append_left _ hb); omega
/-- A new wire that no new place uses up. -/
theorem Has.new (g : Core c) (a : Appends c d N U T L) {w : ℕ} (h1 : c.plan.nodes.val.length ≤ w) (h2 : w < d.plan.nodes.val.length)
    (h3 : ∀ s ∈ T, ∀ b ∈ spent s, b.val ≠ w) : Has d w := by
  refine has_iff.2 ⟨h2, fun s hs => not_spent fun b hb => ?_, fun k hk => .inr ((g.checks k (a.same.2.2.2.2.2.2.2.2.1 ▸ hk)).trans h1)⟩
  rw [a.steps] at hs
  rcases List.mem_append.1 hs with hs | hs
  · have := (g.masks.2 s hs b hb).1; omega
  · exact h3 s hs b hb
omit M in
theorem Appends.tallies (a : Appends c d N U T L) : tallies d.plan = tallies c.plan := by unfold Batch.tallies; rw [a.firm]
omit M in
theorem Own.append (a : Appends c d N U T L) (x : Newer c T) {w : ℕ} (h : Own c w) : Own d w := ⟨h.1.append a x, a.tallies ▸ h.2⟩
theorem Own.new (g : Core c) (a : Appends c d N U T L) {w : ℕ} (h1 : c.plan.nodes.val.length ≤ w) (h2 : w < d.plan.nodes.val.length)
    (h3 : ∀ s ∈ T, ∀ b ∈ spent s, b.val ≠ w) : Own d w :=
  ⟨.new g a h1 h2 h3, fun k hk => .inr ((g.tallied k (a.tallies ▸ hk)).trans h1)⟩
theorem reach_append (h : Firm c n) (a : Appends c d N U T L) : reach c ≤ reach d := by
  refine max_le_max (max_le_max le_rfl (Build.most_le fun x hx => Build.le_most ?_)) (Build.most_le fun x hx => Build.le_most ?_)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨a.steps ▸ List.mem_append_left _ (List.mem_filter.1 hs).1, (List.mem_filter.1 hs).2⟩)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    have m := List.mem_filter.1 hl
    refine List.mem_map.2 ⟨l, List.mem_filter.2 ⟨a.lines ▸ List.mem_append_left _ m.1, m.2⟩, ?_⟩
    have := h.lines l m.1
    unfold readyOf
    exact congrArg most (List.map_congr_left fun w hw => by
      rw [a.node (this.2.2.2.1 w (by simp [lineWires, hw]))])
omit M in
theorem round_le_reach {s : Step} (hs : s ∈ c.plan.steps.val) (hk : ∀ v, s.kind ≠ .Loose v) : s.round.val ≤ reach c :=
  le_max_of_le_left (le_max_of_le_right (Build.le_most (List.mem_map_of_mem (List.mem_filter.2 ⟨hs, by simpa using hk⟩))))
omit M in
theorem ready_le_reach {l : Line} (hl : l ∈ c.plan.lines.val) (hd : l.dot = none) {w : ℕ} (hw : w ∈ formWires l.form) :
    (node c.plan w).ready.val ≤ reach c :=
  have m : l ∈ formed c := List.mem_filter.2 ⟨hl, by simpa using hd⟩
  le_max_of_le_right ((Build.le_most (List.mem_map_of_mem (f := fun w => (node c.plan w).ready.val) hw)).trans
    (Build.le_most (List.mem_map_of_mem (f := fun L : Line => readyOf c L.form) m)))

end Refine.SeedEngine.Batch.Full
