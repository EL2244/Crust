import Refine.SeedEngine.Proof.Full.Rules.Defs
/-! # The rules hold after a step if they hold for what is new -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most need Within card Rowed)
variable {c d : Program} {n : ℕ} {N U T L}

theorem Regional.same {P Q : Plan} (g : Regional P) (W : Wider P Q) (e : Q.regions = P.regions) : Regional Q := by
  have r : region Q = region P := funext fun i => by unfold region; rw [e]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;> rw [e] at hi
  · rw [r, W.terms, W.run]; exact g.regions i hi
  · unfold Copied; rw [r]; exact g.copied i hi
  · obtain ⟨w, hw, G, a, x, y, z⟩ := g.filled i hi
    exact ⟨w, hw.trans_le W.nodes, G, a, (W.op hw).trans x, y, by rw [W.pieces hw, r, z]⟩
  · rw [r]; exact g.wide i hi
  · rw [r]; exact g.lone i hi
/-- What a new wire has to meet. -/
def NodeFits (P : Plan) (w : ℕ) : Prop := NodeOk P w ∧
  (∀ G a, (node P w).op = .Drawn G a → (∀ j < P.terms.n.val, (Knows P w j ↔ Owns (region P G.val).family j)) ∧
    ∀ v < w, ∀ b, (node P v).op = .Drawn G b → b.val + pieces (node P v) ≤ a.val) ∧
  ((node P w).op = .Shown → ∃ s ∈ P.steps.val, w ∈ nats (gives s) ∧ ∀ j < P.terms.n.val, Knows P w j → ∃ i, s.kind = .Input i ∧ i.val = j)
variable [M : Mode]
/-- The form for any program d on a wider plan. -/
theorem Core.wider (g : Core c) (W : Wider c.plan d.plan) (e : d.plan.steps.val = c.plan.steps.val ++ T) (h0 : d.slot.val < c.plan.terms.slots.val)
    (hN : ∀ w, c.plan.nodes.val.length ≤ w → w < d.plan.nodes.val.length → NodeFits d.plan w)
    (hU : ∀ u ∈ d.plan.publics.val, WireRing u.ring)
    (hT : ∀ p, c.plan.steps.val.length ≤ p → p < d.plan.steps.val.length → Fits d.plan p)
    (hM : (T.flatMap spent).Nodup ∧ ∀ s ∈ T, ∀ x ∈ spent s, x.val < d.plan.nodes.val.length ∧ Spends d.plan x.val ∧
      ∀ t ∈ c.plan.steps.val, x ∉ spent t)
    (hR : Regional d.plan) (hC : ∀ k ∈ d.plan.checks.val, k.wires.2.val ≤ d.plan.nodes.val.length)
    (hB : c.plan.run = false → d.«name» = (0#usize, 0#usize) ∧ d.plan.checks.val = [] ∧ d.growth.ahead.val = [] ∧ ∀ s ∈ T, s.inner = none)
    (hK : ∀ k ∈ tallies d.plan, k.wires.2.val ≤ d.plan.nodes.val.length) : Core d := by
  refine ⟨by rw [W.terms, W.parties]; exact g.parties, W.terms ▸ h0, fun w hw => ?_, fun p hp => ?_, hU, hR, fun w w' r a a' h1 h2 x x' => ?_,
    fun w hw G a x j hj => ?_, fun w hw x => ?_, ⟨?_, fun s hs a ha => ?_⟩, hC, fun x => ?_, hK⟩
  · by_cases o : w < c.plan.nodes.val.length
    · exact W.nodeOk o (g.nodes w o)
    · exact (hN w (by omega) hw).1
  · by_cases o : p < c.plan.steps.val.length
    · exact W.fits o g.nodes (g.steps p o)
    · exact hT p (by omega) hp
  · by_cases o : w' < c.plan.nodes.val.length
    · rw [W.pieces (h1.trans o)]
      exact g.order w w' r a a' h1 o ((W.op (h1.trans o)).symm.trans x) ((W.op o).symm.trans x')
    · exact ((hN w' (by omega) h2).2.1 r a' x').2 w h1 a x
  · by_cases o : w < c.plan.nodes.val.length
    · have x' := (W.op o).symm.trans x
      rw [(W.parts (drawn_lt (g.nodes w o) x').1).2.1, W.knows o]
      exact g.owned w o G a x' j (W.terms ▸ hj)
    · exact ((hN w (by omega) hw).2.1 G a x).1 j hj
  · by_cases o : w < c.plan.nodes.val.length
    · obtain ⟨s, h1, h2, h3⟩ := g.shown w o ((W.op o).symm.trans x)
      exact ⟨s, W.steps.subset h1, h2, fun j hj k => h3 j (W.terms ▸ hj) ((W.knows o).1 k)⟩
    · exact (hN w (by omega) hw).2.2 x
  · rw [e, List.flatMap_append]
    refine List.nodup_append.2 ⟨g.masks.1, hM.1, fun a ha b hb x => ?_⟩
    obtain ⟨s, hs, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨t, ht, hb⟩ := List.mem_flatMap.1 hb
    exact (hM.2 t ht b hb).2.2 s hs (x ▸ ha)
  · rw [e] at hs
    rcases List.mem_append.1 hs with hs | hs
    · have m := g.masks.2 s hs a ha
      exact ⟨m.1.trans_le W.nodes, W.spends m.1 g.nodes m.2⟩
    · exact ⟨(hM.2 s hs a ha).1, (hM.2 s hs a ha).2.1⟩
  · have x' := W.run.symm.trans x
    obtain ⟨b1, b2, b3, b4⟩ := hB x'
    refine ⟨b1, b2, b3, fun s hs => ?_⟩
    rw [e] at hs
    exact (List.mem_append.1 hs).elim ((g.batch x').2.2.2 s) (b4 s)
theorem Core.append (g : Core c) (a : Appends c d N U T L)
    (hN : ∀ w, c.plan.nodes.val.length ≤ w → w < d.plan.nodes.val.length → NodeFits d.plan w) (hU : ∀ u ∈ U, WireRing u.ring)
    (hT : ∀ p, c.plan.steps.val.length ≤ p → p < d.plan.steps.val.length → Fits d.plan p)
    (hM : (T.flatMap spent).Nodup ∧ ∀ s ∈ T, ∀ x ∈ spent s, x.val < d.plan.nodes.val.length ∧ Spends d.plan x.val ∧
      ∀ t ∈ c.plan.steps.val, x ∉ spent t)
    (hR : Regional d.plan) (hB : c.plan.run = false → ∀ s ∈ T, s.inner = none) : Core d := by
  have k := a.same.2.2.2.2.2.2.2.2.1
  refine g.wider a.wider a.steps (a.modes.1 ▸ g.slot) hN (fun u hu => ?_) hT hM hR (fun x hx => (g.checks x (k ▸ hx)).trans a.wider.nodes) (fun x => ?_)
    fun x hx => (g.tallied x (a.tallies ▸ hx)).trans a.wider.nodes
  · rw [a.publics] at hu
    exact (List.mem_append.1 hu).elim (g.publics u) (hU u)
  · obtain ⟨b1, b2, b3, -⟩ := g.batch x
    exact ⟨a.modes.2.2.2.1.trans b1, k ▸ b2, a.modes.2.2.2.2 ▸ b3, hB x⟩
/-- A change that leaves wires, places, public vectors and regions as they are. -/
theorem Core.same (g : Core c) (e1 : d.plan.terms = c.plan.terms) (e2 : d.plan.parties = c.plan.parties) (e3 : d.plan.run = c.plan.run)
    (e4 : d.plan.nodes = c.plan.nodes) (e5 : d.plan.steps = c.plan.steps) (e6 : d.plan.publics = c.plan.publics)
    (e7 : d.plan.regions = c.plan.regions) (h0 : d.slot.val < c.plan.terms.slots.val)
    (hC : ∀ k ∈ d.plan.checks.val, k.wires.2.val ≤ c.plan.nodes.val.length)
    (hB : c.plan.run = false → d.«name» = (0#usize, 0#usize) ∧ d.plan.checks.val = [] ∧ d.growth.ahead.val = [])
    (e8 : fixedOf d.plan = fixedOf c.plan := by rfl)
    (hK : (∀ k ∈ tallies c.plan, k.wires.2.val ≤ c.plan.nodes.val.length) → ∀ k ∈ tallies d.plan, k.wires.2.val ≤ c.plan.nodes.val.length := by
      exact id) : Wider c.plan d.plan ∧ Core d := by
  have W : Wider c.plan d.plan := ⟨e1, e2, e3, e4 ▸ le_rfl, fun w _ => by unfold node; rw [e4], e5 ▸ List.prefix_rfl, e6 ▸ List.prefix_rfl,
    e7 ▸ le_rfl, fun r _ => by unfold region; rw [e7]; exact ⟨rfl, le_rfl, rfl⟩, e8⟩
  exact ⟨W, g.wider (T := []) W (by simp [e5]) h0 (fun _ _ _ => by rw [e4] at *; omega) (e6 ▸ g.publics) (fun _ _ _ => by rw [e5] at *; omega)
    (by simp) (g.regions.same W e7) (e4 ▸ hC) (fun x => by simpa using hB x) (e4 ▸ hK g.tallied)⟩

/-! ## Rows, ties and numbers -/
/-- d keeps all that Rest reads of c. -/
structure Holds' (c d : Program) : Prop where
  wider : Wider c.plan d.plan
  has : ∀ w, Own c w → Own d w
  reach : reach c ≤ reach d
  ties : c.plan.ties.val <+: d.plan.ties.val
  factors : c.plan.factors.val <+: d.plan.factors.val
theorem Appends.holds (h : Firm c n) (a : Appends c d N U T L) (x : Newer c T) : Holds' c d :=
  ⟨a.wider, fun _ y => y.append a x, reach_append h a, a.same.1 ▸ List.prefix_rfl, a.same.2.2.1 ▸ List.prefix_rfl⟩
theorem Answers.wider {P Q : Plan} {l u} (x : Answers P l u) (W : Wider P Q) : Answers Q l u := by
  unfold Answers at *
  rw [W.shown x.1.1, W.run]
  exact ⟨⟨x.1.1.trans_le W.publics.length_le, x.1.2⟩, x.2.imp (fun ⟨a, s, hs, y⟩ => ⟨a, s, W.steps.subset hs, y⟩) id⟩
theorem LineFits.mono (e : Holds' c d) {l : Line} (x : LineFits c l) : LineFits d l := by
  have W := e.wider
  obtain ⟨x1, x2, x3, x4⟩ := x
  refine ⟨fun w hw => ⟨e.has w (x1 w hw).1, W.ready (x1 w hw).1.lt ▸ (x1 w hw).2.trans e.reach⟩,
    fun y hy => ⟨W.dotFits (x2 y hy).1, W.sideOk (x2 y hy).2.1, (x2 y hy).2.2⟩, fun y hy => ⟨(x3 y hy).1, W.isWire (x3 y hy).2.1, (x3 y hy).2.2⟩, ?_⟩
  generalize l.slot = s at *
  cases s <;> simp only at x4 ⊢
  · obtain ⟨y1, y2, y3, y4, y5, a, ha, y6⟩ := x4
    exact ⟨y1, y2, y3, y4, y5, a, ha, W.terms ▸ W.isWire y6.1, y6.2⟩
  · obtain ⟨y0, y1, y2, y3, y4⟩ := x4
    exact ⟨⟨W.terms ▸ y0.1, y0.2.1, fun w hw => let z := y0.2.2.1 w hw; ⟨e.has w z.1, W.ready z.1.lt ▸ z.2.trans e.reach⟩,
      fun a b => (y0.2.2.2 (W.run ▸ a) b).imp (fun ⟨t, ht, z⟩ => ⟨t, W.steps.subset ht, z⟩) id⟩, y1, W.formOk y2,
      fun a ha => let z := y3 a ha; ⟨W.isWire z.1, z.2.1, fun b => let ⟨t, ht, e⟩ := z.2.2 b; ⟨t, W.steps.subset ht, e⟩⟩,
      fun u hu => (y4 u hu).wider W⟩
theorem Holds'.tie (e : Holds' c d) (h : Firm c n) {i : ℕ} (hi : i < c.plan.ties.val.length) : i < d.plan.ties.val.length ∧
    sides d.plan i = sides c.plan i ∧ tied d.plan i = tied c.plan i ∧ modOf d.plan i = modOf c.plan i := by
  have s : sides d.plan i = sides c.plan i := by unfold sides; rw [prefix_get e.ties hi]
  have lt := (h.ties i hi).2
  refine ⟨hi.trans_le e.ties.length_le, s, ?_, ?_⟩
  · unfold tied; rw [s]
    exact congrArg List.sum (List.map_congr_left fun w hw => by rw [(e.wider.fields (lt w hw)).2.1])
  · unfold modOf; rw [s]
    exact if_congr (exists_congr fun w => and_congr_right fun hw => by rw [(e.wider.fields (lt w (List.mem_of_mem_head? hw))).1]) rfl rfl
theorem NumbersFit.mono (h : Firm c n) (e : Holds' c d) {x} (hx : NumbersFit c x) : NumbersFit d x := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  refine ⟨x1, e.wider.parties ▸ x2, fun b hb => ⟨e.has _ (x3 b hb).1, e.wider.isWire (x3 b hb).2.1, (e.wider.knows (x3 b hb).1.lt).2 (x3 b hb).2.2⟩,
    x4, ?_⟩
  generalize x.factors = y at *
  cases y <;> simp only at x5 ⊢
  · obtain ⟨a, -, b, k⟩ := e.tie h x5.1
    exact ⟨a, x5.2.1, b ▸ x5.2.2.1, k ▸ x5.2.2.2⟩
  · exact ⟨x5.1.trans_le e.factors.length_le, prefix_get e.factors x5.1 ▸ x5.2.1, x5.2.2⟩
omit M in
theorem AheadFits.mono (e : Holds' c d) {a} (ha : a.place.val < c.plan.steps.val.length) (x : AheadFits c a) : AheadFits d a := by
  unfold AheadFits at *
  rw [e.wider.step ha]
  exact ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, fun w hw => e.has _ (x.2.2.2.2.2.2 w hw)⟩
/-- Two lines that differ in name and rule alone. -/
def Alike (a b : Line) : Prop := ∃ x y, b = { a with «name» := x, rule := y }
omit M in
theorem Alike.refl (a : Line) : Alike a a := ⟨_, _, rfl⟩
/-- Rest holds after a step if it holds for the new lines, places, ties, numbers and early places. -/
theorem Rest.grow (h : Firm c n) (e : Holds' c d) (r : Rest c)
    (h0 : ∀ l ∈ c.plan.lines.val, ∃ l' ∈ d.plan.lines.val, Alike l l')
    (h1 : ∀ l ∈ d.plan.lines.val, (∃ l' ∈ c.plan.lines.val, Alike l' l) ∨ LineFits d l)
    (h2 : ∀ s ∈ d.plan.steps.val, s ∈ c.plan.steps.val ∨ ∀ f ∈ s.form, (∀ w ∈ reads f ++ dotWires s ++ nats s.parts.val, Own d w) ∧
      (s.inner = none → ∃ l ∈ d.plan.lines.val, l.form = f ∧ l.dot = s.dot ∧ l.parts = s.parts ∧ Rowed s l))
    (h3 : ∀ t < d.plan.ties.val.length, t < c.plan.ties.val.length ∨
      sides d.plan t ≠ [] ∧ ∀ w ∈ sides d.plan t, Own d w ∧ (node d.plan w).ring = tieRing (modOf d.plan t))
    (h4 : ∀ x ∈ d.plan.numbers.val, x ∈ c.plan.numbers.val ∨ NumbersFit d x)
    (h5 : ∀ a ∈ d.growth.ahead.val, (∃ b ∈ c.growth.ahead.val, ∃ x y, a = { b with kept := x, rule := y }) ∨ AheadFits d a) : Rest d := by
  refine ⟨fun l hl => (h1 l hl).elim ?_ id, fun s hs f hf i => (h2 s hs).elim (fun o => ?_) fun o => (o f hf).2 i,
    fun t ht => (h3 t ht).elim (fun o => ?_) id, fun x hx => (h4 x hx).elim (fun o => (r.numbers x o).mono h e) id,
    fun a ha => (h5 a ha).elim ?_ id, fun s hs f hf w hw => (h2 s hs).elim (fun o => e.has w (r.named s o f hf w hw)) fun o => (o f hf).1 w hw⟩
  · rintro ⟨l', o, _, _, rfl⟩
    exact (r.lines l' o).mono e
  · obtain ⟨l, a, b⟩ := r.forms s o f hf i
    obtain ⟨_, a', _, _, rfl⟩ := h0 l a
    exact ⟨_, a', b⟩
  · obtain ⟨-, a, -, b⟩ := e.tie h o
    rw [a, b]
    exact ⟨(r.ties t o).1, fun w hw => let y := (r.ties t o).2 w hw; ⟨e.has w y.1, (e.wider.fields y.1.lt).1.trans y.2⟩⟩
  · rintro ⟨b, o, _, _, rfl⟩
    exact (r.ahead b o).mono e (h.ahead b o).1
theorem Rest.append (h : Firm c n) (r : Rest c) (a : Appends c d N U T L) (x : Newer c T) (h1 : ∀ l ∈ L, LineFits d l)
    (h2 : ∀ s ∈ T, ∀ f ∈ s.form, (∀ w ∈ reads f ++ dotWires s ++ nats s.parts.val, Own d w) ∧
      (s.inner = none → ∃ l ∈ L, l.form = f ∧ l.dot = s.dot ∧ l.parts = s.parts ∧ Rowed s l)) : Rest d := by
  refine r.grow h (a.holds h x) (fun l hl => ⟨l, a.lines ▸ List.mem_append_left _ hl, .refl l⟩) (fun l hl => ?_) (fun s hs => ?_)
    (fun t ht => .inl (a.same.1 ▸ ht)) (fun y hy => .inl (a.same.2.1 ▸ hy)) fun y hy => .inl ⟨y, a.modes.2.2.2.2 ▸ hy, _, _, rfl⟩
  · rw [a.lines] at hl
    exact (List.mem_append.1 hl).imp (fun o => ⟨l, o, .refl l⟩) (h1 l)
  · rw [a.steps] at hs
    refine (List.mem_append.1 hs).imp id fun o f hf => ⟨(h2 s o f hf).1, fun i => ?_⟩
    obtain ⟨l, y, z⟩ := (h2 s o f hf).2 i
    exact ⟨l, a.lines ▸ List.mem_append_right _ y, z⟩
/-- Unclosed holds after a step if each new drawn wire is a source or the mask of a new place, and new regions hold such wires. -/
theorem Unclosed.append (g : Core c) (u : Unclosed c) (a : Appends c d N U T L)
    (h1 : ∀ w, c.plan.nodes.val.length ≤ w → w < d.plan.nodes.val.length → ∀ G x, (node d.plan w).op = .Drawn G x →
      From d.plan w .Source ∨ ∃ s ∈ T, w ∈ nats (spent s))
    (h2 : ∀ r, c.plan.regions.val.length ≤ r → r < d.plan.regions.val.length →
      (region d.plan r).stream = .Source ∨ (region d.plan r).stream = .Mask) (h3 : ∀ x ∈ N, ∀ k, x.ring ≠ .L k) : Unclosed d := by
  obtain ⟨-, -, -, -, -, -, a7, a8, a9, -⟩ := a.same
  refine ⟨by rw [a7, a8]; exact u.none, fun x G hG => ?_, fun w hw G x e => ?_, by rw [a.wider.run, a.wider.parties]; exact u.panel,
    fun w hw k e => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hG
    rw [Proof.region_eq hr]
    by_cases o : r < c.plan.regions.val.length
    · rw [a.streams r o]
      exact u.streams (a.wider.run.symm.trans x) _ (mem_get o)
    · exact h2 r (by omega) hr
  · by_cases o : w < c.plan.nodes.val.length
    · rcases u.uses w o G x ((a.wider.op o).symm.trans e) with y | ⟨s, hs, y⟩ | y
      · exact .inl (a.wider.from o (g.nodes w o) y)
      · exact .inr (.inl ⟨s, a.wider.steps.subset hs, y⟩)
      · exact .inr (.inr (a9 ▸ a.tallies ▸ y))
    · exact (h1 w (by omega) hw G x e).imp id fun ⟨s, hs, y⟩ => .inl ⟨s, a.steps ▸ List.mem_append_right _ hs, y⟩
  · by_cases o : w < c.plan.nodes.val.length
    · exact a.tallies ▸ u.inner w o k (a.node o ▸ e)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 o)
      rw [a.node_new] at e
      exact absurd e (h3 _ (mem_get (by have := a.lengths.1; omega)) k)

end Refine.SeedEngine.Batch.Full
