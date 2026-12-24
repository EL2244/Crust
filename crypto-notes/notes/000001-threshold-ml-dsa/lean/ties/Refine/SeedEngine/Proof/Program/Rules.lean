import Refine.SeedEngine.Proof.Program.Effects
import Refine.SeedEngine.Proof.Program.Wider
import Refine.SeedEngine.Statement.Link
import Refine.SeedEngine.Statement.Terms
/-! # The rules on wires, regions and masks -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- Wire w may mask a place of round r. -/
def Masks (P : Plan) (w r : ℕ) : Prop := From P w .Mask ∨ (∃ b, (node P w).op = .Low b) ∧ (node P w).ready.val < r
/-- The rules that the parts of calls keep. -/
structure Core (c : Program) : Prop where
  parties : let p := c.plan.parties; let t := c.plan.terms
    p.preparers.val ||| p.outsiders.val < 2 ^ t.n.val ∧ p.preparers.val &&& p.outsiders.val = 0 ∧ Within p.wide p.preparers ∧
    Within p.narrow p.preparers ∧ 2 * t.f.val < card p.wide ∧ t.f.val < card p.narrow ∧
    (t.slots.val = 1 ∨ card p.preparers = t.n.val)
  nodes : ∀ w < c.plan.nodes.val.length, NodeOk c.plan w
  steps : ∀ p < c.plan.steps.val.length, Fits c.plan p
  regions : ∀ G ∈ c.plan.regions.val, G.slot.val < c.plan.terms.slots.val ∧ ∀ p V, G.family = .Known p V → p.val < 32
  order : ∀ w w' r a a', w < w' → w' < c.plan.nodes.val.length → (node c.plan w).op = .Drawn r a → (node c.plan w').op = .Drawn r a' →
    a.val + pieces (node c.plan w) ≤ a'.val
  owned : ∀ w < c.plan.nodes.val.length, ∀ G a, (node c.plan w).op = .Drawn G a → ∀ j < c.plan.terms.n.val,
    (Knows c.plan w j ↔ Owned (region c.plan G.val).family j)
  shown : ∀ w < c.plan.nodes.val.length, (node c.plan w).op = .Shown → ∃ s ∈ c.plan.steps.val, s.out.map (·.val) = some w ∧
    ∀ j < c.plan.terms.n.val, Knows c.plan w j → ∃ i, s.kind = .Input i ∧ i.val = j
  masks : ∀ p < c.plan.steps.val.length, ∀ a ∈ (step c.plan p).mask, Masks c.plan a.val (step c.plan p).round.val ∧
    ∀ p' < c.plan.steps.val.length, (step c.plan p').mask = some a → p' = p
  second : ∀ w w' r a a', w < w' → w' < c.plan.nodes.val.length → (node c.plan w).op = .Second r a → (node c.plan w').op = .Second r a' →
    (region c.plan r.val).unit ≠ .Small → a.val + pieces (node c.plan w) ≤ a'.val
def LineFits (c : Program) (L : Line) : Prop := (∀ w ∈ reads L.form ++ L.wire.toList.map (·.val), Has c w) ∧ match L.slot with
  | some s => (L.ring = .K ∨ L.ring = .F ∨ L.ring = .P ∨ L.ring = .Large → s.val = 0) ∧ FormOk c.plan L.form L.ring L.count.val ∧
      (∀ a ∈ L.wire, IsWire c.plan a.val L.ring L.count.val ∧ (node c.plan a.val).ready.val ≤ weighedOf c) ∧
      ∀ u ∈ L.public, IsShown c.plan u.val L.ring L.count.val ∧ ∃ s ∈ c.plan.steps.val, s.kind = .Open ∧ s.public = some u
  | none => L.ring = .K ∧ L.count.val = 1 ∧ L.form.products.val = [] ∧ L.wire = none ∧ L.public = none ∧ L.form.star = none ∧
      ∃ a ∈ L.form.linear, IsWire c.plan a.val .K c.plan.terms.slots.val
def NumbersFit (c : Program) (x : Numbers) : Prop := x.owner.val < 32 ∧ c.plan.parties.preparers.val.testBit x.owner.val ∧
  (∀ b ∈ x.bits.val, Has c b.1.val ∧ IsWire c.plan b.1.val .Bit x.count.val ∧ Knows c.plan b.1.val x.owner.val) ∧
  (x.bits.val.map (·.2.val)).sum < 2 ^ 23 ∧ match x.factors with
  | .Direct i a => i.val < c.plan.ties.val.length ∧ a.val < q ∧ x.count.val = tied c.plan i.val
  | .Given s => s.val < c.plan.factors.val.length ∧ x.count = c.plan.factors.val[s.val]!
/-- The rules that whole calls keep. -/
structure Rest (c : Program) : Prop where
  lines : ∀ L ∈ c.plan.lines.val, LineFits c L
  forms : ∀ s ∈ c.plan.steps.val, ∀ f ∈ s.form, ∃ L ∈ c.plan.lines.val, L.form = f ∧ Rowed s L
  ties : ∀ t ∈ c.plan.ties.val, ∀ w ∈ t.val, Has c w.val ∧ (node c.plan w.val).ring = .Residue
  numbers : ∀ x ∈ c.plan.numbers.val, NumbersFit c x

section
variable {c c' : Program} {n : ℕ}
theorem get_snoc {α : Type} [Inhabited α] (l : List α) (x : α) : (l ++ [x])[l.length]! = x := by simp
theorem mem_get {α : Type} [Inhabited α] {l : List α} {x : α} (h : x ∈ l) : ∃ i < l.length, l[i]! = x := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by rw [getElem!_pos l i hi, e]⟩
theorem get_mem {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h

/-- Core holds on a wider plan if it holds for the new wires, places and regions. -/
theorem Core.grow (h : Sound c n) (g : Core c) (W : Wider c.plan c'.plan)
    (hn : ∀ w, c.plan.nodes.val.length ≤ w → w < c'.plan.nodes.val.length → NodeOk c'.plan w ∧
      (∀ G a, (node c'.plan w).op = .Drawn G a → (∀ j < c'.plan.terms.n.val, (Knows c'.plan w j ↔ Owned (region c'.plan G.val).family j)) ∧
        ∀ v < w, ∀ b, (node c'.plan v).op = .Drawn G b → b.val + pieces (node c'.plan v) ≤ a.val) ∧
      ((node c'.plan w).op = .Shown → ∃ s ∈ c'.plan.steps.val, s.out.map (·.val) = some w ∧
        ∀ j < c'.plan.terms.n.val, Knows c'.plan w j → ∃ i, s.kind = .Input i ∧ i.val = j) ∧
      ∀ G a, (node c'.plan w).op = .Second G a → (region c'.plan G.val).unit ≠ .Small →
        ∀ v < w, ∀ b, (node c'.plan v).op = .Second G b → b.val + pieces (node c'.plan v) ≤ a.val)
    (hs : ∀ p, c.plan.steps.val.length ≤ p → p < c'.plan.steps.val.length → Fits c'.plan p ∧ ∀ a ∈ (step c'.plan p).mask,
      Masks c'.plan a.val (step c'.plan p).round.val ∧ ∀ p' < c'.plan.steps.val.length, (step c'.plan p').mask = some a → p' = p)
    (hr : ∀ r, c.plan.regions.val.length ≤ r → r < c'.plan.regions.val.length →
      (region c'.plan r).slot.val < c.plan.terms.slots.val ∧ ∀ p V, (region c'.plan r).family = .Known p V → p.val < 32)
    (hk : c'.plan.firm = c.plan.firm := by rfl) : Core c' := by
  have inside : ∀ w < c.plan.nodes.val.length, ∀ G a, (node c.plan w).op = .Drawn G a → G.val < c.plan.regions.val.length := fun w hw G a e => by
    have := (g.nodes w hw).2.2.2.2; simp only [e] at this; exact this.1
  refine ⟨by rw [W.terms, W.parties]; exact g.parties, fun w hw => ?_, fun p hp => ?_, fun G hG => ?_, fun w w' r a a' h1 h2 e e' => ?_,
    fun w hw G a e j hj => ?_, fun w hw e => ?_, fun p hp a ha => ?_, fun w w' r a a' h1 h2 e e' u => ?_⟩
  · by_cases o : w < c.plan.nodes.val.length
    · exact W.nodeOk o (g.nodes w o)
    · exact (hn w (by omega) hw).1
  · by_cases o : p < c.plan.steps.val.length
    · exact W.fits inside o (g.steps p o) hk
    · exact (hs p (by omega) hp).1
  · obtain ⟨r, hr', rfl⟩ := mem_get hG
    rw [W.terms]
    by_cases o : r < c.plan.regions.val.length
    · have f := W.parts o
      have := g.regions _ (get_mem o)
      exact ⟨f.2.2.2.1 ▸ this.1, fun p V e => this.2 p V (f.2.1.symm.trans e)⟩
    · exact hr r (by omega) hr'
  · by_cases o : w' < c.plan.nodes.val.length
    · rw [W.pieces (h1.trans o)]
      exact g.order w w' r a a' h1 o ((W.fields (h1.trans o)).2.2.2.2.2.1.symm.trans e) ((W.fields o).2.2.2.2.2.1.symm.trans e')
    · exact ((hn w' (by omega) h2).2.1 r a' e').2 w h1 a e
  · by_cases o : w < c.plan.nodes.val.length
    · have e' := (W.fields o).2.2.2.2.2.1.symm.trans e
      rw [(W.parts (inside w o G a e')).2.1, W.knows o]
      exact g.owned w o G a e' j (W.terms ▸ hj)
    · exact ((hn w (by omega) hw).2.1 G a e).1 j hj
  · by_cases o : w < c.plan.nodes.val.length
    · obtain ⟨s, h1, h2, h3⟩ := g.shown w o ((W.fields o).2.2.2.2.2.1.symm.trans e)
      exact ⟨s, W.steps.subset h1, h2, fun j hj k => h3 j (W.terms ▸ hj) ((W.knows o).1 k)⟩
    · exact (hn w (by omega) hw).2.2.1 e
  · by_cases o : p < c.plan.steps.val.length
    · have ha' : a ∈ (step c.plan p).mask := W.step o ▸ ha
      have m := g.masks p o a ha'
      have lt := (h.steps _ (get_mem o)).2.2.2.2 a ha'
      refine ⟨m.1.imp (W.from lt (g.nodes _ lt)) fun y => by rw [W.step o, (W.fields lt).2.2.2.2.2.1, (W.fields lt).2.2.1]; exact y, fun p' hp' e => ?_⟩
      by_cases o' : p' < c.plan.steps.val.length
      · exact m.2 p' o' (W.step o' ▸ e)
      · exact (((hs p' (by omega) hp').2 a e).2 p hp ha).symm
    · exact (hs p (by omega) hp).2 a ha
  · by_cases o : w' < c.plan.nodes.val.length
    · have e1 := (W.fields (h1.trans o)).2.2.2.2.2.1.symm.trans e
      have := (g.nodes w (h1.trans o)).2.2.2.2
      simp only [e1] at this
      rw [W.pieces (h1.trans o)]
      exact g.second w w' r a a' h1 o e1 ((W.fields o).2.2.2.2.2.1.symm.trans e') ((W.parts this.1).2.2.1 ▸ u)
    · exact (hn w' (by omega) h2).2.2.2 r a' e' u w h1 a e
/-- The case of a plan with the same wires, places and regions. -/
theorem Core.same (g : Core c) (h : Sound c n) (W : Wider c.plan c'.plan) (e1 : c'.plan.nodes.val.length = c.plan.nodes.val.length)
    (e2 : c'.plan.steps = c.plan.steps) (e3 : c'.plan.regions.val.length = c.plan.regions.val.length)
    (hk : c'.plan.firm = c.plan.firm := by rfl) : Core c' :=
  g.grow h W (fun _ _ _ => by omega) (fun _ _ _ => by rw [e2] at *; omega) (fun _ _ _ => by omega) hk

theorem wider_addNode (h : Sound c n) (x : Node) : Wider c.plan (addNode x c).2.plan := by
  have e : (addNode x c).2.plan.nodes.val = c.plan.nodes.val ++ [x] := snoc_val x (by have := h.lengths.1; have := h.small; omega)
  exact ⟨rfl, rfl, by rw [e]; simp, fun w hw => by unfold node; rw [prefix_get (e ▸ List.prefix_append ..) hw], List.prefix_rfl, List.prefix_rfl,
    le_rfl, fun _ _ => ⟨rfl, le_rfl⟩⟩
theorem node_addNode (h : Sound c n) (x : Node) : (addNode x c).2.plan.nodes.val.length = c.plan.nodes.val.length + 1 ∧
    node (addNode x c).2.plan c.plan.nodes.val.length = x ∧ (addNode x c).1.val = c.plan.nodes.val.length := by
  have l := h.lengths.1; have := h.small
  have e : (addNode x c).2.plan.nodes.val = c.plan.nodes.val ++ [x] := snoc_val x (by omega)
  exact ⟨by rw [e]; simp, by unfold node; rw [e, get_snoc], word_val (by omega)⟩
theorem wider_addShown (h : Sound c n) (ring : Ring) (count ready : Usize) (b : Bool) : Wider c.plan (addShown ring count ready b c).2.plan :=
  ⟨rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, by
    rw [show (addShown ring count ready b c).2.plan.publics.val = _ from snoc_val _ (by have := h.lengths.2.1; have := h.small; omega)]
    exact List.prefix_append .., le_rfl, fun _ _ => ⟨rfl, le_rfl⟩⟩
theorem shown_addShown (h : Sound c n) (ring : Ring) (count ready : Usize) (b : Bool) : let a := addShown ring count ready b c
    a.2.plan.publics.val.length = c.plan.publics.val.length + 1 ∧ shown a.2.plan a.1.val = ⟨ring, count, ready, b⟩ ∧
      a.1.val = c.plan.publics.val.length := by
  have l := h.lengths.2.1; have := h.small
  have e : (addShown ring count ready b c).2.plan.publics.val = _ := snoc_val _ (by omega)
  have e' : (addShown ring count ready b c).1.val = _ := word_val (by omega)
  exact ⟨by rw [e]; simp, by unfold shown; rw [e, e', get_snoc], e'⟩
theorem steps_addStep (h : Sound c n) (s : Step) : (addStep s c).2.plan.steps.val = c.plan.steps.val ++ [s] :=
  snoc_val _ (by have := h.steps_le; have := h.small; omega)
theorem wider_addStep (h : Sound c n) (s : Step) : Wider c.plan (addStep s c).2.plan :=
  ⟨rfl, rfl, le_rfl, fun _ _ => rfl, by rw [steps_addStep h]; exact List.prefix_append .., List.prefix_rfl, le_rfl, fun _ _ => ⟨rfl, le_rfl⟩⟩
theorem step_addStep (h : Sound c n) (s : Step) : step (addStep s c).2.plan c.plan.steps.val.length = s := by
  unfold step; rw [steps_addStep h, get_snoc]

variable (h : Sound c n) (g : Core c)
include g
theorem Core.need (p : Prop) : Core (need c p) := ⟨g.1, g.2, g.3, g.4, g.5, g.6, g.7, g.8, g.9⟩
theorem Core.turnTo (s : Usize) : Core (turnTo s c) := ⟨g.1, g.2, g.3, g.4, g.5, g.6, g.7, g.8, g.9⟩
include h
theorem Core.addShown (ring : Ring) (count ready : Usize) (b : Bool) : Core (addShown ring count ready b c).2 :=
  g.same h (wider_addShown h ..) rfl rfl rfl
theorem Core.addLine (ring : Ring) (count : Usize) (f : Form) (w u slot rule) : Core (addLine ring count f w u slot rule c) :=
  g.same h ⟨rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, fun _ _ => ⟨rfl, le_rfl⟩⟩ rfl rfl rfl
/-- A wire that is neither drawn nor shown. -/
theorem Core.addNode (x : Node) (h1 : ∀ r a, x.op ≠ .Drawn r a) (h2 : x.op ≠ .Shown)
    (hx : NodeOk (addNode x c).2.plan c.plan.nodes.val.length) (h3 : ∀ G a, x.op = .Second G a → (region c.plan G.val).unit ≠ .Small →
      ∀ v < c.plan.nodes.val.length, ∀ b, (node c.plan v).op = .Second G b → b.val + pieces (node c.plan v) ≤ a.val := by nofun) :
    Core (addNode x c).2 := by
  have e := node_addNode h x
  refine g.grow h (wider_addNode h x) (fun w a b => ?_) (fun p a b => absurd b (not_lt.2 a)) fun p a b => absurd b (not_lt.2 a)
  obtain rfl : w = c.plan.nodes.val.length := by omega
  exact ⟨hx, fun G a o => absurd (e.2.1 ▸ o) (h1 G a), fun o => absurd (e.2.1 ▸ o) h2, fun G a o u v hv b o' => by
    rw [(wider_addNode h x).pieces hv]
    exact h3 G a (e.2.1 ▸ o) u v hv b (((wider_addNode h x).fields hv).2.2.2.2.2.1.symm.trans o')⟩
/-- A place with no wire of its own, whose mask, if any, serves no other place. -/
theorem Core.addStep (s : Step) (hs : Fits (addStep s c).2.plan c.plan.steps.val.length)
    (hm : ∀ a ∈ s.mask, Masks c.plan a.val s.round.val ∧ ∀ t ∈ c.plan.steps.val, t.mask ≠ some a) : Core (addStep s c).2 := by
  have W := wider_addStep h s
  have l : (Build.addStep s c).2.plan.steps.val.length = c.plan.steps.val.length + 1 := by rw [steps_addStep h]; simp
  refine g.grow h W (fun p a b => absurd b (not_lt.2 a)) (fun p a b => ?_) fun p a b => absurd b (not_lt.2 a)
  obtain rfl : p = c.plan.steps.val.length := by omega
  refine ⟨hs, fun a ha => ?_⟩
  rw [step_addStep h] at ha
  refine ⟨by rw [step_addStep h]; exact (hm a ha).1, fun p' hp' e => ?_⟩
  by_contra o
  have o' : p' < c.plan.steps.val.length := by omega
  exact (hm a ha).2 _ (get_mem o') (by rw [W.step o'] at e; exact e)
omit g in
theorem len_le {G : Region} (hG : G ∈ c.plan.regions.val) : G.len.val + 1 ≤ n :=
  (List.single_le_sum (by simp) _ (List.mem_map.2 ⟨G, hG, rfl⟩)).trans h.sums.2.1
omit h g in
theorem room_eq {x : Node} (hr : RingOk x.ring) : pieces x = room x.ring x.count.val := by
  unfold pieces; rcases hr with (e | e | e | e) | ⟨k, e | e, -⟩ | e | e | e | e <;> rw [e] <;> rfl
omit h g in
theorem fits_unitOf {ring : Ring} (hr : RingOk ring) : FitsUnit ring (unitOf ring) := by
  rcases hr with (rfl | rfl | rfl | rfl) | ⟨k, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl
  iterate 4 rfl
  exacts [.inl ⟨_, rfl, bytes_val _⟩, ⟨_, rfl, bytes_val _⟩, .inl rfl, rfl, rfl, rfl]
omit g in
/-- The program after the region of a drawn wire has grown, and before the wire is added. -/
theorem drawnAs_parts (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool)
    (h1 : n + room ring count.val < 2 ^ 32 - 2 ^ 20) : ∃ (r a : Usize) (v : alloc.vec.Vec Region),
    let d : Program := Build.need { c with plan.regions := v } (Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unit ≠ .Large))
    Build.drawnAs u family ring count unit slot sealed c =
      Build.addNode ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, sealed, .Drawn r a⟩ d ∧
    Wider c.plan d.plan ∧ r.val < v.val.length ∧ v.val.length ≤ c.plan.regions.val.length + 1 ∧
    (c.plan.regions.val.length < v.val.length → r.val = c.plan.regions.val.length) ∧
    (region d.plan r.val).stream = u ∧ (region d.plan r.val).family = family ∧ (region d.plan r.val).unit = unit ∧
    (region d.plan r.val).slot = slot ∧ (region d.plan r.val).len.val = a.val + room ring count.val ∧
    (r.val < c.plan.regions.val.length → a = (region c.plan r.val).len) ∧ (region d.plan r.val).copy = none := by
  have hb := h.beforeAs_len u family unit slot
  have hl := grownAs_length c u family unit slot (room ring count.val)
  have hs := spotAs_le c u family unit slot
  have lv := h.grownAs_val u family unit slot (room ring count.val)
  obtain ⟨b1, b2, b3, b4, -, -, b7, -⟩ := beforeAs_fields c u family unit slot
  have nl : (word ((beforeAs c u family unit slot).len.val + room ring count.val)).val = _ := word_val (by omega)
  have e : ∀ p r, region (Build.need { c with plan.regions := vec (grownAs c u family unit slot (room ring count.val)) } p).plan r =
      (grownAs c u family unit slot (room ring count.val))[r]! := fun p r => by show (vec _).val[r]! = _; rw [lv]
  refine ⟨word (spotAs c u family unit slot), (beforeAs c u family unit slot).len, vec (grownAs c u family unit slot (room ring count.val)), rfl,
    ⟨rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, List.prefix_rfl, by show _ ≤ (vec _).val.length; rw [lv]; omega, fun i hi => ?_⟩, ?_⟩
  · rw [e]
    by_cases o : i = spotAs c u family unit slot
    · rw [o, grownAs_spot, ← beforeAs_old c _ _ _ _ (o ▸ hi)]; exact ⟨rfl, by rw [nl]; omega⟩
    · rw [grownAs_other c _ _ _ _ _ hi o]; exact ⟨rfl, le_rfl⟩
  · simp only [h.spot_val, e, lv, grownAs_spot]
    exact ⟨by omega, by omega, fun x => by omega, b1, b2, b3, b4, nl, fun x => by rw [beforeAs_old c _ _ _ _ x], b7⟩
omit g in
theorem Sound.nodes_only (v) (p : Prop) : (Build.need { c with plan.regions := v } p).plan.nodes.val.length + 1 < 2 ^ 32 := by
  have := h.lengths.1; have := h.small; show c.plan.nodes.val.length + 1 < _; omega
omit h g in
theorem addNode_facts (hl : c.plan.nodes.val.length + 1 < 2 ^ 32) (x : Node) : Wider c.plan (Build.addNode x c).2.plan ∧
    (Build.addNode x c).2.plan.nodes.val.length = c.plan.nodes.val.length + 1 ∧
    node (Build.addNode x c).2.plan c.plan.nodes.val.length = x ∧ (Build.addNode x c).1.val = c.plan.nodes.val.length := by
  have e : (Build.addNode x c).2.plan.nodes.val = c.plan.nodes.val ++ [x] := snoc_val x hl
  exact ⟨⟨rfl, rfl, by rw [e]; simp, fun w hw => by unfold node; rw [prefix_get (e ▸ List.prefix_append ..) hw], List.prefix_rfl,
    List.prefix_rfl, le_rfl, fun _ _ => ⟨rfl, le_rfl⟩⟩, by rw [e]; simp, by unfold node; rw [e, get_snoc], word_val (by omega)⟩
omit h g in
theorem refused_need {p : Prop} : (Build.need c p).refused = false ↔ c.refused = false ∧ p := by simp [Build.need]
omit h g in
theorem refused_addNode {x : Node} : (Build.addNode x c).2.refused = false ↔ c.refused = false ∧ 0 < x.count.val := refused_need
omit h g in
theorem one_bit {j : Usize} {i : ℕ} (hj : j.val < 32) (e : (one j).val.testBit i) : i = j.val := by
  rw [one, Nat.mod_eq_of_lt hj, set_val (Nat.pow_lt_pow_right (by norm_num) hj), Nat.testBit_two_pow] at e
  exact (of_decide_eq_true e).symm
omit h g in
theorem one_pow {j : Usize} (hj : j.val < 32) : (one j).val = 2 ^ j.val := by
  rw [one, Nat.mod_eq_of_lt hj, set_val (Nat.pow_lt_pow_right (by norm_num) hj)]
omit h g in
theorem knows_owned (t : Valid c.plan.terms) {family : Family} (a : Admits c family) {j : ℕ} (hj : j < c.plan.terms.n.val) :
    (knows c family).val.testBit j ↔ Owned family j := by
  cases family with
  | All => simp [knows, Owned]
  | Known p V => exact ⟨one_bit a.1, fun e => by rw [show j = p.val from e, knows, one_pow a.1]; simp⟩
  | One U =>
    have hn := t.2.2.1
    have : 2 ^ c.plan.terms.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hn
    have e : (~~~U).val = (~~~U.bv).toNat := rfl
    simp only [knows, UScalar.val_and, Nat.testBit_and, Bool.and_eq_true, holders, Owned]
    rw [set_val (by omega), Nat.testBit_two_pow_sub_one, e, ← BitVec.getLsbD, BitVec.getLsbD_not]
    have : j < 32 := by omega
    show _ ∧ (decide (j < 32) && _) = true ↔ _
    simp only [hj, this, decide_true, Bool.true_and, true_and, Bool.not_eq_true']
    rfl
omit g in
/-- The wire that drawn adds. -/
theorem drawnAs_facts (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool)
    (h1 : n + room ring count.val < 2 ^ 32 - 2 ^ 20) : let a := Build.drawnAs u family ring count unit slot sealed c
    Wider c.plan a.2.plan ∧ a.1.val = c.plan.nodes.val.length ∧ a.2.plan.nodes.val.length = c.plan.nodes.val.length + 1 ∧
    a.2.plan.steps = c.plan.steps ∧ a.2.plan.publics = c.plan.publics ∧ a.2.slot = c.slot ∧ From a.2.plan a.1.val u ∧
    (∃ r i, node a.2.plan a.1.val = ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, sealed, .Drawn r i⟩ ∧
      r.val < a.2.plan.regions.val.length ∧ (region a.2.plan r.val).unit = unit ∧ (region a.2.plan r.val).copy = none ∧
      (region a.2.plan r.val).len.val = i.val + room ring count.val ∧ (r.val < c.plan.regions.val.length → i = (region c.plan r.val).len)) ∧
    (a.2.refused = false ↔ c.refused = false ∧ (Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unit ≠ .Large)) ∧ 0 < count.val) := by
  obtain ⟨r, a, v, e, W, x⟩ := drawnAs_parts h u family ring count unit slot sealed h1
  have f := addNode_facts (h.nodes_only v (Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unit ≠ .Large)))
    ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, sealed, .Drawn r a⟩
  simp only [e]
  refine ⟨W.trans f.1, f.2.2.2, f.2.1, rfl, rfl, rfl, ⟨r, a, by rw [f.2.2.2, f.2.2.1], x.2.2.2.1⟩,
    ⟨r, a, by rw [f.2.2.2, f.2.2.1], x.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1⟩, ?_⟩
  rw [refused_addNode, refused_need, and_assoc]
omit g in
theorem drawn_facts (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool)
    (h1 : n + room ring count.val < 2 ^ 32 - 2 ^ 20) : let a := Build.drawn u family ring count sealed c
    Wider c.plan a.2.plan ∧ a.1.val = c.plan.nodes.val.length ∧ a.2.plan.nodes.val.length = c.plan.nodes.val.length + 1 ∧
    a.2.plan.steps = c.plan.steps ∧ a.2.plan.publics = c.plan.publics ∧ a.2.slot = c.slot ∧ From a.2.plan a.1.val u ∧
    (∃ r i, node a.2.plan a.1.val = ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, sealed, .Drawn r i⟩ ∧
      (region a.2.plan r.val).unit = unitOf ring) ∧
    (a.2.refused = false ↔ c.refused = false ∧ (Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unitOf ring ≠ .Large)) ∧ 0 < count.val) :=
  let ⟨a, b, d, e, f, i, j, ⟨r, k, l⟩, m⟩ := drawnAs_facts h u family ring count (unitOf ring) (slotOf c ring) sealed h1
  ⟨a, b, d, e, f, i, j, ⟨r, k, l.1, l.2.2.1⟩, m⟩
theorem Core.drawnAs (u : Use) (family : Family) {ring : Ring} {count : Usize} {unit : program.Unit} {slot : Usize} (sealed : Bool)
    (hr : RingOk ring) (hu : FitsUnit ring unit) (hs : slot.val < c.plan.terms.slots.val) (he : slotOf c ring = slot ∨ ring = .P)
    (h1 : n + room ring count.val + count.val < 2 ^ 32 - 2 ^ 20) (ok : (drawnAs u family ring count unit slot sealed c).2.refused = false) :
    Core (drawnAs u family ring count unit slot sealed c).2 := by
  obtain ⟨r, a, v, e, W, x1, x2, x3, x4, x5, x6, x7, x8, x9, -⟩ := drawnAs_parts h u family ring count unit slot sealed (by omega)
  set y : Node := ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, sealed, .Drawn r a⟩ with hy
  have f := addNode_facts (h.nodes_only v (Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unit ≠ .Large))) y
  rw [e] at ok ⊢
  rw [refused_addNode, refused_need] at ok
  have V := W.trans f.1
  refine g.grow h V (fun w a b => ?_) (fun p a b => absurd b (not_lt.2 a)) fun p a b => ?_
  · obtain rfl : w = c.plan.nodes.val.length := le_antisymm (Nat.lt_succ_iff.1 (b.trans_eq f.2.1)) a
    have ey := f.2.2.1
    change node _ c.plan.nodes.val.length = y at ey
    refine ⟨?_, fun G i o => ?_, fun o => (by rw [ey] at o; cases o), fun _ _ o => by rw [ey] at o; cases o⟩
    · unfold NodeOk
      simp only [ey]
      refine ⟨hr.up, ok.2, by unfold cap; show count.val < _; omega, h.slotOf_lt ring, x1, ?_, rfl, he.imp (·.trans x7.symm) id, x6.symm ▸ hu⟩
      rw [room_eq (x := y) hr]; exact x8.ge
    · rw [ey] at o
      obtain ⟨rfl, rfl⟩ := Op.Drawn.inj o
      refine ⟨fun j hj => ?_, fun w hw b o' => ?_⟩
      · unfold Knows; rw [ey]
        exact (knows_owned h.terms ok.1.2.1 hj).trans (congrArg (Owned · j) x5).symm.to_iff
      · rw [V.pieces hw]
        rw [(V.fields hw).2.2.2.2.2.1] at o'
        have := (g.nodes w hw).2.2.2.2
        simp only [o'] at this
        rw [x9 this.1]; exact this.2.1
  · obtain rfl : p = r.val := by have := x3 (a.trans_lt b); change p < v.val.length at b; omega
    refine ⟨?_, fun p V e => ?_⟩
    · exact (congrArg (·.val < c.plan.terms.slots.val) x7).mpr hs
    · obtain rfl : family = .Known p V := x5.symm.trans e
      exact ok.1.2.1.1
theorem Core.drawn (u : Use) (family : Family) {ring : Ring} {count : Usize} (sealed : Bool) (hr : RingOk ring)
    (h1 : n + room ring count.val + count.val < 2 ^ 32 - 2 ^ 20) (ok : (drawn u family ring count sealed c).2.refused = false) :
    Core (drawn u family ring count sealed c).2 := g.drawnAs h u family sealed hr (fits_unitOf hr) (h.slotOf_lt ring) (.inl rfl) h1 ok
omit g in
theorem apartAs_facts (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool)
    (h1 : n + room ring count.val < 2 ^ 32 - 2 ^ 20) :
    let a := Build.apartAs u ring count slot copy unit sealed c; let r := c.plan.regions.val.length
    Wider c.plan a.2.plan ∧ a.1.val = c.plan.nodes.val.length ∧ a.2.plan.nodes.val.length = c.plan.nodes.val.length + 1 ∧
    a.2.plan.regions.val.length = r + 1 ∧ (word r).val = r ∧
    node a.2.plan a.1.val = ⟨ring, count, 0#usize, 0#u32, false, slot, sealed, .Drawn (word r) 0#usize⟩ ∧
    region a.2.plan r = ⟨u, .All, unit, slot, 0#u32, (0#usize, 0#usize), copy, true, word (room ring count.val), 0#usize⟩ ∧
    (a.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  have hl := h.regions_le; have hs := h.small; have := h.lengths.1
  set G : Region := ⟨u, .All, unit, slot, 0#u32, (0#usize, 0#usize), copy, true, word (room ring count.val), 0#usize⟩
  have e : (snoc c.plan.regions G).val = _ := snoc_val G (by omega)
  have f := addNode_facts (c := { c with plan.regions := snoc c.plan.regions G }) (by show c.plan.nodes.val.length + 1 < _; omega)
    ⟨ring, count, 0#usize, 0#u32, false, slot, sealed, .Drawn (word c.plan.regions.val.length) 0#usize⟩
  have W : Wider c.plan { c.plan with regions := snoc c.plan.regions G } :=
    ⟨rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, List.prefix_rfl, by rw [e]; simp, fun i hi => by
      have : region { c.plan with regions := snoc c.plan.regions G } i = region c.plan i := prefix_get (e ▸ List.prefix_append ..) hi
      rw [this]; exact ⟨rfl, le_rfl⟩⟩
  refine ⟨W.trans f.1, f.2.2.2, f.2.1, ?_, word_val (by omega),
    by rw [show (Build.apartAs u ring count slot copy unit sealed c).1.val = _ from f.2.2.2]; exact f.2.2.1, ?_, refused_addNode⟩
  · show (snoc c.plan.regions G).val.length = _; rw [e]; simp
  · show (snoc c.plan.regions G).val[_]! = _; rw [e, get_snoc]
omit g in
theorem apart_facts (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize)
    (h1 : n + room ring count.val < 2 ^ 32 - 2 ^ 20) : let a := Build.apart u ring count slot copy c; let r := c.plan.regions.val.length
    Wider c.plan a.2.plan ∧ a.1.val = c.plan.nodes.val.length ∧ a.2.plan.nodes.val.length = c.plan.nodes.val.length + 1 ∧
    a.2.plan.regions.val.length = r + 1 ∧ (word r).val = r ∧
    node a.2.plan a.1.val = ⟨ring, count, 0#usize, 0#u32, false, slot, false, .Drawn (word r) 0#usize⟩ ∧
    region a.2.plan r = ⟨u, .All, unitOf ring, slot, 0#u32, (0#usize, 0#usize), copy, true, word (room ring count.val), 0#usize⟩ ∧
    (a.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := apartAs_facts h u ring count slot copy _ false h1
theorem Core.apartAs (u : Use) {ring : Ring} {count slot : Usize} (copy : Option Usize) {unit : program.Unit} (sealed : Bool) (hr : RingOk ring)
    (hu : FitsUnit ring unit) (h1 : n + room ring count.val + count.val < 2 ^ 32 - 2 ^ 20) (hs : slot.val < c.plan.terms.slots.val)
    (ok : (apartAs u ring count slot copy unit sealed c).2.refused = false) : Core (apartAs u ring count slot copy unit sealed c).2 := by
  obtain ⟨V, x1, x2, x3, x4, x5, x6, x7⟩ := apartAs_facts h u ring count slot copy unit sealed (by omega)
  rw [x1] at x5
  refine g.grow h V (fun w a b => ?_) (fun p a b => absurd b (not_lt.2 a)) fun p a b => ?_
  · obtain rfl : w = c.plan.nodes.val.length := by omega
    refine ⟨?_, fun G i o => ?_, fun o => (by rw [x5] at o; cases o), fun _ _ o => by rw [x5] at o; cases o⟩
    · unfold NodeOk
      simp only [x5, x4, x6]
      refine ⟨hr.up, (x7.1 ok).2, by unfold cap; omega, hs, by omega, ?_, rfl, .inl trivial, hu⟩
      rw [room_eq hr, word_val (by omega)]; simp
    · rw [x5] at o
      obtain ⟨rfl, rfl⟩ := Op.Drawn.inj o
      refine ⟨fun j _ => ?_, fun w hw b o' => ?_⟩
      · unfold Knows; rw [x5, x4, x6]; simp [Owned]
      · rw [(V.fields hw).2.2.2.2.2.1] at o'
        have := (g.nodes w hw).2.2.2.2
        simp only [o'] at this
        omega
  · obtain rfl : p = c.plan.regions.val.length := by omega
    rw [x6]; exact ⟨hs, fun p V e => by cases e⟩
theorem Core.apart (u : Use) {ring : Ring} {count slot : Usize} (copy : Option Usize) (hr : RingOk ring)
    (h1 : n + room ring count.val + count.val < 2 ^ 32 - 2 ^ 20) (hs : slot.val < c.plan.terms.slots.val)
    (ok : (apart u ring count slot copy c).2.refused = false) : Core (apart u ring count slot copy c).2 :=
  g.apartAs h u copy false hr (fits_unitOf hr) h1 hs ok
/-- The second forms of a drawn wire w, where no earlier second form of its region reaches past the start of w. -/
theorem Core.second' {w : Wire} (hw : w.val < c.plan.nodes.val.length) {r a : Usize} (e : (node c.plan w.val).op = .Drawn r a) {ring : Ring}
    (hr : RingOk ring) (sealed : Bool) (hp : room ring (node c.plan w.val).count.val = pieces (node c.plan w.val))
    (hc : (region c.plan r.val).copy = none) (hu : SecondUnit ring (region c.plan r.val).unit)
    (ho : (region c.plan r.val).unit ≠ .Small → ∀ v < c.plan.nodes.val.length, ∀ b, (node c.plan v).op = .Second r b →
      b.val + pieces (node c.plan v) ≤ a.val) : Core (Build.second w ring sealed c).2 := by
  have x := g.nodes _ hw
  have y := x.2.2.2.2
  simp only [e] at y
  rw [second_eq c e]
  refine g.addNode h _ nofun nofun ?_ fun G i o => by obtain ⟨rfl, rfl⟩ := Op.Second.inj o; exact ho
  unfold NodeOk
  simp only [(node_addNode h _).2.1]
  exact ⟨hr.up, x.2.1, x.2.2.1, h.slotOf_lt _, y.1, by rw [room_eq hr]; exact hp ▸ y.2.1, rfl, rfl, hc, hu⟩
omit g in
/-- The wires, the reply and the place that masked adds. -/
theorem masked_facts (s : Step) (family : Family) (known : U32) (hr : RingOk s.ring)
    (h1 : n + room s.ring s.count.val + s.count.val + 4 < 2 ^ 32 - 2 ^ 20) (h2 : s.round.val + 4 < 2 ^ 32 - 2 ^ 20) :
    let a := Build.masked s family known c; let k := c.plan.nodes.val.length
    ∃ m u : Usize, Wider (Build.drawn .Mask family s.ring s.count false c).2.plan a.2.plan ∧ Wider c.plan a.2.plan ∧ m.val = k ∧ a.1.val = k + 1 ∧
      a.2.plan.nodes.val.length = k + 2 ∧ a.2.plan.regions = (Build.drawn .Mask family s.ring s.count false c).2.plan.regions ∧
      a.2.plan.steps.val = c.plan.steps.val ++ [{ s with mask := some m, «public» := some u, out := some a.1 }] ∧
      u.val = c.plan.publics.val.length ∧ a.2.plan.publics.val.length = u.val + 1 ∧ shown a.2.plan u.val = ⟨s.ring, s.count, s.round, false⟩ ∧
      (∃ r i, node a.2.plan k = ⟨s.ring, s.count, 0#usize, knows c family, false, slotOf c s.ring, false, .Drawn r i⟩ ∧
        (region a.2.plan r.val).unit = unitOf s.ring) ∧ From a.2.plan k .Mask ∧
      node a.2.plan (k + 1) = ⟨s.ring, s.count, s.round, known, false, slotOf c s.ring, false, .Shown⟩ ∧
      (a.2.refused = false ↔ c.refused = false ∧ (Admits c family ∧ (family = .All ∨ ¬ Binary s.ring ∧ unitOf s.ring ≠ .Large)) ∧ 0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧
        Within s.senders c.plan.parties.preparers) := by
  obtain ⟨V1, x1, x2, x3, x4, x5, x6, ⟨r, i, x7, x7'⟩, x8⟩ := drawn_facts h .Mask family s.ring s.count false (by omega)
  set m := max (n + room s.ring s.count.val + s.count.val + 1) s.round.val with hm
  have s1 := h.drawn (m := m) (count := s.count) (by omega) .Mask family false hr (by omega) (by omega)
  set c1 := Build.drawn .Mask family s.ring s.count false c
  have s2 := s1.addShown (m := m + 1) (by omega) false le_rfl ⟨hr, by omega, by omega⟩ (ring := s.ring) (count := s.count) (ready := s.round)
  have y := shown_addShown s1 s.ring s.count s.round false
  have V2 := wider_addShown s1 s.ring s.count s.round false
  set c2 := Build.addShown s.ring s.count s.round false c1.2
  set o : Node := ⟨s.ring, s.count, s.round, known, false, slotOf c2.2 s.ring, false, .Shown⟩
  have z := node_addNode s2 o
  have V3 := wider_addNode s2 o
  have s3 := s2.addNode (m := m + 2) (by omega) o le_rfl ⟨hr, by show s.count.val ≤ _; omega, by show s.round.val ≤ _; omega, s2.slotOf_lt _, trivial⟩
  set c3 := Build.addNode o c2.2
  set t : Step := { s with mask := some c1.1, «public» := some c2.1, out := some c3.1 }
  have V4 := wider_addStep s3 t
  have e : Build.masked s family known c = (c3.1, (Build.addStep t c3.2).2) := rfl
  have n2 : c2.2.plan.nodes.val.length = c.plan.nodes.val.length + 1 := x2
  have so : slotOf c2.2 s.ring = slotOf c s.ring := by unfold slotOf; rw [show c2.2.slot = c.slot from x5]
  simp only [e]
  refine ⟨c1.1, c2.1, (V2.trans V3).trans V4, ((V1.trans V2).trans V3).trans V4, x1, by rw [z.2.2, n2], ?_, rfl, ?_, by rw [y.2.2, x4], ?_, y.2.1,
    ⟨r, i, ?_, x7'⟩, ?_, ?_, ?_⟩
  · show c3.2.plan.nodes.val.length = _; rw [z.1, n2]
  · rw [steps_addStep s3, show c3.2.plan.steps = c.plan.steps from x3]
  · show c2.2.plan.publics.val.length = _; rw [y.1, y.2.2]
  · show node c3.2.plan _ = _
    have : node c3.2.plan c.plan.nodes.val.length = node c2.2.plan c.plan.nodes.val.length :=
      prefix_get (by rw [show c3.2.plan.nodes.val = _ from snoc_val o (by have := s2.lengths.1; have := s2.small; omega)]; exact List.prefix_append ..) (by omega)
    rw [this, ← x1]; exact x7
  · obtain ⟨G, b, q1, q2⟩ := x6
    refine ⟨G, b, ?_, q2⟩
    rw [← x1, ((V2.trans V3).trans V4 |>.fields (by omega)).2.2.2.2.2.1]; exact q1
  · show node c3.2.plan _ = _
    rw [← n2, z.2.1, ← so]
  · have r3 : c3.2.refused = false ↔ c1.2.refused = false ∧ 0 < s.count.val := refused_addNode
    have r4 : (Build.addStep t c3.2).2.refused = false ↔ c3.2.refused = false ∧ (0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧
      Within s.senders c3.2.plan.parties.preparers) := refused_need
    rw [r4, r3, x8, ((V1.trans V2).trans V3).parties]
    exact ⟨fun ⟨⟨⟨a, b, _⟩, _⟩, d⟩ => ⟨a, b, d⟩, fun ⟨a, b, d⟩ => ⟨⟨⟨a, b, d.2.1⟩, d.2.1⟩, d⟩⟩
theorem Core.masked (s : Step) (family : Family) (known : U32) (hr : RingOk s.ring)
    (h1 : n + room s.ring s.count.val + s.count.val + 4 < 2 ^ 32 - 2 ^ 20) (h2 : s.round.val + 4 < 2 ^ 32 - 2 ^ 20)
    (ok : (masked s family known c).2.refused = false) (hk : ∀ j, known.val.testBit j → ∃ i, s.kind = .Input i ∧ i.val = j)
    (hs : Fits (masked s family known c).2.plan c.plan.steps.val.length) : Core (masked s family known c).2 := by
  obtain ⟨m, u, V, W, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := masked_facts h s family known hr h1 h2
  obtain ⟨-, y1, y2, y3, -, -, -, -, y8⟩ := drawn_facts h .Mask family s.ring s.count false (by omega)
  have k := x12.1 ok
  have g1 := g.drawn h .Mask family false hr (by omega) (y8.2 ⟨k.1, k.2.1, k.2.2.2.1⟩)
  have s1 := h.drawn (m := n + room s.ring s.count.val + s.count.val + 1) (count := s.count) (by omega) .Mask family false hr (by omega) (by omega)
  have st : step (Build.masked s family known c).2.plan c.plan.steps.val.length =
      { s with mask := some m, «public» := some u, out := some (Build.masked s family known c).1 } := by unfold step; rw [x5, get_snoc]
  refine g1.grow s1 V (fun w a b => ?_) (fun p a b => ?_) fun p a b => absurd b (by rw [x4]; exact not_lt.2 a)
  · obtain rfl : w = c.plan.nodes.val.length + 1 := by omega
    refine ⟨?_, fun G i o => (by rw [x11] at o; cases o), fun _ => ⟨_, by rw [x5]; exact List.mem_append_right _ (List.mem_singleton_self _), ?_, fun j _ e => ?_⟩,
      fun _ _ o => by rw [x11] at o; cases o⟩
    · unfold NodeOk
      simp only [x11]
      exact ⟨hr.up, k.2.2.2.1, by unfold cap; omega, W.terms ▸ h.slotOf_lt _, trivial⟩
    · exact congrArg some x2
    · unfold Knows at e; rw [x11] at e; exact hk j e
  · rw [y3] at a
    obtain rfl : p = c.plan.steps.val.length := by rw [x5] at b; simp at b; omega
    refine ⟨hs, fun a ha => ?_⟩
    rw [st] at ha
    obtain rfl : m = a := Option.some.inj ha
    refine ⟨.inl (x1 ▸ x10), fun p' hp' e => ?_⟩
    by_contra o
    have o' : p' < c.plan.steps.val.length := by rw [x5] at hp'; simp at hp'; omega
    rw [W.step o'] at e
    have := (h.steps _ (get_mem o')).2.2.2.2 m e
    omega
end

end Refine.SeedEngine.Batch.Build
