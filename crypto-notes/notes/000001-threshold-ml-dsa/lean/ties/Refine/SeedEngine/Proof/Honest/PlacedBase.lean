import Refine.SeedEngine.Statement.PlacedBuilt
import Refine.SeedEngine.Proof.Program.Good
/-! # What the builder keeps on slots and fresh names -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c c' c'' : Program} {k : ℕ}

/-- The number of wires. -/
abbrev wires (c : Program) : ℕ := c.plan.nodes.val.length
def wiresOf (s : Step) : List ℕ := (s.mask.toList ++ s.out.toList).map (·.val)
def toldOf (s : Step) : List ℕ := (s.public.toList ++ s.voids.toList).map (·.val)
def lineWires (L : Line) : List ℕ := formWires L.form ++ L.wire.toList.map (·.val)
/-- The rules on a wire x of a plan. -/
def Rule (P : Plan) (x : Node) : Prop := (∀ a ∈ operands x.op, a < P.nodes.val.length ∧ (node P a).slot = x.slot) ∧
  (∀ U, x.op = .OfSet U → (members U.val).card ≤ P.terms.f.val) ∧ (x.known.val ≠ 0 → x.ring = .Residue → x.slot.val = 0)
def MaskRule (P : Plan) (s : Step) : Prop := ∀ a ∈ s.mask, (∀ o ∈ s.out, (node P o.val).slot = (node P a.val).slot) ∧
  (s.form = none → s.kind = .Kept → (node P a.val).slot.val = 0 ∧ s.slot.val = 0)
def BlindRule (P : Plan) (f : Folds) : Prop := ∀ s < 1 + f.further.val.length,
  (nats (f.blinds :: f.further.val))[s]! < P.nodes.val.length ∧ (node P (nats (f.blinds :: f.further.val))[s]!).slot.val = s
structure Put (P : Plan) : Prop where
  wires : (P.steps.val.flatMap wiresOf).Nodup ∧ ∀ w ∈ P.steps.val.flatMap wiresOf, w < P.nodes.val.length
  told : (P.steps.val.flatMap toldOf).Nodup ∧ ∀ w ∈ P.steps.val.flatMap toldOf, w < P.publics.val.length
  sums : ∀ w < P.nodes.val.length, Rule P (node P w)
  masks : ∀ s ∈ P.steps.val, MaskRule P s
  lines : ∀ L ∈ P.lines.val, ∀ s ∈ L.slot, ∀ w ∈ lineWires L, w < P.nodes.val.length ∧ (node P w).slot = s ∧ ¬ Spread P w
  spread : ∀ w, Spread P w → w < P.nodes.val.length ∧ (node P w).op = .Given
  ties : ∀ t ∈ P.ties.val, ∀ w ∈ t.val, w.val < P.nodes.val.length ∧ (node P w.val).slot.val = 0
  blinds : ∀ f ∈ P.folds.val, BlindRule P f

/-- New wires, or new marks of outputs, keep the rules. -/
theorem Put.nodes {P Q : Plan} (h : Put P) (e1 : Q.terms = P.terms) (e2 : Q.steps = P.steps) (e3 : P.publics.val.length ≤ Q.publics.val.length)
    (e4 : Q.lines = P.lines) (e5 : Q.ties = P.ties) (e6 : Q.folds = P.folds) (le : P.nodes.val.length ≤ Q.nodes.val.length)
    (old : ∀ w < P.nodes.val.length, node Q w = { node P w with output := (node Q w).output })
    (new : ∀ w, P.nodes.val.length ≤ w → w < Q.nodes.val.length → Rule Q (node Q w)) : Put Q := by
  have sl : ∀ w < P.nodes.val.length, (node Q w).slot = (node P w).slot := fun w hw => by rw [old w hw]
  have sp : ∀ w, Spread Q w ↔ Spread P w := fun w => by rw [Spread, e4]; rfl
  refine ⟨e2 ▸ ⟨h.wires.1, fun w hw => (h.wires.2 w hw).trans_le le⟩, e2 ▸ ⟨h.told.1, fun w hw => (h.told.2 w hw).trans_le e3⟩, fun w hw => ?_,
    fun s hs a ha => ?_, fun L hL s hs w hw => ?_, fun w hw => ?_, fun t ht w hw => ?_, fun f hf s hs => ?_⟩
  · by_cases o : w < P.nodes.val.length
    · obtain ⟨a, b, d⟩ := h.sums w o
      rw [old w o]
      exact ⟨fun x hx => ⟨(a x hx).1.trans_le le, (sl x (a x hx).1).trans (a x hx).2⟩, e1 ▸ b, d⟩
    · exact new w (not_lt.1 o) hw
  · rw [e2] at hs
    have lt : ∀ w ∈ wiresOf s, w < P.nodes.val.length := fun w hw => h.wires.2 w (List.mem_flatMap.2 ⟨s, hs, hw⟩)
    have la := lt a.val (by simp [wiresOf, Option.mem_def.1 ha])
    rw [sl _ la]
    exact ⟨fun o ho => by rw [sl _ (lt o.val (by simp [wiresOf, Option.mem_def.1 ho]))]; exact (h.masks s hs a ha).1 o ho, (h.masks s hs a ha).2⟩
  · obtain ⟨a, b, d⟩ := h.lines L (e4 ▸ hL) s hs w hw
    exact ⟨a.trans_le le, (sl w a).trans b, (sp w).not.2 d⟩
  · obtain ⟨a, b⟩ := h.spread w ((sp w).1 hw)
    exact ⟨a.trans_le le, by rw [old w a]; exact b⟩
  · obtain ⟨a, b⟩ := h.ties t (e5 ▸ ht) w hw
    exact ⟨a.trans_le le, by rw [sl _ a]; exact b⟩
  · obtain ⟨a, b⟩ := h.blinds f (e6 ▸ hf) s hs
    exact ⟨a.trans_le le, by rw [sl _ a]; exact b⟩

/-- Room for k more items in each list. -/
def Room (c : Program) (k : ℕ) : Prop := wires c + k < 2 ^ 32 ∧ c.plan.steps.val.length + k < 2 ^ 32 ∧ c.plan.publics.val.length + k < 2 ^ 32 ∧
  c.plan.lines.val.length + k < 2 ^ 32 ∧ c.plan.ties.val.length + k < 2 ^ 32 ∧ c.plan.folds.val.length + k < 2 ^ 32
theorem Room.mono (h : Room c k) {j : ℕ} (hj : j ≤ k) : Room c j := by unfold Room at *; omega
/-- c' follows c and has room for k items. -/
structure After (c c' : Program) (k : ℕ) : Prop where
  room : Room c' k
  le : wires c ≤ wires c'
  old : ∀ w < wires c, node c'.plan w = node c.plan w
  slot : c'.slot = c.slot
  fixed : c'.plan.terms = c.plan.terms
  ok : c'.refused = false → c.refused = false
  put : c'.refused = false → Put c.plan → Put c'.plan
theorem After.refl (h : Room c k) : After c c k := ⟨h, le_rfl, fun _ _ => rfl, rfl, rfl, id, fun _ => id⟩
theorem After.trans {j} (h : After c c' j) (h' : After c' c'' k) : After c c'' k :=
  ⟨h'.room, h.le.trans h'.le, fun w hw => (h'.old w (hw.trans_le h.le)).trans (h.old w hw), h'.slot.trans h.slot, h'.fixed.trans h.fixed,
    fun o => h.ok (h'.ok o), fun o p => h'.put o (h.put (h'.ok o) p)⟩
theorem After.mono (h : After c c' k) {j : ℕ} (hj : j ≤ k) : After c c' j := ⟨h.room.mono hj, h.le, h.old, h.slot, h.fixed, h.ok, h.put⟩
theorem After.need (h : Room c k) (p : Prop) : After c (need c p) k :=
  ⟨h, le_rfl, fun _ _ => rfl, rfl, rfl, fun o => (refused_need.1 o).1, fun _ => id⟩

/-- One more wire. -/
theorem after_wire (h : Room c (k + 1)) (x : Node) (e0 : c'.plan.nodes = snoc c.plan.nodes x) (e1 : c'.plan.terms = c.plan.terms)
    (e2 : c'.plan.steps = c.plan.steps) (e3 : c'.plan.publics = c.plan.publics) (e4 : c'.plan.lines = c.plan.lines) (e5 : c'.plan.ties = c.plan.ties)
    (e6 : c'.plan.folds = c.plan.folds) (e7 : c'.slot = c.slot) (ok : c'.refused = false → c.refused = false ∧ Rule c.plan x) :
    After c c' k ∧ wires c' = wires c + 1 ∧ node c'.plan (wires c) = x ∧ (word (wires c)).val = wires c := by
  have e : c'.plan.nodes.val = c.plan.nodes.val ++ [x] := e0 ▸ snoc_val x (by have := h.1; unfold wires at this; omega)
  have l : wires c' = wires c + 1 := by unfold wires; rw [e]; simp
  have new : node c'.plan (wires c) = x := by unfold node; rw [e, get_snoc]
  have old : ∀ w < wires c, node c'.plan w = node c.plan w := fun w hw => by
    unfold node; rw [e]; exact prefix_get (List.prefix_append ..) hw
  refine ⟨⟨?_, by omega, old, e7, e1, fun o => (ok o).1, fun o p => ?_⟩, l, new, word_val (by have := h.1; omega)⟩
  · unfold Room at *
    rw [e2, e3, e4, e5, e6]; omega
  · refine p.nodes e1 e2 (e3 ▸ le_rfl) e4 e5 e6 (by change wires c ≤ wires _; omega) (fun w hw => by rw [old w hw]) fun w h1 h2 => ?_
    obtain rfl : w = wires c := by change wires c ≤ w at h1; change w < wires _ at h2; omega
    obtain ⟨a, b, d⟩ := (ok o).2
    rw [new]
    exact ⟨fun y hy => ⟨by have := (a y hy).1; change y < wires _; change y < wires c at this; omega, by rw [old y (a y hy).1]; exact (a y hy).2⟩,
      e1 ▸ b, d⟩
theorem slot_rule {ring : Ring} (e : ring = .Residue) : (slotOf c ring).val = 0 := by rw [e, slotOf_residue]; rfl
theorem after_drawn (h : Room c (k + 1)) (u y ring count z) : let a := drawn u y ring count z c
    After c a.2 k ∧ wires a.2 = wires c + 1 ∧ (node a.2.plan (wires c)).slot = slotOf c ring ∧ a.1.val = wires c := by
  obtain ⟨a, b, d, e⟩ := after_wire (c' := (drawn u y ring count z c).2) h _ (drawn_nodes ..) rfl rfl rfl rfl rfl rfl rfl fun o =>
    ⟨((drawn_refused ..).1 o).1, nofun, nofun, fun _ => slot_rule⟩
  exact ⟨a, b, by rw [d]; rfl, e⟩
theorem after_drawnAs (h : Room c (k + 1)) (u y ring count unit slot z) : After c (drawnAs u y ring count unit slot z c).2 k :=
  (after_wire (c' := (drawnAs u y ring count unit slot z c).2) h _ (drawnAs_nodes ..) rfl rfl rfl rfl rfl rfl rfl fun o =>
    ⟨((drawnAs_refused ..).1 o).1, nofun, nofun, fun _ => slot_rule⟩).1
theorem after_apartAs (h : Room c (k + 1)) (u ring count slot copy unit z) : After c (apartAs u ring count slot copy unit z c).2 k :=
  (after_wire (c' := (apartAs u ring count slot copy unit z c).2) h _ (apartAs_nodes ..) rfl rfl rfl rfl rfl rfl rfl fun o =>
    ⟨((apartAs_refused ..).1 o).1, nofun, nofun, fun z => absurd rfl z⟩).1
theorem after_second (h : Room c (k + 1)) (w ring z) : After c (second w ring z c).2 k := by
  unfold second; split
  · rename_i r a _
    exact (after_wire (c' := (addNode ⟨ring, (wire c w).count, 0#usize, 0#u32, false, slotOf c ring, z, .Second r a⟩ c).2) h _ rfl rfl rfl rfl rfl rfl rfl rfl fun o =>
      ⟨(refused_addNode.1 o).1, nofun, nofun, fun z => absurd rfl z⟩).1
  · exact .refl (h.mono (by omega))
theorem after_source (h : Room c (k + 1)) (y ring count) : let a := source y ring count c
    After c a.2 k ∧ wires a.2 = wires c + 1 ∧ (node a.2.plan (wires c)).slot = slotOf c ring ∧ a.1.val = wires c :=
  let n := After.need h (¬ Inner ring)
  let a := after_drawn n.room .Source y ring count false
  ⟨n.trans a.1, a.2⟩
theorem after_apart (h : Room c (k + 1)) (u ring count slot copy) : let a := apart u ring count slot copy c
    After c a.2 k ∧ wires a.2 = wires c + 1 ∧ (node a.2.plan (wires c)).slot = slot ∧ a.1.val = wires c := by
  obtain ⟨a, b, d, e⟩ := after_wire (c' := (apart u ring count slot copy c).2) h _ (apart_nodes ..) rfl rfl rfl rfl rfl rfl rfl fun o =>
    ⟨((apart_refused ..).1 o).1, nofun, nofun, fun z => absurd rfl z⟩
  exact ⟨a, b, by rw [d]; rfl, e⟩
theorem after_new (h : Room c (k + 1)) (ring count ready known op) (p : Prop)
    (r : p → (∀ a ∈ operands op, a < wires c ∧ (node c.plan a).slot = slotOf c ring) ∧ ∀ U, op = .OfSet U → card U ≤ c.plan.terms.f.val) :
    let a := newNode ring count ready known op (need c p)
    After c a.2 k ∧ wires a.2 = wires c + 1 ∧ (node a.2.plan (wires c)).slot = slotOf c ring ∧ (node a.2.plan (wires c)).op = op ∧
      a.1.val = wires c := by
  obtain ⟨a, b, d, e⟩ := after_wire (c' := (newNode ring count ready known op (need c p)).2) h
    ⟨ring, count, ready, known, false, slotOf c ring, false, op⟩ rfl rfl rfl rfl rfl rfl rfl rfl fun o =>
      let z := refused_need.1 (refused_addNode.1 o).1
      ⟨z.1, (r z.2).1, (r z.2).2, fun _ => slot_rule⟩
  exact ⟨a, b, by rw [d], by rw [d], e⟩
theorem after_given (h : Room c (k + 1)) (ring count ready known) : let a := given ring count ready known c
    After c a.2 k ∧ wires a.2 = wires c + 1 ∧ (node a.2.plan (wires c)).slot = slotOf c ring ∧ (node a.2.plan (wires c)).op = .Given ∧
      a.1.val = wires c := after_new h _ _ _ _ _ _ fun _ => ⟨nofun, nofun⟩
theorem after_shown (h : Room c (k + 1)) (ring count ready b) : let a := addShown ring count ready b c
    After c a.2 k ∧ a.2.plan.publics.val.length = c.plan.publics.val.length + 1 ∧ a.1.val = c.plan.publics.val.length := by
  have e : (addShown ring count ready b c).2.plan.publics.val.length = c.plan.publics.val.length + 1 := by
    rw [addShown_publics, snoc_val _ (by have := h.2.2.1; omega)]; simp
  refine ⟨⟨?_, le_rfl, fun _ _ => rfl, rfl, rfl, id, fun _ p => p.nodes rfl rfl (by omega) rfl rfl rfl le_rfl (fun _ _ => rfl)
    fun _ a b => absurd b (not_lt.2 a)⟩, e, word_val (by have := h.2.2.1; omega)⟩
  unfold Room wires at *
  rw [e]; simp only [addShown_nodes, addShown_steps, addShown_lines, addShown_ties, addShown_folds]; omega
/-- A place whose wires and public vectors are newer than those of the program b with the same places. -/
theorem after_step {b : Program} (hb : After b c (k + 1)) (s : Step) (e : c.plan.steps = b.plan.steps)
    (h1 : (wiresOf s).Nodup ∧ ∀ w ∈ wiresOf s, wires b ≤ w ∧ w < wires c)
    (h2 : (toldOf s).Nodup ∧ ∀ w ∈ toldOf s, b.plan.publics.val.length ≤ w ∧ w < c.plan.publics.val.length)
    (h3 : c.refused = false → MaskRule c.plan s) : After b (addStep s c).2 k := by
  have h := hb.room
  have e' : (addStep s c).2.plan.steps.val = c.plan.steps.val ++ [s] := snoc_val _ (by have := h.2.1; omega)
  refine ⟨?_, hb.le, hb.old, hb.slot, hb.fixed, fun o => hb.ok ((addStep_refused ..).1 o).1, fun o q => ?_⟩
  · unfold Room wires at *
    rw [e']; simp only [addStep_nodes, addStep_publics, addStep_lines, addStep_ties, addStep_folds, List.length_append, List.length_singleton]; omega
  · have o := ((addStep_refused ..).1 o).1
    have p := hb.put o q
    refine ⟨?_, ?_, p.sums, fun t ht => ?_, p.lines, p.spread, p.ties, p.blinds⟩
    · rw [e', List.flatMap_append, List.flatMap_singleton]
      refine ⟨List.nodup_append.2 ⟨p.wires.1, h1.1, fun x hx y hy => ?_⟩, fun w hw => (List.mem_append.1 hw).elim (p.wires.2 w) fun a => (h1.2 w a).2⟩
      have := q.wires.2 x (e ▸ hx); have := (h1.2 y hy).1; unfold wires at this; omega
    · rw [e', List.flatMap_append, List.flatMap_singleton]
      refine ⟨List.nodup_append.2 ⟨p.told.1, h2.1, fun x hx y hy => ?_⟩, fun w hw => (List.mem_append.1 hw).elim (p.told.2 w) fun a => (h2.2 w a).2⟩
      have := q.told.2 x (e ▸ hx); have := (h2.2 y hy).1; omega
    · rw [e'] at ht
      exact (List.mem_append.1 ht).elim (p.masks t) fun a => List.mem_singleton.1 a ▸ h3 o
/-- A line. The wire of a line with no slot is given, and no line reads it yet. -/
theorem after_line {b : Program} (hb : After b c (k + 1)) (ring count f w u slot rule) (h1 : c.refused = false → Put b.plan →
    (∀ s ∈ slot, ∀ x ∈ formWires f ++ w.toList.map (·.val), x < wires c ∧ (node c.plan x).slot = s ∧ ¬ Spread c.plan x) ∧
    (slot = none → ∀ a ∈ f.linear, a.val < wires c ∧ (node c.plan a.val).op = .Given ∧
      ∀ L ∈ c.plan.lines.val, L.slot ≠ none → a.val ∉ lineWires L)) : After b (addLine ring count f w u slot rule c) k := by
  have h := hb.room
  set L : Line := ⟨ring, count, f, w, u, slot, ruled rule, none, vec [], 0#usize⟩
  have e' : (addLine ring count f w u slot rule c).plan.lines.val = c.plan.lines.val ++ [L] := snoc_val _ (by have := h.2.2.2.1; omega)
  have sp : ∀ x, Spread (addLine ring count f w u slot rule c).plan x ↔ Spread c.plan x ∨ slot = none ∧ f.linear.map (·.val) = some x := fun x => by
    simp only [Spread, e', List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, L]
  refine ⟨?_, hb.le, hb.old, hb.slot, hb.fixed, hb.ok, fun o q => ?_⟩
  · unfold Room wires at *
    rw [e']; simp only [addLine_nodes, addLine_publics, addLine_steps, addLine_ties, addLine_folds, List.length_append, List.length_singleton]; omega
  · obtain ⟨a, b⟩ := h1 o q
    have p := hb.put o q
    refine ⟨p.wires, p.told, p.sums, p.masks, fun M hM s hs x hx => ?_, fun x hx => ?_, p.ties, p.blinds⟩
    · rw [e'] at hM
      rw [sp]
      rcases List.mem_append.1 hM with hM | hM
      · obtain ⟨a1, a2, a3⟩ := p.lines M hM s hs x hx
        refine ⟨a1, a2, not_or.2 ⟨a3, fun ⟨z1, z2⟩ => ?_⟩⟩
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 z2
        exact (b z1 y hy).2.2 M hM (by rw [Option.mem_def.1 hs]; nofun) hx
      · obtain rfl := List.mem_singleton.1 hM
        obtain ⟨a1, a2, a3⟩ := a s hs x hx
        exact ⟨a1, a2, not_or.2 ⟨a3, fun z => by have := Option.mem_def.1 hs; simp only [L, z.1] at this; cases this⟩⟩
    · rcases (sp x).1 hx with z | ⟨z1, z2⟩
      · exact p.spread x z
      · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 z2
        exact ⟨(b z1 y hy).1, (b z1 y hy).2.1⟩

/-! ## Places -/
theorem after_told (h : Room c (k + 2)) (s : Step) (e : s.mask = none ∧ s.out = none ∧ s.voids = none) : After c (told s c).2 k := by
  obtain ⟨a, a1, a2⟩ := after_shown (k := k + 1) h s.ring s.count s.round false
  rw [told_eq]
  refine after_step a _ rfl (by simp [wiresOf, e]) ?_ fun _ => by simp [MaskRule, e]
  simp only [toldOf, e, Option.toList, List.append_nil, List.map, List.nodup_singleton, List.mem_singleton, forall_eq, true_and]
  omega
theorem after_masked (h : Room c (k + 4)) (s : Step) (y U) (e : s.voids = none)
    (r : s.form = none → s.kind = .Kept → c.slot.val = 0 ∧ s.slot.val = 0) : let a := masked s y U c
    After c a.2 k ∧ wires a.2 = wires c + 2 ∧ a.1.val = wires c + 1 ∧ (node a.2.plan (wires c + 1)).slot = slotOf c s.ring := by
  obtain ⟨a, a1, a2, a3⟩ := after_drawn (k := k + 3) h .Mask y s.ring s.count false
  rw [masked_eq]
  dsimp only
  have hs : (drawn .Mask y s.ring s.count false c).2.plan.steps = c.plan.steps := rfl
  have hp : (drawn .Mask y s.ring s.count false c).2.plan.publics = c.plan.publics := rfl
  generalize drawn .Mask y s.ring s.count false c = x at *
  obtain ⟨b, b1, b2⟩ := after_shown (k := k + 2) a.room s.ring s.count s.round false
  have b3 : (addShown s.ring s.count s.round false x.2).2.plan.nodes = x.2.plan.nodes := rfl
  have b4 : (addShown s.ring s.count s.round false x.2).2.plan.steps = x.2.plan.steps := rfl
  generalize addShown s.ring s.count s.round false x.2 = u at *
  obtain ⟨d, d1, d2, d3⟩ := after_wire (c' := (addNode ⟨s.ring, s.count, s.round, U, false, slotOf c s.ring, false, .Shown⟩ u.2).2) (k := k + 1)
    b.room _ rfl rfl rfl rfl rfl rfl rfl rfl fun o => ⟨(refused_addNode.1 o).1, nofun, nofun, fun _ => slot_rule⟩
  have w : wires u.2 = wires c + 1 := by unfold wires at *; rw [b3, a1]
  have d4 : (addNode ⟨s.ring, s.count, s.round, U, false, slotOf c s.ring, false, .Shown⟩ u.2).1.val = wires c + 1 := d3.trans w
  have d5 : (addNode ⟨s.ring, s.count, s.round, U, false, slotOf c s.ring, false, .Shown⟩ u.2).2.plan.steps = u.2.plan.steps := rfl
  have d6 : (addNode ⟨s.ring, s.count, s.round, U, false, slotOf c s.ring, false, .Shown⟩ u.2).2.plan.publics = u.2.plan.publics := rfl
  generalize addNode ⟨s.ring, s.count, s.round, U, false, slotOf c s.ring, false, .Shown⟩ u.2 = o at *
  have n1 : (node o.2.plan (wires c)).slot = slotOf c s.ring := by rw [d.old _ (by omega), b.old _ (by omega), a2]
  have n2 : (node o.2.plan (wires c + 1)).slot = slotOf c s.ring := by rw [← w, d2]
  refine ⟨after_step ((a.trans b).trans d) _ (by rw [d5, b4, hs]) ?_ ?_ fun _ => ?_, by change wires o.2 = _; omega, d4, n2⟩
  · simp only [wiresOf, Option.toList, List.cons_append, List.nil_append, List.map, a3, d4]
    refine ⟨by simp, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · simp only [toldOf, e, Option.toList, List.append_nil, List.map, List.nodup_singleton, List.mem_singleton, forall_eq, true_and, d6]
    rw [hp] at b1 b2
    omega
  · rintro _ ⟨⟩
    refine ⟨?_, fun f g => ?_⟩
    · rintro _ ⟨⟩
      rw [a3, d4, n1, n2]
    · rw [a3, n1]
      refine ⟨?_, (r f g).2⟩
      unfold slotOf; split
      · rfl
      · exact (r f g).1
theorem after_opened {b : Program} (hb : After b c (k + 3)) (f U after rule)
    (r : c.refused = false → Put b.plan → ∀ w ∈ formWires f, w < wires c ∧ ¬ Spread c.plan w) : After b (opened f U after rule c).2 k := by
  have a := After.need hb.room (Sendable c .Open f U after)
  have t := after_told (k := k + 1) a.room (sends c .Open f U after) ⟨rfl, rfl, rfl⟩
  refine after_line ((hb.trans a).trans t) _ _ _ _ _ _ _ fun o p => ⟨?_, nofun⟩
  rintro _ ⟨⟩ x hx
  have o := refused_need.1 (t.ok o)
  have hx : x ∈ formWires f := by simpa using hx
  exact ⟨(r o.1 p x hx).1, (o.2.1 x hx).2.2.2.1, (r o.1 p x hx).2⟩

end Refine.SeedEngine.Batch.Build
