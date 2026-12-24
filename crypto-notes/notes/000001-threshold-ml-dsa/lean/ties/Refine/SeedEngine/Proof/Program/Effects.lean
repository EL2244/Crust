import Refine.SeedEngine.Proof.Program.Sound
/-! # What each call returns and adds -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c c' c'' : Program} {n : ℕ}

theorem Extends.refl (c : Program) : Extends c c :=
  ⟨⟨rfl, rfl⟩, ⟨le_rfl, fun _ _ => ⟨rfl, id⟩⟩, fun _ => id, ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl⟩, ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩, id⟩
theorem Extends.trans (h : Extends c c') (h' : Extends c' c'') : Extends c c'' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.lists
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h'.lists
  refine ⟨⟨h'.fixed.1.trans h.fixed.1, h'.fixed.2.trans h.fixed.2⟩, ⟨h.nodes.1.trans h'.nodes.1, fun w hw => ?_⟩,
    fun w hw => h'.has w (h.has w hw), ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6⟩,
    ⟨h.regions.1.trans h'.regions.1, fun r hr => ?_⟩, fun e => h.refused (h'.refused e)⟩
  · obtain ⟨e1, o1⟩ := h.nodes.2 w hw
    obtain ⟨e2, o2⟩ := h'.nodes.2 w (hw.trans_le h.nodes.1)
    refine ⟨?_, fun o => o2 (o1 o)⟩
    generalize node c''.plan w = z at e2 ⊢
    generalize node c'.plan w = y at e1 e2
    cases y; cases z
    simp only [Node.mk.injEq] at e1 e2 ⊢
    simp [e1, e2]
  · obtain ⟨e1, f1⟩ := h.regions.2 r hr
    obtain ⟨e2, f2⟩ := h'.regions.2 r (hr.trans_le h.regions.1)
    exact ⟨e2.trans e1, f2.trans f1⟩
/-- The fields of an earlier wire. -/
theorem Extends.node (h : Extends c c') {w : ℕ} (hw : w < c.plan.nodes.val.length) : let a := node c.plan w; let b := node c'.plan w
    w < c'.plan.nodes.val.length ∧ b.ring = a.ring ∧ b.count = a.count ∧ b.ready = a.ready ∧ b.known = a.known ∧ b.slot = a.slot ∧
    b.sealed = a.sealed ∧ b.op = a.op ∧ (a.output → b.output) := by
  obtain ⟨e, o⟩ := h.nodes.2 w hw
  refine ⟨hw.trans_le h.nodes.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, o⟩ <;> rw [e]
theorem Extends.step (h : Extends c c') {p : ℕ} (hp : p < c.plan.steps.val.length) :
    p < c'.plan.steps.val.length ∧ step c'.plan p = step c.plan p := ⟨hp.trans_le h.lists.1.length_le, getElem!_prefix h.lists.1 hp⟩
theorem Extends.shown (h : Extends c c') {p : ℕ} (hp : p < c.plan.publics.val.length) :
    p < c'.plan.publics.val.length ∧ shown c'.plan p = shown c.plan p := ⟨hp.trans_le h.lists.2.1.length_le, getElem!_prefix h.lists.2.1 hp⟩
theorem Extends.tie (h : Extends c c') {t : ℕ} (ht : t < c.plan.ties.val.length) :
    t < c'.plan.ties.val.length ∧ sides c'.plan t = sides c.plan t :=
  ⟨ht.trans_le h.lists.2.2.2.1.length_le, by rw [sides, sides, getElem!_prefix h.lists.2.2.2.1 ht]⟩
theorem Extends.factor (h : Extends c c') {t : ℕ} (ht : t < c.plan.factors.val.length) :
    t < c'.plan.factors.val.length ∧ c'.plan.factors.val[t]! = c.plan.factors.val[t]! :=
  ⟨ht.trans_le h.lists.2.2.2.2.2.length_le, getElem!_prefix h.lists.2.2.2.2.2 ht⟩
/-- Lists that only grow, where each new place that uses up a mask takes a new one. -/
theorem Extends.of_start (h1 : c'.plan.terms = c.plan.terms) (h2 : c'.plan.parties = c.plan.parties)
    (hn : c.plan.nodes.val <+: c'.plan.nodes.val) (hs : ∃ l, c'.plan.steps.val = c.plan.steps.val ++ l ∧
      ∀ s ∈ l, s.out.isSome → ∀ a ∈ s.mask, c.plan.nodes.val.length ≤ a.val)
    (hp : c.plan.publics.val <+: c'.plan.publics.val) (hl : c.plan.lines.val <+: c'.plan.lines.val)
    (ht : c.plan.ties.val <+: c'.plan.ties.val) (hu : c.plan.numbers.val <+: c'.plan.numbers.val)
    (hf : c.plan.factors.val <+: c'.plan.factors.val) (hr : c.plan.regions.val.length ≤ c'.plan.regions.val.length ∧
      ∀ r < c.plan.regions.val.length,
        (region c'.plan r).stream = (region c.plan r).stream ∧ (region c'.plan r).family = (region c.plan r).family)
    (hx : c'.refused = false → c.refused = false) : Extends c c' := by
  obtain ⟨l, e, hs⟩ := hs
  refine ⟨⟨h1, h2⟩, ⟨hn.length_le, fun w hw => ?_⟩, fun w hw => ⟨hw.1.trans_le hn.length_le, fun s m o => ?_⟩,
    ⟨⟨l, e.symm⟩, hp, hl, ht, hu, hf⟩, hr, hx⟩
  · rw [show Batch.node c'.plan w = Batch.node c.plan w from getElem!_prefix hn hw]; exact ⟨rfl, id⟩
  · rw [e] at m
    rcases List.mem_append.1 m with m | m
    · exact hw.2 s m o
    · intro q
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 q
      exact absurd hw.1 (Nat.not_lt.2 (hs s m o a ha))
theorem Sound.regions_grownAs (h : Sound c n) (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) (k : ℕ)
    (e : c'.plan.regions = vec (grownAs c u family unit slot k)) : c.plan.regions.val.length ≤ c'.plan.regions.val.length ∧
    ∀ r < c.plan.regions.val.length,
      (region c'.plan r).stream = (region c.plan r).stream ∧ (region c'.plan r).family = (region c.plan r).family := by
  refine ⟨by rw [e, h.grownAs_val, grownAs_length]; omega, fun r hr => ?_⟩
  rw [show region c'.plan r = (grownAs c u family unit slot k)[r]! by rw [region, e, h.grownAs_val]]
  by_cases a : r = spotAs c u family unit slot
  · rw [a, grownAs_spot, beforeAs_old c _ _ _ _ (a ▸ hr)]; exact ⟨rfl, rfl⟩
  · rw [grownAs_other c _ _ _ _ _ hr a]; exact ⟨rfl, rfl⟩
theorem Sound.regions_grown (h : Sound c n) (u : Use) (family : Family) (ring : Ring) (count : Usize)
    (e : c'.plan.regions = vec (grown c u family ring count)) : c.plan.regions.val.length ≤ c'.plan.regions.val.length ∧
    ∀ r < c.plan.regions.val.length,
      (region c'.plan r).stream = (region c.plan r).stream ∧ (region c'.plan r).family = (region c.plan r).family := h.regions_grownAs _ _ _ _ _ e

/-! ## The parts of calls -/
section
variable (h : Sound c n)
include h
omit h in
theorem extends_need' (p : Prop) : Extends c (need c p) :=
  .of_start rfl rfl List.prefix_rfl ⟨[], (List.append_nil _).symm, by simp⟩ List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩ fun e => ((need_refused c p).1 e).1
theorem extends_need (p : Prop) : Extends c (need c p) := let _ := h; extends_need' p
theorem extends_addNode (x : Node) : Extends c (addNode x c).2 :=
  .of_start rfl rfl (by simp [h.snoc_nodes]) ⟨[], (List.append_nil _).symm, by simp⟩ List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩ fun e => ((addNode_refused c x).1 e).1
theorem extends_addShown (ring : Ring) (count ready : Usize) (b : Bool) : Extends c (addShown ring count ready b c).2 :=
  .of_start rfl rfl List.prefix_rfl ⟨[], (List.append_nil _).symm, by simp⟩ (by simp [h.snoc_publics]) List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩ id
/-- A new place uses up no wire that a call has returned. -/
theorem extends_addStep (s : Step) (hs : s.out = none) : Extends c (addStep s c).2 :=
  .of_start rfl rfl List.prefix_rfl ⟨[s], h.snoc_steps s, by simp [hs]⟩ List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩ fun e => ((addStep_refused c s).1 e).1
theorem extends_addLine (ring : Ring) (count : Usize) (f : Form) (w u slot rule) : Extends c (addLine ring count f w u slot rule c) :=
  .of_start rfl rfl List.prefix_rfl ⟨[], (List.append_nil _).symm, by simp⟩ List.prefix_rfl (by simp [h.snoc_lines]) List.prefix_rfl List.prefix_rfl List.prefix_rfl ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩ id
theorem extends_drawnAs (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) :
    Extends c (drawnAs u family ring count unit slot sealed c).2 :=
  .of_start rfl rfl (by simp [h.snoc_nodes]) ⟨[], (List.append_nil _).symm, by simp⟩ List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl
    (h.regions_grownAs u family unit slot _ (drawnAs_regions c u family ring count unit slot sealed)) fun e => ((drawnAs_refused ..).1 e).1
theorem extends_drawn (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) :
    Extends c (drawn u family ring count sealed c).2 := extends_drawnAs h ..
theorem extends_apartAs (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) :
    Extends c (apartAs u ring count slot copy unit sealed c).2 :=
  .of_start rfl rfl (by simp [h.snoc_nodes]) ⟨[], (List.append_nil _).symm, by simp⟩ List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl ⟨by simp [h.snoc_regions], fun r hr => by
    rw [show region (apartAs u ring count slot copy unit sealed c).2.plan r = region c.plan r by
      rw [region, apartAs_regions, h.snoc_regions, getElem!_snoc_lt _ hr, region]]
    exact ⟨rfl, rfl⟩⟩ fun e => ((apartAs_refused ..).1 e).1
theorem extends_apart (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : Extends c (apart u ring count slot copy c).2 :=
  extends_apartAs h ..
theorem extends_second (w : Wire) (ring : Ring) (sealed : Bool) : Extends c (second w ring sealed c).2 := by
  unfold second; split
  · exact extends_addNode h _
  · exact .refl c
theorem extends_low (a : Wire) : Extends c (low a c).2 := (extends_need' _).trans (extends_addNode (h.need _) _)
theorem extends_masked (s : Step) (family : Family) (known : U32) : Extends c (masked s family known c).2 :=
  .of_start (masked_terms ..) (masked_parties ..) (by simp [h.snoc_two])
    ⟨[_], by rw [masked_steps, h.snoc_steps], fun t ht _ a ha => by
      rw [List.mem_singleton.1 ht] at ha
      rw [← Option.some.inj ha, h.word_nodes]⟩
    (by simp [h.snoc_publics]) (by simp) (by simp) (by simp) (by simp)
    (h.regions_grown .Mask family s.ring s.count (masked_regions c s family known)) fun e => ((masked_refused ..).1 e).1
theorem extends_told (s : Step) (hs : s.out = none) : Extends c (told s c).2 :=
  .of_start rfl rfl List.prefix_rfl ⟨[_], by rw [told_steps, h.snoc_steps], by simp [hs]⟩ (by simp [h.snoc_publics]) List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl
    ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩ fun e => ((told_refused ..).1 e).1
end

/-- The new wire w of c' holds the node x. -/
structure Made (c c' : Program) (w : Wire) (x : Node) : Prop where
  new : c.plan.nodes.val.length ≤ w.val
  has : Has c' w.val
  node : node c'.plan w.val = x
/-- The new public vector u of c' shows x. Placed says that c' appends the step s at the place p. -/
def Told (c c' : Program) (u : Public) (x : Shown) : Prop :=
  c.plan.publics.val.length ≤ u.val ∧ u.val < c'.plan.publics.val.length ∧ shown c'.plan u.val = x
def Placed (c c' : Program) (p : ℕ) (s : Step) : Prop := p = c.plan.steps.val.length ∧ c'.plan.steps.val = c.plan.steps.val ++ [s]
/-- Wire w reads the stream u under a family. -/
def Reads (P : Plan) (w : ℕ) (u : Use) (family : Family) : Prop :=
  ∃ G a, (node P w).op = .Drawn G a ∧ G.val < P.regions.val.length ∧ (region P G.val).stream = u ∧ (region P G.val).family = family

theorem May.sound {x : Call} (h : May c x) : ∃ n, Sound c n ∧ n + x.cost c < 2 ^ 31 := let ⟨n, a, _, b⟩ := h; ⟨n, a.sound, b⟩
theorem extends_output (h : Sound c n) (w : Wire) : Extends c (output w c) := by
  have e : (output w c).plan.nodes.val = c.plan.nodes.val.set w.val { wire c w with output := true } :=
    vec_val (by have := h.lengths; have := h.small; simp; omega)
  refine ⟨⟨rfl, rfl⟩, ⟨by simp [e], fun a ha => ?_⟩, fun a ha => ⟨by simpa [e] using ha.1, ha.2⟩, ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl⟩,
    ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩, id⟩
  by_cases q : w.val = a
  · have : node (output w c).plan a = { node c.plan a with output := true } := by subst q; simp [node, e, ha, wire]
    rw [this]; exact ⟨rfl, fun _ => rfl⟩
  · have : node (output w c).plan a = node c.plan a := by simp [node, e, List.getElem?_set_ne q]
    rw [this]; exact ⟨rfl, id⟩
theorem extends_opened (h : Sound c n) {f : Form} (hf : Named c f) (U : U32) (after : Usize) (rule : ℕ)
    (h1 : n + (head c f).count.val + 2 + after.val < 2 ^ 32 - 2 ^ 20) : Extends c (opened f U after rule c).2 := by
  have hh := h.head hf
  have hr := h.readyOf_le fun w hw => (hf.2 w hw).1
  have e := h.sends_round hf .Open U (after := after) (by omega)
  have a := (h.need (Sendable c .Open f U after)).told h1 (sends c .Open f U after) hh.1
    (by show n + (head c f).count.val + 2 ≤ _; omega) ⟨by omega, rfl, vec_nil, vec_nil, rfl⟩
  exact ((extends_need' _).trans (extends_told (h.need _) _ rfl)).trans (extends_addLine a ..)
theorem extends_keep (h : Sound c n) {f : Form} (hf : Named c f) (U : U32) (after : Usize)
    (h1 : n + (head c f).count.val + room (head c f).ring (head c f).count.val + 4 + after.val < 2 ^ 32 - 2 ^ 20) :
    Extends c (keep f U after c).2 := by
  have hh := h.head hf
  have hr := h.readyOf_le fun w hw => (hf.2 w hw).1
  have e := h.sends_round hf .Kept U (after := after) (by omega)
  have a := (h.need (Sendable c .Kept f U after ∧ slotOf c (sends c .Kept f U after).ring = (sends c .Kept f U after).slot)).masked h1
    (sends c .Kept f U after) .All 0#u32 hh.1 (Nat.le_add_right ..) ⟨by omega, rfl, vec_nil, vec_nil⟩
  simp only [keep]
  exact ((extends_need' _).trans (extends_masked (h.need _) ..)).trans (extends_addLine a ..)
theorem extends_inSlotsAs (h : Sound c n) {ring : Ring} (hr : RingOk ring) (count : Usize) {unit : program.Unit} (hu : UnitOk unit)
    (sealed : Bool) (hc : count.val ≤ room ring count.val) (k : ℕ) (hk : k ≤ c.plan.terms.slots.val)
    (h1 : n + k * (room ring count.val + 1) < 2 ^ 32 - 2 ^ 20) : Extends c (inSlotsAs c ring count unit sealed k).2 := by
  induction k with
  | zero => exact .refl c
  | succ k ih =>
    have e : (k + 1) * (room ring count.val + 1) = k * (room ring count.val + 1) + (room ring count.val + 1) := by ring
    rw [inSlotsAs_succ]
    exact (ih (by omega) (by omega)).trans (extends_apartAs (h.inSlotsAs hr count hu sealed k hc (by omega) (by omega)).1 ..)
theorem extends_inSlots (h : Sound c n) (count : Usize) (k : ℕ) (hk : k ≤ c.plan.terms.slots.val)
    (h1 : n + k * (4 * count.val + 1) < 2 ^ 32 - 2 ^ 20) : Extends c (inSlots c count k).2 :=
  extends_inSlotsAs h ok_k count (unitOf_ok .K) false (by show _ ≤ 4 * _; omega) k hk h1
/-- What keepUnder asks, and the wires, the reply and the place that it adds. -/
def UnderOk (c : Program) (f : Form) (U : U32) (after : Usize) (w : Wire) : Prop :=
  let s := sends c .Kept f U after
  Sendable c .Kept f U after ∧ s.ring = .Bit ∧ (wire c w).count = s.count ∧ c.slot = s.slot ∧
    ∃ r i b, (wire c w).op = .Drawn r i ∧ (region c.plan r.val).unit = .Number b
def lowNode (c : Program) (w : Wire) : Node := ⟨.Bit, (wire c w).count, (wire c w).ready, 0#u32, false, c.slot, false, .Low w⟩
def underStep (c : Program) (f : Form) (U : U32) (after : Usize) : Step := { sends c .Kept f U after with
  mask := some (word c.plan.nodes.val.length), «public» := some (word c.plan.publics.val.length),
  out := some (word (c.plan.nodes.val.length + 1)), read := true }
theorem keepUnder_facts (h : Sound c n) (f : Form) (U : U32) (after : Usize) (w : Wire) :
    let a := keepUnder f U after w c; let s := sends c .Kept f U after
    a.1 = (word (c.plan.nodes.val.length + 1), word c.plan.publics.val.length) ∧
    a.2.plan.nodes.val = c.plan.nodes.val ++ [lowNode c w, ⟨s.ring, s.count, s.round, 0#u32, false, slotOf c s.ring, false, .Shown⟩] ∧
    a.2.plan.steps.val = c.plan.steps.val ++ [underStep c f U after] ∧
    a.2.plan.publics.val = c.plan.publics.val ++ [⟨s.ring, s.count, s.round, false⟩] ∧
    a.2.plan.lines.val = c.plan.lines.val ++ [lineOf s.ring s.count f (some (word (c.plan.nodes.val.length + 1))) none (some s.slot) 0] ∧
    (a.2.refused = false ↔ c.refused = false ∧ UnderOk c f U after w ∧ (Binary (wire c w).ring ∧ (wire c w).sealed = false ∧ Here c w) ∧
      0 < (wire c w).count.val ∧ 0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧ Within s.senders c.plan.parties.preparers) := by
  have l : (snoc c.plan.nodes (lowNode c w)).val.length = c.plan.nodes.val.length + 1 := by rw [h.snoc_nodes]; simp
  have e : ∀ p, low w (need c p) = addNode (lowNode c w) (need (need c p) (Binary (wire c w).ring ∧ (wire c w).sealed = false ∧ Here c w)) :=
    fun p => by simp only [low, newNode_eq, slotOf_bit]; rfl
  simp only [keepUnder, e, newNode_eq, addNode_fst, addShown_fst, addLine_nodes, addStep_nodes, addNode_nodes, addShown_nodes, need_plan,
    addLine_steps, addStep_steps, addNode_steps, addShown_steps, addLine_publics, addStep_publics, addNode_publics, addShown_publics,
    addLine_lines, addStep_lines, addNode_lines, addShown_lines, l, h.snoc_two, h.snoc_steps, h.snoc_publics, h.snoc_lines, addLine_refused,
    addStep_refused, addNode_refused, addShown_refused, need_refused, addNode_parties, addShown_parties]
  refine ⟨trivial, ?_, rfl, trivial, trivial, ?_⟩
  · rw [slotOf_congr (c := c) (by simp)]
  · unfold UnderOk lowNode; tauto
theorem extends_keepUnder (h : Sound c n) (f : Form) (U : U32) (after : Usize) (w : Wire) : Extends c (keepUnder f U after w c).2 := by
  obtain ⟨-, a, b, d, e, g⟩ := keepUnder_facts h f U after w
  obtain ⟨-, -, x3, x4, x5, x6, x7, x8, -⟩ := keepUnder_frame c f U after w
  have g' := fun o => (g.1 o).1
  clear g
  generalize (keepUnder f U after w c).2 = y at *
  refine .of_start x4 x5 (by rw [a]; exact List.prefix_append ..) ⟨[_], b, fun t ht _ m hm => ?_⟩ (by rw [d]; exact List.prefix_append ..)
    (by rw [e]; exact List.prefix_append ..) (by rw [x6]) (by rw [x7]) (by rw [x8])
    ⟨by rw [x3], fun r _ => by unfold region; rw [x3]; exact ⟨rfl, rfl⟩⟩ g'
  rw [List.mem_singleton.1 ht] at hm
  rw [← Option.some.inj hm, h.word_nodes]
/-- Each call keeps what stood before it, on all sound programs. -/
theorem Sound.extends (h : Sound c n) (x : Call) (hx : x.Ok c) (h1 : n + x.cost c < 2 ^ 32 - 2 ^ 20) : Extends c (x.next c) := by
  cases x with
  | turnTo s => exact .of_start rfl rfl List.prefix_rfl ⟨[], (List.append_nil _).symm, by simp⟩ List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩ id
  | output w => exact extends_output h w
  | source y r k => exact (extends_need' _).trans (extends_drawn (h.need _) ..)
  | paired k =>
    simp only [Call.cost] at h1
    have z : (0#usize).val < c.plan.terms.slots.val := Nat.lt_of_le_of_lt (Nat.zero_le _) h.slot
    have a := h.apart (m := n + k.val + 1) (by omega) .Source (count := k) (copy := none) ok_res le_rfl (by omega) z (by simp)
    simp only [Call.next, paired]
    split
    · exact extends_apart h ..
    · exact (extends_apart h ..).trans (extends_apart a ..)
  | given r k t U => exact (extends_need' _).trans (extends_addNode (h.need _) _)
  | ofSet U k t => exact (extends_need' _).trans (extends_addNode (h.need _) _)
  | givenPublic k t => exact extends_addShown h ..
  | xor a b => exact (extends_need' _).trans (extends_addNode (h.need _) _)
  | not a => exact (extends_need' _).trans (extends_addNode (h.need _) _)
  | and a p => exact (extends_need' _).trans (extends_addNode (h.need _) _)
  | flip a p => exact (extends_need' _).trans (extends_addNode (h.need _) _)
  | concat l => exact (extends_need' _).trans (extends_addNode (h.need _) _)
  | input j r k t => simp only [Call.next, input, listed']; exact (extends_need' _).trans (extends_masked (h.need _) ..)
  | keep f U t =>
    simp only [Call.cost] at h1
    have : (Build.head c f).count.val + 1 ≤ (f.products.val.length + 2) * ((Build.head c f).count.val + 1) := Nat.le_mul_of_pos_left _ (by omega)
    exact extends_keep h hx U t (by omega)
  | «open» f U t =>
    simp only [Call.cost] at h1
    have : (Build.head c f).count.val + 1 ≤ (f.products.val.length + 2) * ((Build.head c f).count.val + 1) := Nat.le_mul_of_pos_left _ (by omega)
    exact extends_opened h hx U t 1 (by omega)
  | loose r k v U t =>
    simp only [Call.cost] at h1
    have a := (h.need ((r = .K ∨ r = .F) ∧ v.val ∈ allTargets c.plan ∧ Panel c U True ∧ c.slot.val = 0)).drawn h1
      (count := k) .Mask .All true hx (by omega) (by omega)
    simp only [Call.next, loose]
    exact ((extends_need' _).trans (extends_drawn (h.need _) ..)).trans (extends_addStep a _ rfl)
  | sum U k t => exact extends_told h _ rfl
  | cut U k y t =>
    simp only [Call.cost] at h1
    have g : k.val / max y.group.val 1 * card U ≤ k.val * 32 := Nat.mul_le_mul (Nat.div_le_self ..) (card_le U)
    have a := (h.need (0 < y.group.val ∧ y.group.val ∣ k.val ∧ 0 < y.kept.val ∧ y.kept.val ≤ y.bits.val ∧ y.bits.val ≤ 13 ∧
      y.offset.val < 2 ^ 13)).addShown h1 (ring := .Residue) (count := k) (ready := t) false (by omega) ⟨ok_res, by omega, by omega⟩
    have b := a.addShown' (ring := .Bit) (count := word (k.val / max y.group.val 1 * card U)) (ready := t) false
      (by rw [addShown_publics, need_plan, h.snoc_publics]; have := h.lengths; simp; omega)
      ⟨ok_bit, by rw [word_val (by omega)]; omega, by omega⟩
    simp only [Call.next, cut]
    exact (((extends_need' _).trans (extends_addShown (h.need _) ..)).trans (extends_addShown a ..)).trans (extends_addStep b _ rfl)
  | claim f => exact (extends_need' _).trans (extends_addLine (h.need _) ..)
  | sourceInAll k =>
    simp only [Call.cost] at h1
    have := Nat.mul_le_mul_right (4 * k.val + 1) h.slots_le
    exact extends_inSlots h k _ le_rfl (by omega)
  | sumOf l b => exact (extends_need' _).trans (extends_addNode (h.need _) _)
  | checkRing b => exact .of_start rfl rfl List.prefix_rfl ⟨[], (List.append_nil _).symm, by simp⟩ List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩ fun e => ((need_refused c _).1 e).1
  | guard | «seal» => exact .of_start rfl rfl List.prefix_rfl ⟨[], (List.append_nil _).symm, by simp⟩ List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩ fun e => ((need_refused c _).1 e).1
  | sourceUp k =>
    simp only [Call.cost] at h1
    exact (extends_drawnAs h ..).trans (extends_second (h.drawnAs (m := n + k.val + 1) (by omega) .Source .All (count := k) c.slot false ok_17
      unit_up le_rfl (by omega)) ..)
  | sourceDown k =>
    simp only [Call.cost] at h1
    exact (extends_drawnAs h ..).trans (extends_second (h.drawnAs (m := n + k.val + 1) (by omega) .Source .All (count := k) c.slot true ok_p
      unit_down le_rfl (by omega)) ..)
  | sourceSmall k =>
    simp only [Call.cost] at h1
    have := Nat.mul_le_mul_right (k.val + 1) h.slots_le
    obtain ⟨a, e, l⟩ := h.small_first k (by omega)
    simp only [Call.next, sourceSmall_eq, e]
    have b := a.second (m := n + 16 * (k.val + 1) + 1) (by omega) (w := word c.plan.nodes.val.length) (by rw [h.word_nodes]; exact l) ok_p false le_rfl
    exact ((extends_inSlotsAs h ok_17 k unit_small true le_rfl _ le_rfl (by show n + _ * (k.val + 1) < _; omega)).trans
      (extends_second a ..)).trans (extends_second b ..)
  | low a => exact extends_low h a
  | keepUnder f U t w => exact extends_keepUnder h ..
  | zeros k => exact extends_addNode h _
  | note j k t => exact (extends_need' _).trans (extends_told (h.need _) _ rfl)
  | tie w =>
    exact .of_start rfl rfl List.prefix_rfl ⟨[], (List.append_nil _).symm, by simp⟩ List.prefix_rfl List.prefix_rfl ⟨[_], (h.snoc_ties _).symm⟩ List.prefix_rfl List.prefix_rfl ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      fun e => ((need_refused ..).1 e).1
  | factors k t => exact .of_start rfl rfl List.prefix_rfl ⟨[], (List.append_nil _).symm, by simp⟩ List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl ⟨[_], (h.snoc_factors _).symm⟩ ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩ id
  | numbers j l y =>
    exact .of_start rfl rfl List.prefix_rfl ⟨[], (List.append_nil _).symm, by simp⟩ List.prefix_rfl List.prefix_rfl List.prefix_rfl ⟨[_], (h.snoc_numbers _).symm⟩ List.prefix_rfl ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      fun e => ((need_refused ..).1 e).1
theorem May.extends {x : Call} (h : May c x) : Extends c (x.next c) :=
  let ⟨_, a, b, d⟩ := h
  a.sound.extends x b (by omega)
/-- The three sources with second forms add wires and regions alone. -/
theorem twofold_frame (c : Program) (k : Usize) {d : Program} (h : d = (sourceUp k c).2 ∨ d = (sourceDown k c).2 ∨ d = (sourceSmall k c).2) :
    ∃ N R b, d = { c with plan.nodes := N, plan.regions := R, refused := b } := by
  rcases h with rfl | rfl | rfl
  · obtain ⟨N, b, e⟩ := second_frame (drawnAs .Source .All (zRing 17) k .Up c.slot false c).2 (word c.plan.nodes.val.length) .P true
    exact ⟨_, _, _, e⟩
  · obtain ⟨N, b, e⟩ := second_frame (drawnAs .Source .All .P k .Down c.slot true c).2 (word c.plan.nodes.val.length) (zRing 41) false
    exact ⟨_, _, _, e⟩
  · simp only [sourceSmall_eq]
    obtain ⟨N, R, b, e⟩ := inSlotsAs_frame c (zRing 17) k .Small true c.plan.terms.slots.val
    generalize inSlotsAs c (zRing 17) k .Small true c.plan.terms.slots.val = a at *
    obtain ⟨N', b', e'⟩ := second_frame a.2 a.1[0]! .P false
    obtain ⟨N'', b'', e''⟩ := second_frame (second a.1[0]! .P false a.2).2 a.1[0]! .Residue false
    rw [e'', e', e]; exact ⟨_, _, _, rfl⟩
theorem May.slot {x : Call} (h : May c x) : (x.next c).slot = match (generalizing := false) x with | .turnTo s => s | _ => c.slot := by
  clear h
  cases x with
  | paired k => simp only [Call.next, paired]; split <;> rfl
  | input j r k t => simp only [Call.next, input, listed', masked_slot, need_slot]
  | keep f U t => simp only [Call.next, keep, addLine_slot, masked_slot, need_slot]
  | sourceInAll k =>
    obtain ⟨N, R, b, e⟩ := inSlots_frame c k c.plan.terms.slots.val
    simp only [Call.next, sourceInAll_eq, e]
  | sourceUp k => obtain ⟨N, R, b, e⟩ := twofold_frame c k (.inl rfl); simp only [Call.next]; rw [e]
  | sourceDown k => obtain ⟨N, R, b, e⟩ := twofold_frame c k (.inr (.inl rfl)); simp only [Call.next]; rw [e]
  | sourceSmall k => obtain ⟨N, R, b, e⟩ := twofold_frame c k (.inr (.inr rfl)); simp only [Call.next]; rw [e]
  | keepUnder f U t w => exact (keepUnder_frame c f U t w).2.2.2.2.2.2.2.2.2.1
  | _ => rfl
/-- Only these calls add places, ties, numbers and factors. -/
theorem May.steps {x : Call} (h : May c x) : match (generalizing := false) x with
    | .input .. | .keep .. | .open .. | .loose .. | .sum .. | .cut .. | .note .. | .keepUnder .. => True
    | _ => (x.next c).plan.steps = c.plan.steps := by
  clear h
  cases x with
  | paired k => simp only [Call.next, paired]; split <;> rfl
  | sourceInAll k =>
    obtain ⟨N, R, b, e⟩ := inSlots_frame c k c.plan.terms.slots.val
    simp only [Call.next, sourceInAll_eq, e]
  | sourceUp k => obtain ⟨N, R, b, e⟩ := twofold_frame c k (.inl rfl); simp only [Call.next]; rw [e]
  | sourceDown k => obtain ⟨N, R, b, e⟩ := twofold_frame c k (.inr (.inl rfl)); simp only [Call.next]; rw [e]
  | sourceSmall k => obtain ⟨N, R, b, e⟩ := twofold_frame c k (.inr (.inr rfl)); simp only [Call.next]; rw [e]
  | _ => trivial
theorem May.linked {x : Call} (h : May c x) : match (generalizing := false) x with
    | .tie .. | .factors .. | .numbers .. => True
    | _ => (x.next c).plan.ties = c.plan.ties ∧ (x.next c).plan.numbers = c.plan.numbers ∧ (x.next c).plan.factors = c.plan.factors ∧
      (x.next c).plan.factors_ready = c.plan.factors_ready := by
  clear h
  cases x with
  | paired k => simp only [Call.next, paired]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | input j r k t => simp [Call.next, input, listed']
  | keep f U t => simp [Call.next, keep]
  | sourceInAll k =>
    obtain ⟨N, R, b, e⟩ := inSlots_frame c k c.plan.terms.slots.val
    simp only [Call.next, sourceInAll_eq, e]
    trivial
  | sourceUp k => obtain ⟨N, R, b, e⟩ := twofold_frame c k (.inl rfl); simp only [Call.next]; rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
  | sourceDown k => obtain ⟨N, R, b, e⟩ := twofold_frame c k (.inr (.inl rfl)); simp only [Call.next]; rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
  | sourceSmall k => obtain ⟨N, R, b, e⟩ := twofold_frame c k (.inr (.inr rfl)); simp only [Call.next]; rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
  | keepUnder f U t w => have e := keepUnder_frame c f U t w; exact ⟨e.2.2.2.2.2.1, e.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.1⟩
  | _ => trivial

/-! ## Each call -/
section
variable (h : Sound c n)
include h
theorem Sound.nodes_lt : c.plan.nodes.val.length + 2 < 2 ^ 32 := by have := h.small; have := h.lengths.1; omega
theorem Sound.publics_lt : c.plan.publics.val.length + 2 < 2 ^ 32 := by have := h.small; have := h.lengths.2.1; omega
theorem Sound.steps_lt : c.plan.steps.val.length + 2 < 2 ^ 32 := by have := h.small; have := h.steps_le; omega
theorem Sound.regions_lt : c.plan.regions.val.length + 2 < 2 ^ 32 := by have := h.small; have := h.regions_le; omega
theorem made_at {w : Wire} {x : Node} (h1 : c.plan.nodes.val.length ≤ w.val) (h2 : w.val < c'.plan.nodes.val.length)
    (h3 : node c'.plan w.val = x) (h4 : ∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ s.out = none ∨ s.mask.map (·.val) ≠ some w.val) :
    Made c c' w x := by
  refine ⟨h1, ⟨h2, fun s hs ho => ?_⟩, h3⟩
  rcases h4 s hs with a | a | a
  · intro e
    obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.1 e
    have := (h.steps s a).2.2.2.2 m hm
    omega
  · simp [a] at ho
  · exact a
theorem made_last {x : Node} (h1 : c'.plan.nodes = snoc c.plan.nodes x) (h4 : ∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ s.out = none) :
    Made c c' (word c.plan.nodes.val.length) x := by
  have := h.nodes_lt
  have e : c'.plan.nodes.val = c.plan.nodes.val ++ [x] := by rw [h1, snoc_val _ (by omega)]
  refine made_at h ?_ ?_ ?_ fun s hs => (h4 s hs).imp_right .inl <;> rw [word_val (by omega)]
  · simp [e]
  · rw [node, e, getElem!_snoc]
theorem told_last {x : Shown} (h1 : c'.plan.publics = snoc c.plan.publics x) : Told c c' (word c.plan.publics.val.length) x := by
  have := h.publics_lt
  have e : c'.plan.publics.val = c.plan.publics.val ++ [x] := by rw [h1, snoc_val _ (by omega)]
  rw [Told, word_val (by omega), shown, e, getElem!_snoc]
  simp
theorem placed_last {s : Step} (h1 : c'.plan.steps = snoc c.plan.steps s) : Placed c c' c.plan.steps.val.length s :=
  ⟨rfl, by rw [h1, snoc_val _ (by have := h.steps_lt; omega)]⟩
theorem placed_word {s : Step} (h1 : c'.plan.steps = snoc c.plan.steps s) : Placed c c' (word c.plan.steps.val.length).val s := by
  rw [word_val (by have := h.steps_lt; omega)]; exact placed_last h h1
theorem mem_steps_snoc {s t : Step} (ht : t ∈ (snoc c.plan.steps s).val) : t ∈ c.plan.steps.val ∨ t = s := by
  rw [snoc_val _ (by have := h.steps_lt; omega)] at ht; simpa using ht
theorem reads_drawnAs {u family ring count unit slot sealed k} {w : ℕ} (h1 : node c'.plan w = drawnNodeAs c u family ring count unit slot sealed)
    (h2 : c'.plan.regions = vec (grownAs c u family unit slot k)) : Reads c'.plan w u family := by
  have a := spotAs_le c u family unit slot
  have b := grownAs_length c u family unit slot k
  have e : c'.plan.regions.val = grownAs c u family unit slot k := by rw [h2, h.grownAs_val]
  refine ⟨_, _, by rw [h1]; rfl, ?_, ?_, ?_⟩ <;> rw [h.spot_val]
  · rw [e]; omega
  · rw [region, e, grownAs_spot]; exact (beforeAs_fields c u family unit slot).1
  · rw [region, e, grownAs_spot]; exact (beforeAs_fields c u family unit slot).2.1
theorem reads_drawn {u family ring count sealed} {w : ℕ} (h1 : node c'.plan w = drawnNode c u family ring count sealed)
    (h2 : c'.plan.regions = vec (grown c u family ring count)) : Reads c'.plan w u family := reads_drawnAs h h1 h2
theorem made_masked (s : Step) (family : Family) (known : U32) (h1 : c'.plan.nodes = (masked s family known c).2.plan.nodes)
    (h2 : c'.plan.steps = (masked s family known c).2.plan.steps) :
    Made c c' (outOf c s family) ⟨s.ring, s.count, s.round, known, false, slotOf c s.ring, false, .Shown⟩ := by
  have := h.nodes_lt
  have l := snoc_val (v := c.plan.nodes) (drawnNode c .Mask family s.ring s.count false) (by omega)
  have e : c'.plan.nodes.val = (c.plan.nodes.val ++ [drawnNode c .Mask family s.ring s.count false]) ++
      [⟨s.ring, s.count, s.round, known, false, slotOf c s.ring, false, .Shown⟩] := by
    rw [h1, masked_nodes, snoc_val _ (by rw [l]; simp; omega), l]
  refine made_at h ?_ ?_ ?_ fun t ht => ?_ <;> try rw [outOf_val _ _ _ (by omega)]
  · omega
  · simp [e]
  · rw [node, e]; simp
  · rw [h2, masked_steps] at ht
    rcases mem_steps_snoc h ht with a | rfl
    · exact .inl a
    · refine .inr (.inr ?_)
      simp [word_val (show c.plan.nodes.val.length < 2 ^ 32 by omega)]
theorem masked_effect (p : Prop) (s : Step) (family : Family) (known : U32) {w : Wire} (h0 : w = (masked s family known (need c p)).1)
    (h1 : c'.plan.nodes = (masked s family known (need c p)).2.plan.nodes) (h2 : c'.plan.steps = (masked s family known (need c p)).2.plan.steps) :
    Made c c' w ⟨s.ring, s.count, s.round, known, false, slotOf c s.ring, false, .Shown⟩ ∧
      ∃ m u, Placed c c' c.plan.steps.val.length { s with mask := some m, «public» := some u, out := some w } := by
  subst h0
  refine ⟨?_, _, _, placed_last h (h2.trans (masked_steps ..))⟩
  have := made_masked (h.need p) s family known h1 h2
  exact ⟨this.1, this.2, this.3⟩
theorem reads_apart {count slot copy} {w : ℕ} (h1 : node c'.plan w = apartNode c .Residue count slot)
    (h2 : (snoc c.plan.regions (apartRegion .Source .Residue count slot copy)).val <+: c'.plan.regions.val) : Reads c'.plan w .Source .All := by
  have := h.regions_lt
  rw [snoc_val _ (by omega)] at h2
  have l := h2.length_le
  have e : region c'.plan c.plan.regions.val.length = apartRegion .Source .Residue count slot copy := by
    rw [region, getElem!_prefix h2 (by simp), getElem!_snoc]
  refine ⟨_, _, by rw [h1]; rfl, ?_, ?_, ?_⟩ <;> rw [word_val (by omega)]
  · simpa using l
  · rw [e]; rfl
  · rw [e]; rfl
theorem Sound.readyOf_named {f : Form} (hf : Named c f) : readyOf c f ≤ n := h.readyOf_le fun w hw => (hf.2 w hw).1
end
theorem made_need {p : Prop} {w x} : Made (need c p) c' w x ↔ Made c c' w x := ⟨fun a => ⟨a.1, a.2, a.3⟩, fun a => ⟨a.1, a.2, a.3⟩⟩
theorem testBit_one (j : Usize) (i : ℕ) : (one j).val.testBit i ↔ i = j.val % 32 := by
  rw [one_val, Nat.testBit_two_pow]; simp [eq_comm]
theorem within_one {j : Usize} {U : U32} (hj : j.val < 32) : Within (one j) U ↔ U.val.testBit j.val := by
  rw [Within, one_val, Nat.mod_eq_of_lt hj]
  constructor
  · intro e
    have := congrArg (·.testBit j.val) e
    simpa using this
  · intro e
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases a : j.val = i <;> simp [a]
    exact a ▸ e
theorem admits_own {j : Usize} : Admits c (.Known j 0#u32) ↔ j.val < 32 ∧ c.plan.parties.preparers.val.testBit j.val := by
  simp [Admits, Within, card, members]
theorem testBit_foldl {α : Type} (g : α → U32) (l : List α) (k : U32) (j : ℕ) :
    (l.foldl (fun k x => k &&& g x) k).val.testBit j ↔ k.val.testBit j ∧ ∀ x ∈ l, (g x).val.testBit j := by
  induction l generalizing k with
  | nil => simp
  | cons y l ih => simp [ih, UScalar.val_and, and_assoc]
theorem testBit_full (j : ℕ) : (set (2 ^ 32 - 1)).val.testBit j ↔ j < 32 := by
  rw [set_val (by norm_num), Nat.testBit_two_pow_sub_one]; simp

theorem output_effect {w} (h : May c (.output w)) : (node (output w c).plan w.val).output = true ∧ (output w c).refused = c.refused := by
  obtain ⟨n, hs, -⟩ := h.sound
  obtain ⟨_, -, hw, -⟩ := h
  have := hs.nodes_lt
  refine ⟨?_, rfl⟩
  have e : (output w c).plan.nodes.val = c.plan.nodes.val.set w.val { wire c w with output := true } := vec_val (by simp; omega)
  rw [node, e, getElem!_pos _ _ (by simpa using hw.1)]
  simp
theorem source_effect' {family ring count} (h : May c (.source family ring count)) : let r := source family ring count c
    ∃ op, Made c r.2 r.1 ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, false, op⟩ ∧ Reads r.2.plan r.1.val .Source family ∧
      (r.2.refused = false ↔ c.refused = false ∧ ¬ Inner ring ∧ (Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unitOf ring ≠ .Large)) ∧ 0 < count.val) := by
  obtain ⟨n, hs, -⟩ := h.sound
  have m := made_last (hs.need (¬ Inner ring)) (c' := (drawn .Source family ring count false (need c (¬ Inner ring))).2) rfl fun _ a => .inl a
  refine ⟨_, ⟨m.1, m.2, m.3.trans (by simp only [knows_need]; rfl)⟩, reads_drawn (hs.need _) m.node rfl, ?_⟩
  simp only [source, drawn_refused, need_refused, admits_need, and_assoc]
theorem source_effect {family ring count} (h : May c (.source family ring count)) (hp : PlainRing ring := by simp [PlainRing]) :
    let r := source family ring count c
    ∃ op, Made c r.2 r.1 ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, false, op⟩ ∧ Reads r.2.plan r.1.val .Source family ∧
      (r.2.refused = false ↔ c.refused = false ∧ Admits c family ∧ 0 < count.val) :=
  let ⟨op, a, b, d⟩ := source_effect' h
  ⟨op, a, b, d.trans (by simp [not_inner hp, not_wide hp])⟩
theorem paired_effect {count} (h : May c (.paired count)) : let r := paired count c
    ∃ op op', Made c r.2 r.1.1 ⟨.Residue, count, 0#usize, 0#u32, false, 0#usize, false, op⟩ ∧
      Made c r.2 r.1.2 ⟨.Residue, count, 0#usize, 0#u32, false, c.slot, false, op'⟩ ∧
      Reads r.2.plan r.1.1.val .Source .All ∧ Reads r.2.plan r.1.2.val .Source .All ∧
      (r.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  obtain ⟨n, hs, hc⟩ := h.sound
  simp only [Call.cost] at hc
  have m := made_last hs (apart_nodes c .Source .Residue count 0#usize none) fun _ a => .inl a
  have r := reads_apart hs m.node (by rw [apart_regions])
  have k := apart_refused c .Source .Residue count 0#usize none
  by_cases z : c.slot.val = 0
  · have e : c.slot = 0#usize := UScalar.eq_of_val_eq z
    rw [paired, if_pos z, e]
    exact ⟨_, _, m, m, r, r, k⟩
  · rw [paired, if_neg z]
    have s0 : (0#usize).val < c.plan.terms.slots.val := (Nat.zero_le _).trans_lt hs.slot
    have s1 : Sound (apart .Source .Residue count 0#usize none c).2 (n + count.val + 1) :=
      hs.apart (by omega) .Source ok_res le_rfl (by omega) s0 (by simp)
    have st : (apart .Source .Residue count 0#usize none c).2.plan.steps = c.plan.steps := apart_steps ..
    have rg := apart_regions c .Source .Residue count 0#usize none
    simp only [apart_fst]
    generalize (apart .Source .Residue count 0#usize none c).2 = a at *
    have m2 := made_last s1 (apart_nodes a .Source .Residue count c.slot (some (word c.plan.regions.val.length))) fun _ a => .inl a
    have r2 := reads_apart s1 m2.node (by rw [apart_regions])
    have k2 := apart_refused a .Source .Residue count c.slot (some (word c.plan.regions.val.length))
    have st2 := (apart_steps a .Source .Residue count c.slot (some (word c.plan.regions.val.length))).trans st
    have rg2 := apart_regions a .Source .Residue count c.slot (some (word c.plan.regions.val.length))
    have nd := apart_nodes a .Source .Residue count c.slot (some (word c.plan.regions.val.length))
    generalize (apart .Source .Residue count c.slot (some (word c.plan.regions.val.length)) a).2 = b at *
    have := s1.nodes_lt
    have := s1.regions_lt
    have e : node b.plan (word c.plan.nodes.val.length).val = apartNode c .Residue count 0#usize := by
      rw [← m.node, node, node, nd, snoc_val _ (by omega), getElem!_snoc_lt _ m.has.1]
    refine ⟨_, _, made_at hs m.new (m.has.1.trans_le (m2.new.trans m2.has.1.le)) e fun _ a => .inl (st2 ▸ a),
      made_at hs (m.new.trans (m.has.1.le.trans m2.new)) m2.has.1 m2.node fun _ a => .inl (st2 ▸ a),
      reads_apart hs (copy := none) e ?_, r2, by rw [k2, k]; tauto⟩
    rw [← rg, rg2, snoc_val _ (by omega)]
    exact List.prefix_append ..
theorem given_effect' {ring count r known} (h : May c (.given ring count r known)) : let a := given ring count r known c
    Made c a.2 a.1 ⟨ring, count, r, known, false, slotOf c ring, false, .Given⟩ ∧
      (a.2.refused = false ↔ c.refused = false ∧ (known.val = 0 ∨ ring = .Bit) ∧ ¬ Inner ring ∧ 0 < count.val) := by
  obtain ⟨n, hs, -⟩ := h.sound
  exact ⟨made_last hs rfl fun _ a => .inl a, by simp only [given, newNode_eq, addNode_refused, need_refused, and_assoc]⟩
theorem given_effect {ring count r known} (h : May c (.given ring count r known)) (hp : PlainRing ring := by simp [PlainRing]) :
    let a := given ring count r known c
    Made c a.2 a.1 ⟨ring, count, r, known, false, slotOf c ring, false, .Given⟩ ∧
      (a.2.refused = false ↔ c.refused = false ∧ (known.val = 0 ∨ ring = .Bit) ∧ 0 < count.val) :=
  ⟨(given_effect' h).1, (given_effect' h).2.trans (by simp [not_inner hp])⟩
theorem ofSet_effect {U count r} (h : May c (.ofSet U count r)) : let a := ofSet U count r c
    Made c a.2 a.1 ⟨.Bit, count, r, knows c (.One U), false, c.slot, false, .OfSet U⟩ ∧
      (a.2.refused = false ↔ c.refused = false ∧ Admits c (.One U) ∧ 0 < count.val) := by
  obtain ⟨n, hs, -⟩ := h.sound
  exact ⟨by simpa [ofSet, newNode_eq] using made_last hs (c' := (ofSet U count r c).2) rfl fun _ a => .inl a,
    by simp [ofSet, newNode_eq, and_assoc]⟩
theorem givenPublic_effect {count r} (h : May c (.givenPublic count r)) : let a := givenPublic count r c
    Told c a.2 a.1 ⟨.Bit, count, r, true⟩ ∧ a.2.refused = c.refused := by
  obtain ⟨n, hs, -⟩ := h.sound
  exact ⟨told_last hs rfl, rfl⟩
theorem xor_effect {a b} (h : May c (.xor a b)) : let r := xor a b c
    ∃ t : Usize, t.val = max (wire c a).ready.val (wire c b).ready.val ∧
      Made c r.2 r.1 ⟨.Bit, (wire c a).count, t, (wire c a).known &&& (wire c b).known, false, c.slot, false, .Xor a b⟩ ∧
      (r.2.refused = false ↔ c.refused = false ∧ IsBits c a (wire c a).count ∧ IsBits c b (wire c a).count ∧ 0 < (wire c a).count.val) := by
  obtain ⟨n, hs, -⟩ := h.sound
  obtain ⟨_, -, ⟨ha, hb⟩, -⟩ := h
  have := (hs.wire ha.1).2.2.1
  have := (hs.wire hb.1).2.2.1
  have := hs.small
  exact ⟨word _, word_val (by simp only [wire]; omega),
    by simpa [xor, newNode_eq] using made_last hs (c' := (xor a b c).2) rfl fun _ a => .inl a, by simp [xor, newNode_eq, and_assoc]⟩
theorem not_effect {a} (h : May c (.not a)) : let r := not a c
    Made c r.2 r.1 ⟨.Bit, (wire c a).count, (wire c a).ready, (wire c a).known, false, c.slot, false, .Not a⟩ ∧
      (r.2.refused = false ↔ c.refused = false ∧ IsBits c a (wire c a).count ∧ 0 < (wire c a).count.val) := by
  obtain ⟨n, hs, -⟩ := h.sound
  exact ⟨by simpa [not, newNode_eq] using made_last hs (c' := (not a c).2) rfl fun _ a => .inl a, by simp [not, newNode_eq, and_assoc]⟩
/-- For and with op = .And a p, and for flip with op = .Flip a p. -/
theorem withPublic_effect {a p} (op : Op) (h : May c (.and a p) ∨ May c (.flip a p)) : let r := withPublic a p op c; let u := shown c.plan p.val
    ∃ t : Usize, t.val = max (wire c a).ready.val u.ready.val ∧ Made c r.2 r.1 ⟨.Bit, u.count, t, (wire c a).known, false, c.slot, false, op⟩ ∧
      (r.2.refused = false ↔ c.refused = false ∧ IsBits c a u.count ∧ u.ring = .Bit ∧ 0 < u.count.val) := by
  obtain ⟨n, hs, ha, hp⟩ : ∃ n, Sound c n ∧ Has c a.val ∧ p.val < c.plan.publics.val.length := by
    rcases h with ⟨n, b, o, -⟩ | ⟨n, b, o, -⟩ <;> exact ⟨n, b.sound, o⟩
  have := (hs.wire ha.1).2.2.1
  have := (hs.publics _ (List.getElem_mem hp)).2.2
  rw [Proof.shown_eq hp] at this
  have := hs.small
  exact ⟨word _, word_val (by simp only [wire]; omega),
    by simpa [withPublic, newNode_eq] using made_last hs (c' := (withPublic a p op c).2) rfl fun _ a => .inl a,
    by simp [withPublic, newNode_eq, and_assoc]⟩
theorem concat_effect {l} (h : May c (.concat l)) : let r := concat l c
    ∃ (k t : Usize) (known : U32) (v : alloc.vec.Vec _), k.val = (l.map (·.2.2.val)).sum ∧ t.val = most (l.map fun x => (wire c x.1).ready.val) ∧
      (∀ j, known.val.testBit j ↔ j < 32 ∧ ∀ x ∈ l, (wire c x.1).known.val.testBit j) ∧ v.val = l ∧
      Made c r.2 r.1 ⟨.Bit, k, t, known, false, c.slot, false, .Concat v⟩ ∧ (r.2.refused = false ↔ c.refused = false ∧ 0 < k.val ∧
        ∀ x ∈ l, IsBits c x.1 (wire c x.1).count ∧ x.2.1.val + x.2.2.val ≤ (wire c x.1).count.val) := by
  obtain ⟨n, hs, hc⟩ := h.sound
  obtain ⟨_, -, ho, -⟩ := h
  simp only [Call.cost] at hc
  have a : most (l.map fun x => (wire c x.1).ready.val) ≤ n := most_le fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hs.wire (ho y hy).1.1).2.2.1
  have e : (word (l.map (·.2.2.val)).sum).val = (l.map (·.2.2.val)).sum := word_val (by omega)
  refine ⟨word _, word _, _, vec l, e, word_val (by omega), fun j => ?_, vec_val (by omega),
    by simpa [concat, newNode_eq] using made_last hs (c' := (concat l c).2) rfl fun _ a => .inl a, ?_⟩
  · exact (testBit_foldl (fun x : Wire × Usize × Usize => (wire c x.1).known) ..).trans (and_congr_left' (testBit_full j))
  · simp only [concat, newNode_eq, addNode_refused, need_refused]; tauto
theorem input_effect {j ring count r} (h : May c (.input j ring count r)) : let a := input j ring count r c
    Made c a.2 a.1 ⟨ring, count, r, one j, false, slotOf c ring, false, .Shown⟩ ∧
      (∃ m u, Placed c a.2 c.plan.steps.val.length { bare r (.Input j) ring count (one j) with mask := some m, «public» := some u, out := some a.1 }) ∧
      (a.2.refused = false ↔ c.refused = false ∧ (ring = .Bit ∨ ring = .Residue) ∧ j.val < 32 ∧
        c.plan.parties.preparers.val.testBit j.val ∧ 0 < count.val ∧ 0 < r.val) := by
  obtain ⟨n, hs, -⟩ := h.sound
  have m := masked_effect hs (ring = .Bit ∨ ring = .Residue) (bare r (.Input j) ring count (one j)) (.Known j 0#u32) (one j) rfl rfl rfl
  refine ⟨m.1, m.2, ?_⟩
  simp only [input, listed', masked_refused, need_refused, admits_own, bare, need_plan]
  refine ⟨fun a => by tauto, fun ⟨a, b, d, e, f, g⟩ => ⟨⟨a, b⟩, ⟨⟨d, e⟩, .inr (not_wide (b.imp id .inl))⟩, g, f, ?_, (within_one d).2 e⟩⟩
  rw [one_val]; positivity
theorem sends_round {kind f U after} (h : May c (.keep f U after) ∨ May c (.open f U after)) :
    (sends c kind f U after).round.val = max (readyOf c f) after.val + 1 := by
  obtain ⟨n, hs, hf, hc⟩ : ∃ n, Sound c n ∧ Named c f ∧ n + after.val + 5 < 2 ^ 31 := by
    rcases h with ⟨n, b, o, k⟩ | ⟨n, b, o, k⟩ <;> exact ⟨n, b.sound, o, by simp only [Call.cost] at k; omega⟩
  have := hs.readyOf_named hf
  exact word_val (by omega)
theorem keep_effect {f U after} (h : May c (.keep f U after)) : let a := keep f U after c; let s := sends c .Kept f U after
    Made c a.2 a.1 ⟨s.ring, s.count, s.round, 0#u32, false, slotOf c s.ring, false, .Shown⟩ ∧
      (∃ m u, Placed c a.2 c.plan.steps.val.length { s with mask := some m, «public» := some u, out := some a.1 }) ∧
      (a.2.refused = false ↔ c.refused = false ∧ Sendable c .Kept f U after ∧ slotOf c s.ring = s.slot ∧ 0 < s.count.val ∧ U.val ≠ 0 ∧
        Within U c.plan.parties.preparers) := by
  have r := sends_round (kind := .Kept) (.inl h)
  obtain ⟨n, hs, -⟩ := h.sound
  have e : (sends c .Kept f U after).senders = U := rfl
  simp only [keep]
  generalize sends c .Kept f U after = s at *
  have m := masked_effect hs (Sendable c .Kept f U after ∧ slotOf c s.ring = s.slot) s .All 0#u32 rfl
    (addLine_nodes _ s.ring s.count f (some (masked s .All 0#u32 (need c (Sendable c .Kept f U after ∧ slotOf c s.ring = s.slot))).1) none
      (some s.slot) 0) (addLine_steps ..)
  refine ⟨m.1, m.2, ?_⟩
  simp only [addLine_refused, masked_refused, need_refused, need_plan, r, e, Admits]
  refine ⟨fun a => by tauto, fun a => ?_⟩
  have : 0 < max (readyOf c f) after.val + 1 := by omega
  tauto
theorem open_effect {f U after} (h : May c (.open f U after)) : let a := «open» f U after c; let s := sends c .Open f U after
    Told c a.2 a.1 ⟨s.ring, s.count, s.round, false⟩ ∧ Placed c a.2 c.plan.steps.val.length { s with «public» := some a.1 } ∧
      (a.2.refused = false ↔ c.refused = false ∧ Sendable c .Open f U after ∧ 0 < s.count.val ∧ U.val ≠ 0 ∧
        Within U c.plan.parties.preparers) := by
  have r := sends_round (kind := .Open) (.inr h)
  obtain ⟨n, hs, -⟩ := h.sound
  refine ⟨told_last hs rfl, placed_last hs rfl, ?_⟩
  have e : (sends c .Open f U after).senders = U := rfl
  simp only [«open», opened, addLine_refused, told_refused, need_refused, need_plan, r, e]
  refine ⟨fun a => by tauto, fun a => ?_⟩
  have : 0 < max (readyOf c f) after.val + 1 := by omega
  tauto
theorem loose_effect {ring count v U r} (h : May c (.loose ring count v U r)) : let a := loose ring count v U r c
    ∃ op, Made c a.2 a.1.2 ⟨ring, count, 0#usize, 0#u32, false, slotOf c ring, true, op⟩ ∧ Reads a.2.plan a.1.2.val .Mask .All ∧
      Placed c a.2 a.1.1.val { bare r (.Loose v) ring count U with mask := some a.1.2 } ∧
      (a.2.refused = false ↔ c.refused = false ∧ (ring = .K ∨ ring = .F) ∧ v.val ∈ allTargets c.plan ∧ Panel c U True ∧ c.slot.val = 0 ∧
        0 < count.val ∧ 0 < r.val ∧ Within U c.plan.parties.preparers) := by
  obtain ⟨n, hs, -⟩ := h.sound
  have m := made_last hs (c' := (loose ring count v U r c).2) (x := drawnNode c .Mask .All ring count true) rfl fun s a =>
    (mem_steps_snoc hs a).imp_right fun e => by rw [e]; rfl
  refine ⟨_, m, reads_drawn hs m.node rfl, placed_word hs rfl, ?_⟩
  simp only [loose, addStep_refused, drawn_refused, need_refused, bare, drawn_parties, need_plan, Admits]
  refine ⟨fun a => by tauto, fun a => ?_⟩
  have : U.val ≠ 0 := fun z => by have := a.2.2.2.1; simp [Panel, card, z, members] at this
  tauto
theorem sum_effect {U count r} (h : May c (.sum U count r)) : let a := sum U count r c
    Told c a.2 a.1.2 ⟨.Residue, count, r, false⟩ ∧ Placed c a.2 a.1.1.val { bare r .Sum .Residue count U with «public» := some a.1.2 } ∧
      (a.2.refused = false ↔ c.refused = false ∧ 0 < count.val ∧ 0 < r.val ∧ U.val ≠ 0 ∧ Within U c.plan.parties.preparers) := by
  obtain ⟨n, hs, -⟩ := h.sound
  refine ⟨told_last hs rfl, placed_word hs rfl, ?_⟩
  simp only [sum, told_refused, bare]; tauto
theorem cut_effect {U count k r} (h : May c (.cut U count k r)) : let a := cut U count k r c
    ∃ g : Usize, g.val = count.val / max k.group.val 1 * card U ∧ Told c a.2 a.1.2.1 ⟨.Residue, count, r, false⟩ ∧
      Told c a.2 a.1.2.2 ⟨.Bit, g, r, false⟩ ∧
      Placed c a.2 a.1.1.val { bare r (.Cut k) .Residue count U with «public» := some a.1.2.1, voids := some a.1.2.2 } ∧
      (a.2.refused = false ↔ c.refused = false ∧ (0 < k.group.val ∧ k.group.val ∣ count.val ∧ 0 < k.kept.val ∧ k.kept.val ≤ k.bits.val ∧
        k.bits.val ≤ 13 ∧ k.offset.val < 2 ^ 13) ∧ 0 < count.val ∧ 0 < r.val ∧ U.val ≠ 0 ∧ Within U c.plan.parties.preparers) := by
  obtain ⟨n, hs, hc⟩ := h.sound
  simp only [Call.cost] at hc
  have := hs.publics_lt
  have g : count.val / max k.group.val 1 * card U ≤ count.val * 32 :=
    Nat.mul_le_mul (Nat.div_le_self ..) (Proof.members_le _)
  have l := snoc_val (v := c.plan.publics) ⟨.Residue, count, r, false⟩ (by omega)
  have e : (cut U count k r c).2.plan.publics.val = (c.plan.publics.val ++ [⟨.Residue, count, r, false⟩]) ++
      [⟨.Bit, word (count.val / max k.group.val 1 * card U), r, false⟩] := by
    rw [← l]; exact snoc_val (v := snoc c.plan.publics ⟨.Residue, count, r, false⟩) _ (by rw [l]; simp; omega)
  have a : (cut U count k r c).1.2.1.val = c.plan.publics.val.length := word_val (n := c.plan.publics.val.length) (by omega)
  have b : (cut U count k r c).1.2.2.val = c.plan.publics.val.length + 1 := by
    show (word (snoc c.plan.publics ⟨.Residue, count, r, false⟩).val.length).val = _
    rw [l, List.length_append, List.length_singleton, word_val (by omega)]
  refine ⟨word _, word_val (by omega), ?_, ?_, placed_word hs rfl, ?_⟩
  · rw [Told, a, shown, e]; simp
  · rw [Told, b, shown, e]; simp
  · simp only [cut, addStep_refused, addShown_refused, need_refused, bare, addShown_parties, need_plan]; tauto
theorem claim_effect {f} (_h : May c (.claim f)) :
    (claim f c).refused = false ↔ c.refused = false ∧ Shaped c f ∧ (head c f).ring = .Bit ∧ (knownBy c f).val ≠ 0 ∧ Starred c f := by
  simp [claim]
theorem tie_effect {w} (h : May c (.tie w)) : let a := tie w c
    a.1.val = c.plan.ties.val.length ∧ a.2.plan.ties.val.length = a.1.val + 1 ∧ sides a.2.plan a.1.val = [w.val] ∧
      tied a.2.plan a.1.val = (wire c w).count.val ∧ a.2.plan.numbers = c.plan.numbers ∧ a.2.plan.factors = c.plan.factors ∧
      a.2.plan.factors_ready = c.plan.factors_ready ∧
      (a.2.refused = false ↔ c.refused = false ∧ (wire c w).ring = .Residue ∧ (wire c w).slot.val = 0) := by
  obtain ⟨n, hs, -⟩ := h.sound
  have := hs.small
  have := hs.lengths.2.2.1
  have e : (tie w c).2.plan.ties.val = c.plan.ties.val ++ [vec [w]] := snoc_val _ (by omega)
  have a : (tie w c).1.val = c.plan.ties.val.length := word_val (by omega)
  have s : sides (tie w c).2.plan (tie w c).1.val = [w.val] := by rw [sides, a, e, getElem!_snoc, vec_val (by simp)]; rfl
  refine ⟨a, by simp [a, e], s, ?_, rfl, rfl, rfl, need_refused ..⟩
  rw [tied, s]; simp; rfl
theorem factors_effect {count r} (h : May c (.factors count r)) : let a := factors count r c
    ∃ s : Usize, a.1 = .Given s ∧ s.val = c.plan.factors.val.length ∧ a.2.plan.factors.val = c.plan.factors.val ++ [count] ∧
      a.2.plan.factors_ready.val = max c.plan.factors_ready.val r.val ∧ a.2.plan.ties = c.plan.ties ∧ a.2.plan.numbers = c.plan.numbers ∧
      a.2.refused = c.refused := by
  obtain ⟨n, hs, hc⟩ := h.sound
  simp only [Call.cost] at hc
  have := hs.lengths.2.2.2.1
  have := hs.factors.1
  exact ⟨_, rfl, word_val (by omega), snoc_val _ (by omega), word_val (by omega), rfl, rfl, rfl⟩
theorem numbers_effect {j bits by'} (h : May c (.numbers j bits by')) : let a := numbers j bits by' c
    (∃ v : alloc.vec.Vec _, v.val = bits ∧ a.plan.numbers.val = c.plan.numbers.val ++ [⟨j, countOf c by', v, by', 0#usize⟩]) ∧
      a.plan.ties = c.plan.ties ∧ a.plan.factors = c.plan.factors ∧ a.plan.factors_ready = c.plan.factors_ready := by
  obtain ⟨n, hs, hc⟩ := h.sound
  simp only [Call.cost] at hc
  have := hs.numbers_le
  exact ⟨⟨vec bits, vec_val (by omega), snoc_val _ (by omega)⟩, rfl, rfl, rfl⟩

end Refine.SeedEngine.Batch.Build
