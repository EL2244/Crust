import Refine.SeedEngine.Proof.Full.Rules.Drawn
/-! # New places keep Core -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card addNode addShown addStep addLine told bare knows one word_val vec_val snoc_val vec_nil need_refused)
variable [M : Mode] {c d : Program} {n : ℕ}

/-- What a place brings along before its mask and reply are set. -/
structure Plainly (c : Program) (s : Step) : Prop where
  ring : WireRing s.ring ∧ (ShortRing s.ring → s.kind = .Kept ∨ s.kind = .Open ∨ ∃ j, s.kind = .Note j)
  count : s.count.val < cap
  bare : s.mask = none ∧ s.out = none ∧ s.also.val = [] ∧ s.voids = none
  slot : s.slot.val < c.plan.terms.slots.val
  dot : ∀ d ∈ s.dot, DotFits c.plan s.ring d ∧ s.count.val = d.rows.val * d.cols.val * d.outer.val ∧
    (∃ f ∈ s.form, f.products.val = [] ∧ f.star = none) ∧ (s.inner = none → SideOk c.plan s.ring d d.right)
  inner : (∀ e ∈ s.inner, s.dot.isSome ∧ s.ring = .Short ∧ DotFits c.plan .Short e ∧ SideOk c.plan .Short e e.right) ∧
    (c.plan.run = false → s.inner = none)
  parts : s.parts.val.length < 32 ∧ ∀ a ∈ s.parts.val, s.kind = .Open ∧ s.packed = none ∧ s.form.isSome ∧ LaneRing s.ring ∧
    IsWire c.plan a.val s.ring s.count.val ∧ (node c.plan a.val).ready.val < s.round.val
  form : ∀ f ∈ s.form, FormOk c.plan f s.ring s.count.val ∧ (s.dot = none → formWires f ≠ []) ∧
    ∀ w ∈ reads f ++ dotWires s, w < c.plan.nodes.val.length ∧ (node c.plan w).ready.val < s.round.val
  packed : ∀ k ∈ s.packed, k = s.slot ∧ 1 < c.plan.terms.slots.val ∧ s.senders.val = preparers c.plan ∧ s.form.isSome ∧
    (LaneRing s.ring ∨ Build.Binary s.ring) ∧ (s.kind = .Kept ∨ s.kind = .Open)
  wide : ¬ Served s.ring → c.plan.firm.isSome ∧ (s.kind = .Kept ∨ s.kind = .Open) ∧ (s.form = none ↔ ∃ n, s.ring = .L n)
  span : ∀ F ∈ fixedOf c.plan, ∀ k ∈ s.packed, c.plan.run = true ∨ 1 < F.1.val ∧ k.val < F.1.val
  early : ∀ e ∈ s.inner, (e.outer.val = 1 ∧ ∃ L a, s.dot = some (outerDot L e a) ∧ s.form = some (lone (some a))) ∧ s.packed = none
  formless : s.form = none → s.kind = .Kept ∨ s.kind = .Open → Whole s.ring ∨ (∃ n, s.ring = .L n) ∧
    (s.kind = .Open → ∃ w < c.plan.nodes.val.length, (node c.plan w).ring = s.ring)
theorem Plainly.wider {s : Step} (x : Plainly c s) (W : Wider c.plan d.plan) : Plainly d s :=
  ⟨x.ring, x.count, x.bare, W.terms ▸ x.slot, fun e he => let y := x.dot e he; ⟨W.dotFits y.1, y.2.1, y.2.2.1, fun i => W.sideOk (y.2.2.2 i)⟩,
    ⟨fun e he => let y := x.inner.1 e he; ⟨y.1, y.2.1, W.dotFits y.2.2.1, W.sideOk y.2.2.2⟩, W.run ▸ x.inner.2⟩,
    ⟨x.parts.1, fun a ha => let y := x.parts.2 a ha; ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, W.isWire y.2.2.2.2.1, W.ready y.2.2.2.2.1.1 ▸ y.2.2.2.2.2⟩⟩,
    fun f hf => let y := x.form f hf; ⟨W.formOk y.1, y.2.1, fun w hw => ⟨(y.2.2 w hw).1.trans_le W.nodes, W.ready (y.2.2 w hw).1 ▸ (y.2.2 w hw).2⟩⟩,
    fun k hk => by rw [W.terms, W.preparers]; exact x.packed k hk, W.isSome ▸ x.wide, W.firm ▸ W.run ▸ x.span, x.early,
    fun a b => (x.formless a b).imp id fun y => ⟨y.1, fun o => let ⟨w, z, e⟩ := y.2 o; ⟨w, z.trans_le W.nodes, (W.fields z).1.trans e⟩⟩⟩
theorem Plainly.formRing {s : Step} (x : Plainly c s) {f} (e : s.form = some f) : FormRing s.ring :=
  x.ring.1.resolve_right fun ⟨_, k, y, _⟩ => by
    have := (x.wide (by simp [y, Served, PlainRing])).2.2.2 ⟨k, y⟩
    cases e.symm.trans this
theorem plainly_wide (g : Core c) (round : Usize) {kind : Kind} {ring : Ring} {count : Usize} (U : U32) (hr : WireRing ring)
    (hk : ShortRing ring → kind = .Kept ∨ kind = .Open ∨ ∃ j, kind = .Note j) (hc : count.val < cap)
    (hw : ¬ Served ring → c.plan.firm.isSome ∧ (kind = .Kept ∨ kind = .Open) ∧ ∃ n, ring = .L n)
    (hf : kind = .Kept ∨ kind = .Open → Whole ring ∨ (∃ n, ring = .L n) ∧
      (kind = .Open → ∃ w < c.plan.nodes.val.length, (node c.plan w).ring = ring)) : Plainly c (bare round kind ring count U) :=
  ⟨⟨hr, hk⟩, hc, ⟨rfl, rfl, vec_nil, rfl⟩, lt_of_le_of_lt (Nat.zero_le _) g.slot, nofun, ⟨nofun, fun _ => rfl⟩,
    ⟨by simp [bare], by simp [bare]⟩, nofun, nofun, fun x => ⟨(hw x).1, (hw x).2.1, iff_of_true rfl (hw x).2.2⟩, fun _ _ => nofun, nofun, fun _ => hf⟩
theorem plainly_bare (g : Core c) (round : Usize) {kind : Kind} {ring : Ring} {count : Usize} (U : U32) (hr : Served ring)
    (hk : ShortRing ring → kind = .Kept ∨ kind = .Open ∨ ∃ j, kind = .Note j) (hc : count.val < cap)
    (hf : kind = .Kept ∨ kind = .Open → Whole ring := by nofun) : Plainly c (bare round kind ring count U) :=
  plainly_wide g round U hr.wire hk hc (absurd hr) fun x => .inl (hf x)
/-- The rules on a place t that adds masks, wires and a reply to s. -/
theorem Plainly.fits {s t : Step} (x : Plainly d s) {p : ℕ} (e : step d.plan p = t)
    (et : t = { s with mask := t.mask, out := t.out, «public» := t.public, also := t.also, voids := t.voids })
    (ok : 0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧ Within s.senders d.plan.parties.preparers)
    (h1 : t.also.val.length < 32 ∧ ∀ a ∈ t.also.val, s.kind = .Kept ∧ LaneRing s.ring ∧ IsWire d.plan a.1.val s.ring s.count.val ∧
      IsWire d.plan a.2.val s.ring s.count.val ∧ (∃ r i, (node d.plan a.1.val).op = .Drawn r i) ∧ (node d.plan a.2.val).op = .Shown ∧
      (node d.plan a.2.val).ready = s.round)
    (h2 : ∀ a ∈ t.mask, IsWire d.plan a.val s.ring s.count.val ∧
      ((∃ r i, (node d.plan a.val).op = .Drawn r i) ∨ ∃ b, (node d.plan a.val).op = .Low b) ∧ (¬ Served s.ring → ¬ FromSmall d.plan a.val))
    (h3 : ∀ o ∈ t.out, IsWire d.plan o.val s.ring s.count.val)
    (h4 : ∀ u ∈ t.public, IsShown d.plan u.val s.ring s.count.val ∧ (shown d.plan u.val).ready = s.round)
    (h5 : ∀ v ∈ t.voids, ∃ k, s.kind = .Cut k)
    (h6 : let masked := ∃ a o u, t.mask = some a ∧ t.out = some o ∧ t.public = some u ∧ (node d.plan o.val).op = .Shown ∧
        (node d.plan o.val).ready = s.round
      let open' := t.mask = none ∧ t.out = none ∧ t.public.isSome
      match s.kind with
      | .Input j => j.val < 32 ∧ s.senders.val = 2 ^ j.val ∧ s.form = none ∧ masked
      | .Note j => j.val < 32 ∧ s.senders.val = 2 ^ j.val ∧ s.form = none ∧
          (s.ring = .Residue ∨ s.ring = .Short ∨ s.ring = .Bit ∧ ∃ F ∈ fixedOf d.plan, p ∈ nats F.2.2.val) ∧ open'
      | .Kept => masked ∧ (s.form = none → s.ring ≠ .Bit)
      | .Open => open' ∧ (s.form = none → s.ring ≠ .Bit)
      | .Loose v => v.val ∈ allTargets d.plan ∧ (s.ring = .K ∨ s.ring = .F) ∧ s.form = none ∧ t.mask.isSome ∧ t.out = none ∧ t.public = none
      | .Sum => s.ring = .Residue ∧ s.form = none ∧ open'
      | .Cut k => s.ring = .Residue ∧ s.form = none ∧ open' ∧ 0 < k.group.val ∧ k.group.val ∣ s.count.val ∧ 0 < k.kept.val ∧
          k.kept.val ≤ k.bits.val ∧ k.bits.val ≤ 13 ∧ k.offset.val < 2 ^ 13 ∧
          ∃ v ∈ t.voids, IsShown d.plan v.val .Bit (s.count.val / k.group.val * (members s.senders.val).card))
    (h7 : (∀ a ∈ t.mask, ∀ o ∈ t.out, a.val < o.val) ∧ ∀ a ∈ t.also.val, a.1.val < a.2.val)
    (h8 : ∀ u ∈ t.public, (shown d.plan u.val).given = false ∧ ∀ q < p, ∀ v ∈ (step d.plan q).public, v.val < u.val) : Fits d.plan p := by
  refine ⟨by rw [e, et]; exact x.ring.1, fun v b hv hb => ?_, by rw [e]; exact h7,
    by rw [e]; exact fun u hu => ⟨(h4 u hu).1.1, h8 u hu⟩, by rw [e, et]; exact ⟨x.early, fun a b => (x.formless a b).imp id (·.1)⟩, ?_,
    fun F hF => ⟨by rw [e, et]; exact x.span F hF, ?_⟩⟩
  rotate_left
  · rw [e, et]
    intro k (y : s.ring = .L k)
    obtain ⟨-, w2, w3⟩ := x.wide (by simp [y, Served, PlainRing])
    rcases w2 with o | o
    · simp only [o] at h6
      obtain ⟨a, _, _, z, -⟩ := h6.1
      exact ⟨_, (h2 a z).1.1, (h2 a z).1.2.1⟩
    · exact ((x.formless (w3.2 ⟨k, y⟩) (.inr o)).resolve_left (by simp [y, Whole])).2 o
  · rw [e, et]
    intro j k1 k2
    simp only [show s.kind = .Note j from k1] at h6
    rcases h6.2.2.2.1 with y | y | ⟨-, G, hG, y⟩
    · cases y.symm.trans k2
    · cases y.symm.trans k2
    · rwa [Option.mem_unique hF hG]
  unfold StepOk
  rw [show step (tuned d.plan v b) p = t from e]
  rw [e] at hv hb
  generalize t.mask = a1 at *
  generalize t.out = a2 at *
  generalize t.public = a3 at *
  generalize t.also = a4 at *
  generalize t.voids = a5 at *
  subst et
  have some : (tuned d.plan v b).firm.isSome = d.plan.firm.isSome := Option.isSome_map ..
  refine ⟨?_, ok.2.1, x.count, ok.1, hv, ok.2.2.1, ok.2.2.2, x.slot, x.dot, x.inner.1, x.parts, h1,
    fun a ha => ⟨(h2 a ha).1, (h2 a ha).2.1⟩, h3, h4, fun f hf => ⟨(x.form f hf).1, (x.form f hf).2.1, fun w hw => ((x.form f hf).2.2 w hw).2⟩,
    fun k hk => let y := x.packed k hk; ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1,
      y.2.2.2.2.1.elim (·.imp id (.imp id .inr)) fun z => .inr (.inr (.inl z)), y.2.2.2.2.2⟩, h5, ?_⟩
  · by_cases z : Served s.ring
    · exact z.imp id fun y => .inr ⟨y, x.ring.2 y⟩
    obtain ⟨w1, w2, w3⟩ := x.wide z
    refine .inr (.inl ⟨(x.ring.1.ok.resolve_left fun y => z (.inl y)).resolve_right fun y => z (.inr y), w2, w3.trans ?_,
      fun _ => .inr (.inr (some ▸ w1)), fun a ha => (h2 a ha).2.2 z, fun n y => by rw [bits_tuned, if_pos w1, hb n y]⟩)
    rcases x.ring.1 with (y | ⟨-, k, y, -⟩) | ⟨-, k, y, -⟩
    · exact absurd y z
    all_goals simp [y]
  · revert h6
    cases s.kind <;> dsimp only <;> intro h6 <;> try exact h6
    exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1.imp id (.imp id fun ⟨y, F, hF, _⟩ => ⟨y, by rw [some, ← fixed_some, hF]; rfl⟩), h6.2.2.2.2⟩

variable (h : Firm c n) (g : Core c)
include h g
theorem Core.told {s : Step} (x : Plainly c s) (ok : (told s c).2.refused = false)
    (hk : (∃ j, s.kind = .Note j ∧ j.val < 32 ∧ s.senders = one j ∧ s.form = none ∧
      (s.ring = .Residue ∨ s.ring = .Short ∨ s.ring = .Bit ∧ ∃ F ∈ fixedOf c.plan, c.plan.steps.val.length ∈ nats F.2.2.val)) ∨
      s.kind = .Open ∧ (s.form = none → s.ring ≠ .Bit) ∨ s.kind = .Sum ∧ s.ring = .Residue ∧ s.form = none) : Core (told s c).2 := by
  obtain ⟨a, -, k⟩ := told_appends h s
  have := h.room
  have l := a.lengths
  have wp : (word c.plan.publics.val.length).val = _ := word_val (by omega)
  have sh : Batch.shown (Build.told s c).2.plan c.plan.publics.val.length = _ := a.shown_new 0
  obtain ⟨b1, b2, b3, b4⟩ := x.bare
  refine g.append a (fun _ _ _ => by simp only [List.length_nil] at l; omega) (by simpa using x.ring.1) (fun p h1 h2 => ?_)
    (by simp [spent, toldStep, b1, b3]) (g.regions.same a.wider rfl) (by simpa [toldStep] using x.inner.2)
  obtain rfl : p = c.plan.steps.val.length := by simp only [List.length_singleton] at l; omega
  refine (x.wider a.wider).fits (t := toldStep c s) (a.step_new 0) rfl (k.1 ok).2 (by simp [toldStep, b3]) (by simp [toldStep, b1])
    (by simp [toldStep, b2]) ?_ (by simp [toldStep, b4]) ?_ (by simp [toldStep, b1, b3]) ?_
  · rintro _ ⟨⟩
    rw [IsShown, wp, sh]
    exact ⟨⟨by simp only [List.length_singleton] at l; omega, rfl, rfl, fun y => by cases y.1⟩, rfl⟩
  · rcases hk with ⟨j, e, y1, y2, y3, y4⟩ | ⟨e, y⟩ | ⟨e, y1, y2⟩ <;> simp only [e]
    · exact ⟨y1, y2 ▸ one_pow y1, y3, y4, b1, b2, rfl⟩
    · exact ⟨⟨b1, b2, rfl⟩, y⟩
    · exact ⟨y1, y2, b1, b2, rfl⟩
  · rintro _ ⟨⟩
    rw [wp, sh]
    exact ⟨rfl, fun q hq v hv => (h.steps _ (mem_get hq)).2.2.2.2.2 v (a.wider.step hq ▸ hv :)⟩
omit g in
/-- The masks and the wires of a place with masks. -/
theorem masked_nodes (s : Step) (family : Family) (known also : U32) (hm : n + room s.ring s.count.val < 2 ^ 32) {i : ℕ}
    (hi : i < (listed also.val).length + 1) : let P := (maskedIn s family known also c).2.plan; let k := (listed also.val).length + 1
    P.nodes.val.length = c.plan.nodes.val.length + k + k ∧
    node P (c.plan.nodes.val.length + i) = ⟨s.ring, s.count, 0#usize, knows c family, false, (slotsOf c s.ring also)[i]!, false,
      .Drawn (word (spot c .Mask family s.ring also + i)) (offset c .Mask family s.ring also)⟩ ∧
    node P (c.plan.nodes.val.length + k + i) = ⟨s.ring, s.count, s.round, known, false, (slotsOf c s.ring also)[i]!, false, .Shown⟩ := by
  obtain ⟨a, -⟩ := maskedIn_appends h s family known also hm
  have l := drawnNodes_length (c := c) .Mask family s.ring s.count also false
  refine ⟨by rw [a.lengths.1, List.length_append, l, shownNodes, List.length_map, slotsOf_length, ← Nat.add_assoc], ?_, ?_⟩
  · rw [a.node_new, get_left _ (l ▸ hi), drawnNodes_get _ _ _ _ _ _ hi]
  · rw [Nat.add_assoc, a.node_new, ← l, get_right, shownNodes, getElem!_pos _ i (by simpa [slotsOf_length] using hi),
      getElem!_pos (slotsOf c s.ring also) i (by simpa [slotsOf_length] using hi), List.getElem_map]
theorem Core.maskedIn {s : Step} (family : Family) (known also : U32) (x : Plainly c s) (hm : n + room s.ring s.count.val < 2 ^ 32)
    (ha : ∀ a ∈ listed also.val, a < c.plan.terms.slots.val ∧ s.kind = .Kept ∧ LaneRing s.ring)
    (ok : (maskedIn s family known also c).2.refused = false)
    (hk : (∃ j, s.kind = .Input j ∧ j.val < 32 ∧ s.senders = one j ∧ known = one j ∧ s.form = none) ∨
      s.kind = .Kept ∧ known = 0#u32 ∧ (s.form = none → s.ring ≠ .Bit)) (hz : Drawsafe s.ring family also) :
    Core (maskedIn s family known also c).2 := by
  obtain ⟨a, -, er, k⟩ := maskedIn_appends h s family known also hm
  obtain ⟨a0, -, k0, -⟩ := drawnIn_appends h .Mask family s.ring s.count also false hm
  have g0 := g.drawnIn h .Mask family x.ring.1 s.count also false hm x.count (fun y hy => (ha y hy).1) (k0.2 (k.1 ok).1) hz
  have un := (drawn_region h g .Mask family s.ring s.count also false hm (i := 0) (by omega)).2
  unfold region at un
  rw [← er] at un
  have fr := (drawn_from h g .Mask family s.ring s.count also false hm).1
  have nd := fun i hi => masked_nodes h s family known also hm (i := i) hi
  obtain ⟨m1, m2, m3⟩ := maskedStep_lists h s also
  have := h.room
  have l := a.lengths
  have l0 := a0.lengths.1
  rw [drawnNodes_length] at l0
  have few : (listed also.val).length < 32 := by
    have := (Proof.listed_nodup also.val).length_le_of_subset (l₂ := List.range c.plan.terms.slots.val)
      fun y hy => List.mem_range.2 (ha y hy).1
    have := h.slots_le.1
    simp only [List.length_range] at *
    omega
  have wp : (word c.plan.publics.val.length).val = _ := word_val (by omega)
  have sh : Batch.shown (Full.maskedIn s family known also c).2.plan c.plan.publics.val.length = _ := a.shown_new 0
  replace k := k.1 ok
  clear ok k0
  dsimp only at nd
  generalize (Full.maskedIn s family known also c).2 = d at *
  generalize (Full.drawnIn .Mask family s.ring s.count also false c).2 = d0 at *
  have st0 : d0.plan.steps.val = c.plan.steps.val := by simpa using a0.steps
  have pu0 : d0.plan.publics.val = c.plan.publics.val := by simpa using a0.publics
  obtain ⟨b, eb⟩ : ∃ b, b = c.plan.nodes.val.length := ⟨_, rfl⟩
  obtain ⟨K, hk'⟩ : ∃ k, k = (listed also.val).length + 1 := ⟨_, rfl⟩
  rw [← eb, ← hk'] at nd m1 m2 m3 fr l0
  have ln := (nd 0 (by omega)).1
  have W : Wider d0.plan d.plan := ⟨a.wider.terms.trans a0.wider.terms.symm, a.wider.parties.trans a0.wider.parties.symm,
    a.wider.run.trans a0.wider.run.symm, by omega, fun w hw => by
    unfold node; rw [a.nodes, ← List.append_assoc, ← a0.nodes, get_left _ hw], st0 ▸ a.wider.steps, pu0 ▸ a.wider.publics, er ▸ le_rfl,
    fun r _ => by unfold region; rw [er]; exact ⟨rfl, le_rfl, rfl⟩, a.wider.firm.trans a0.wider.firm.symm⟩
  have w1 (i) (hi : i < K) : IsWire d.plan (word (b + i)).val s.ring s.count.val ∧ ∃ r j, (node d.plan (word (b + i)).val).op = .Drawn r j := by
    rw [IsWire, word_val (by omega), (nd i hi).2.1]; exact ⟨⟨by omega, rfl, rfl⟩, _, _, rfl⟩
  have w2 (i) (hi : i < K) : IsWire d.plan (word (b + K + i)).val s.ring s.count.val ∧ (node d.plan (word (b + K + i)).val).op = .Shown ∧
      (node d.plan (word (b + K + i)).val).ready = s.round := by
    rw [IsWire, word_val (by omega), (nd i hi).2.2]; exact ⟨⟨by omega, rfl, rfl⟩, rfl, rfl⟩
  have mem : maskedStep c s also ∈ d.plan.steps.val := a.steps ▸ List.mem_append_right _ (List.mem_singleton_self _)
  refine g0.wider (T := [maskedStep c s also]) W (st0 ▸ a.steps) (by rw [a.modes.1, a0.wider.terms]; exact g.slot) (fun w h1 h2 => ?_) (fun u hu => ?_) (fun p h1 h2 => ?_) ⟨?_, ?_⟩
    (g0.regions.same W er) (fun y hy => (g.checks y (a.same.2.2.2.2.2.2.2.2.1 ▸ hy)).trans a.wider.nodes) (fun y => ?_)
    fun y hy => (g.tallied y (a.tallies ▸ hy)).trans a.wider.nodes
  · obtain ⟨i, rfl⟩ : ∃ i, w = b + K + i := ⟨w - (b + K), by omega⟩
    have e := (nd i (by omega)).2.2
    refine ⟨?_, fun G y o => (by rw [e] at o; cases o), fun _ => ⟨_, mem, m2 ▸ List.mem_range'_1.2 (by omega), fun j _ y => ?_⟩⟩
    · unfold NodeOk
      simp only [e]
      exact ⟨x.ring.1.ok, k.2.2.1, x.count, a.wider.terms ▸ g.slotsOf_lt _ (fun y hy => (ha y hy).1) (by omega), trivial⟩
    · rw [Knows, e] at y
      rcases hk with ⟨i, y1, y2, -, rfl, -⟩ | ⟨-, rfl, -⟩
      · exact ⟨i, y1, (one_bit y2 y).symm⟩
      · simp at y
  · rw [a.publics] at hu
    exact (List.mem_append.1 hu).elim (g.publics u) fun y => List.mem_singleton.1 y ▸ x.ring.1
  · obtain rfl : p = c.plan.steps.val.length := by
      rw [st0] at h1
      simp only [List.length_singleton] at l; omega
    refine (x.wider a.wider).fits (t := maskedStep c s also) (a.step_new 0) rfl (a.wider.parties ▸ k.2) ⟨by rw [m3]; simp; omega, fun y hy => ?_⟩
      ?_ ?_ ?_ (by simp [maskedStep, x.bare.2.2.2]) ?_ ⟨?_, fun y hy => ?_⟩ ?_
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (m3 ▸ hy)
      have hi := List.mem_range'_1.1 hi
      have z := ha _ (mem_get (l := listed also.val) (i := 0) (by omega))
      exact ⟨z.2.1, z.2.2, (w1 i (by omega)).1, (w2 i (by omega)).1, (w1 i (by omega)).2, (w2 i (by omega)).2⟩
    · rintro _ ⟨⟩
      refine ⟨eb ▸ (w1 0 (by omega)).1, .inl (eb ▸ (w1 0 (by omega)).2), fun _ ⟨r, i, y1, y2⟩ => ?_⟩
      rw [← eb, word_val (by omega), show b = b + 0 from rfl, (nd 0 (by omega)).2.1] at y1
      obtain ⟨rfl, -⟩ := Op.Drawn.inj y1
      have := unitOf_wire x.ring.1
      rw [un.1] at y2
      unfold region at y2
      rw [← un.2.2.2.1, y2] at this
      simp [Numbered] at this
    · rintro _ ⟨⟩; exact eb ▸ hk' ▸ (w2 0 (by omega)).1
    · rintro _ ⟨⟩
      rw [IsShown, wp, sh]
      exact ⟨⟨by simp only [List.length_singleton] at l; omega, rfl, rfl, fun y => by cases y.1⟩, rfl⟩
    · have mk := (w2 0 (by omega)).2
      rw [eb, hk'] at mk
      rcases hk with ⟨j, e, y1, y2, -, y3⟩ | ⟨e, -, y⟩ <;> simp only [e]
      · exact ⟨y1, y2 ▸ one_pow y1, y3, _, _, _, rfl, rfl, rfl, mk⟩
      · exact ⟨⟨_, _, _, rfl, rfl, rfl, mk⟩, y⟩
    · rintro _ ⟨⟩ _ ⟨⟩
      rw [← eb, ← hk', word_val (by omega), word_val (by omega)]; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (m3 ▸ hy)
      have hi := List.mem_range'_1.1 hi
      rw [word_val (by omega), word_val (by omega)]; omega
    · rintro _ ⟨⟩
      rw [wp, sh]
      exact ⟨rfl, fun q hq v hv => (h.steps _ (mem_get hq)).2.2.2.2.2 v (a.wider.step hq ▸ hv :)⟩
  · rw [List.flatMap_singleton]
    have : (nats (spent (maskedStep c s also))).Nodup := m1 ▸ List.nodup_range'
    exact List.Nodup.of_map _ this
  · intro t ht y hy
    obtain rfl := List.mem_singleton.1 ht
    have : y.val ∈ nats (spent (maskedStep c s also)) := List.mem_map_of_mem hy
    have r := List.mem_range'_1.1 (m1 ▸ this)
    obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le r.1
    refine ⟨by omega, e ▸ .inl (W.from (by omega) (g0.nodes _ (by omega)) (fr i (by omega))), fun t ht z => ?_⟩
    have := (g.masks.2 t (st0 ▸ ht) y z).1
    omega
  · replace y := a0.wider.run.symm.trans y
    obtain ⟨y1, y2, y3, -⟩ := g.batch y
    exact ⟨a.modes.2.2.2.1.trans y1, a.same.2.2.2.2.2.2.2.2.1 ▸ y2, a.modes.2.2.2.2 ▸ y3, by simpa [maskedStep] using x.inner.2 y⟩

end Refine.SeedEngine.Batch.Full
