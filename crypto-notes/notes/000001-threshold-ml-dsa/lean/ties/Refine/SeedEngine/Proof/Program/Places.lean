import Refine.SeedEngine.Proof.Program.Rules
/-! # The rules on places -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

section
variable {c c' : Program} {n : ℕ} (h : Sound c n) (g : Core c)
include h g
/-- What a place brings along before its mask and reply are set. -/
structure Plainly (c : Program) (s : Step) : Prop where
  ring : RingOk s.ring
  bare : s.dot = none ∧ s.inner = none ∧ s.parts.val = [] ∧ s.also.val = [] ∧ s.voids = none
  slot : s.slot.val < c.plan.terms.slots.val
  form : ∀ f ∈ s.form, FormOk c.plan f s.ring s.count.val ∧ formWires f ≠ [] ∧ ∀ w ∈ reads f, (node c.plan w).ready.val < s.round.val
  packed : ∀ k ∈ s.packed, k = s.slot ∧ 1 < c.plan.terms.slots.val ∧ s.senders.val = preparers c.plan ∧ s.form.isSome ∧
    (s.ring = .Bit ∨ s.ring = .Residue ∨ ∃ n, s.ring = .Z n) ∧ (s.kind = .Kept ∨ s.kind = .Open)
  wide : PlainRing s.ring ∨ (s.kind = .Kept ∨ s.kind = .Open) ∧ (s.form = none ↔ Inner s.ring) ∧
    (s.packed = none → s.slot.val = 0 ∨ s.kind = .Open ∧ ∃ n, s.ring = .L n)
omit h g in
theorem Plainly.wider {c' : Program} {s : Step} (x : Plainly c s) (W : Wider c.plan c'.plan) : Plainly c' s :=
  ⟨x.ring, x.bare, W.terms ▸ x.slot, fun f hf => ⟨W.formOk (x.form f hf).1, (x.form f hf).2.1, fun w hw => by
    rw [(W.fields ((x.form f hf).1.reads_lt hw)).2.2.1]; exact (x.form f hf).2.2 w hw⟩, fun k hk => by
    unfold preparers; rw [W.terms, W.parties]; exact x.packed k hk, x.wide⟩
omit g in
theorem plainly_bare (round : Usize) (kind : Kind) {ring : Ring} (count : Usize) (U : U32) (hr : PlainRing ring) :
    Plainly c (bare round kind ring count U) :=
  ⟨.inl hr, ⟨rfl, rfl, vec_nil, vec_nil, rfl⟩, lt_of_le_of_lt (Nat.zero_le _) h.slot, fun _ e => (by cases e), fun _ e => (by cases e), .inl hr⟩
omit g in
/-- The places of the check, in any check ring. -/
theorem plainly_whole (round : Usize) {kind : Kind} (hk : kind = .Kept ∨ kind = .Open) {ring : Ring} (count : Usize) (U : U32)
    (hr : RingOk ring) (hw : PlainRing ring ∨ Inner ring) : Plainly c (bare round kind ring count U) :=
  ⟨hr, ⟨rfl, rfl, vec_nil, vec_nil, rfl⟩, lt_of_le_of_lt (Nat.zero_le _) h.slot, fun _ e => (by cases e), fun _ e => (by cases e),
    hw.imp id fun y => ⟨hk, iff_of_true rfl y, fun _ => .inl rfl⟩⟩
omit h g in
theorem Plainly.first {P : Plan} {s t : Step} (x : Plainly c s) (e : t.ring = s.ring ∧ t.kind = s.kind ∧ t.form = s.form ∧ t.packed = s.packed ∧
    t.slot = s.slot) (hm : ∀ a ∈ t.mask, ¬ FromSmall P a.val) (hb : ∀ n, t.ring = .L n → n.val = checkBits P ∧
      (t.slot.val ≠ 0 → ∃ F ∈ P.folds.val, F.by_slot.val ≠ [])) :
    PlainRing t.ring ∨ WideStep P t := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  rcases x.ring with y | y
  · exact .inl (e1 ▸ y)
  · refine x.wide.imp (e1 ▸ ·) fun z => ⟨e1 ▸ y, e2 ▸ z.1, ?_, fun a => ?_, hm, fun n a => (hb n a).1⟩
    · rw [e1, e3]; exact z.2.1
    · by_cases o : t.slot.val = 0
      · exact .inl o
      · obtain ⟨k, n, r⟩ := (z.2.2 (e4 ▸ a)).resolve_left (e5 ▸ o)
        exact .inr (.inl ⟨⟨e2 ▸ k, n, e1 ▸ r⟩, (hb n (e1 ▸ r)).2 o⟩)
omit h g in
theorem unitOf_ne_small (ring : Ring) : unitOf ring ≠ .Small := by cases ring <;> simp [unitOf]
theorem Core.masked' (s : Step) (family : Family) (known : U32) (x : Plainly c s)
    (h1 : n + room s.ring s.count.val + s.count.val + 4 < 2 ^ 32 - 2 ^ 20) (h2 : s.round.val + 4 < 2 ^ 32 - 2 ^ 20)
    (ok : (Build.masked s family known c).2.refused = false)
    (hk : (∃ j, s.kind = .Input j ∧ j.val < 32 ∧ s.senders = one j ∧ known = one j ∧ s.form = none) ∨
      s.kind = .Kept ∧ known = 0#u32 ∧ (s.form = none → s.ring ≠ .Bit)) : Core (Build.masked s family known c).2 := by
  refine g.masked h s family known x.ring h1 h2 ok (fun j e => ?_) fun v u' hv hu => ?_
  · rcases hk with ⟨i, a, b, -, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact ⟨i, a, (one_bit b e).symm⟩
    · simp at e
  obtain ⟨m, u, V, W, x1, x2, x3, x4, x5, x6, x7, x8, ⟨r, i, x9, x9'⟩, x10, x11, x12⟩ := masked_facts h s family known x.ring h1 h2
  have k := x12.1 ok
  have y := x.wider W
  set a := Build.masked s family known c
  have st : step a.2.plan c.plan.steps.val.length = { s with mask := some m, «public» := some u, out := some a.1 } := by unfold step; rw [x5, get_snoc]
  rw [st] at hv hu
  refine Bare.ok ?_
  unfold Bare
  rw [show step { a.2.plan with rounds := v, folds := u' } c.plan.steps.val.length = _ from st]
  have mk : ∃ a' o u', some m = some a' ∧ some a.1 = some o ∧ some u = some u' ∧ (node a.2.plan o.val).op = .Shown ∧ (node a.2.plan o.val).ready = s.round :=
    ⟨m, a.1, u, rfl, rfl, rfl, by rw [x2, x11], by rw [x2, x11]⟩
  have sm : ∀ b ∈ some m, ¬ FromSmall { a.2.plan with rounds := v, folds := u' } b.val := by
    rintro _ ⟨⟩ ⟨r', i', o, o'⟩
    have : node a.2.plan m.val = _ := x1 ▸ x9
    obtain ⟨rfl, -⟩ := Op.Drawn.inj ((congrArg Node.op this).symm.trans o)
    exact unitOf_ne_small _ (x9'.symm.trans o')
  refine ⟨x.first ⟨rfl, rfl, rfl, rfl, rfl⟩ sm hu, k.2.2.2.1, by unfold cap; show s.count.val < _; omega, k.2.2.1, hv, k.2.2.2.2.1, ?_, y.slot, x.bare.1, x.bare.2.1, x.bare.2.2.1,
    x.bare.2.2.2.1, ?_, ?_, ?_, y.form, y.packed, fun w e => ?_, ?_⟩
  · show _ &&& a.2.plan.parties.preparers.val = _
    rw [W.parties]; exact k.2.2.2.2.2
  · rintro _ ⟨⟩
    have : node a.2.plan m.val = _ := x1 ▸ x9
    exact ⟨⟨by show m.val < a.2.plan.nodes.val.length; omega, congrArg Node.ring this, congrArg (·.count.val) this⟩, .inl ⟨r, i, congrArg Node.op this⟩⟩
  · rintro _ ⟨⟩
    have : node a.2.plan a.1.val = _ := x2 ▸ x11
    exact ⟨by show a.1.val < a.2.plan.nodes.val.length; omega, congrArg Node.ring this, congrArg (·.count.val) this⟩
  · rintro _ ⟨⟩
    exact ⟨⟨by show u.val < a.2.plan.publics.val.length; omega, congrArg Shown.ring x8, congrArg (·.count.val) x8, not_given (u := a.2.plan.publics.val[u.val]!) x8⟩, congrArg Shown.ready x8⟩
  · have : s.voids = some w := e
    rw [x.bare.2.2.2.2] at this; cases this
  · rcases hk with ⟨i, e, b, e2, -, e3⟩ | ⟨e, -, e3⟩ <;> simp only [e]
    · exact ⟨b, by rw [e2, one_pow b], e3, mk⟩
    · exact ⟨mk, e3⟩
omit g in
theorem told_facts (s : Step) (hr : RingOk s.ring) (h1 : n + s.count.val + 2 < 2 ^ 32 - 2 ^ 20) (h2 : s.round.val + 2 < 2 ^ 32 - 2 ^ 20) :
    let a := Build.told s c
    Wider c.plan a.2.plan ∧ a.1.1.val = c.plan.steps.val.length ∧ a.2.plan.steps.val = c.plan.steps.val ++ [{ s with «public» := some a.1.2 }] ∧
      a.1.2.val = c.plan.publics.val.length ∧ a.2.plan.publics.val.length = a.1.2.val + 1 ∧
      shown a.2.plan a.1.2.val = ⟨s.ring, s.count, s.round, false⟩ ∧ a.2.plan.nodes = c.plan.nodes ∧ a.2.plan.regions = c.plan.regions ∧
      (a.2.refused = false ↔ c.refused = false ∧ 0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧
        Within s.senders c.plan.parties.preparers) := by
  have s1 := h.addShown (m := max (n + s.count.val + 1) s.round.val) (by omega) false (by omega) ⟨hr, by omega, by omega⟩
    (ring := s.ring) (count := s.count) (ready := s.round)
  have y := shown_addShown h s.ring s.count s.round false
  exact ⟨(wider_addShown h ..).trans (wider_addStep s1 _), word_val (by have := h.steps_le; show c.plan.steps.val.length < _; omega),
    steps_addStep s1 _, y.2.2, y.1.trans (congrArg (· + 1) y.2.2.symm), y.2.1, rfl, rfl, refused_need⟩
theorem Core.told (s : Step) (x : Plainly c s) (h1 : n + s.count.val + 2 < 2 ^ 32 - 2 ^ 20) (h2 : s.round.val + 2 < 2 ^ 32 - 2 ^ 20)
    (ok : (Build.told s c).2.refused = false) (hm : s.mask = none ∧ s.out = none)
    (hk : (∃ j, s.kind = .Note j ∧ j.val < 32 ∧ s.senders = one j ∧ s.form = none ∧ s.ring = .Residue) ∨
      s.kind = .Open ∧ (s.form = none → s.ring ≠ .Bit) ∨ s.kind = .Sum ∧ s.ring = .Residue ∧ s.form = none) : Core (Build.told s c).2 := by
  obtain ⟨W, x1, x2, x3, x4, x5, x6, x7, x8⟩ := told_facts h s x.ring h1 h2
  have s1 := h.addShown (m := max (n + s.count.val + 1) s.round.val) (by omega) false (by omega) ⟨x.ring, by omega, by omega⟩
    (ring := s.ring) (count := s.count) (ready := s.round)
  refine (g.addShown h s.ring s.count s.round false).addStep s1 _ (fun v u' hv hu => ?_) fun a e => by rw [show _ = s.mask from rfl, hm.1] at e; cases e
  have k := x8.1 ok
  have y := x.wider W
  set a := Build.told s c
  have st : step a.2.plan c.plan.steps.val.length = { s with «public» := some a.1.2 } := by unfold step; rw [x2, get_snoc]
  change (step a.2.plan c.plan.steps.val.length).round.val ≤ _ at hv
  change ∀ n, (step a.2.plan c.plan.steps.val.length).ring = .L n → n.val = checkBits { a.2.plan with folds := u' } ∧ ((step a.2.plan c.plan.steps.val.length).slot.val ≠ 0 → _) at hu
  change StepOk { a.2.plan with rounds := v, folds := u' } c.plan.steps.val.length
  rw [st] at hv hu
  refine Bare.ok ?_
  unfold Bare
  rw [show step { a.2.plan with rounds := v, folds := u' } c.plan.steps.val.length = _ from st]
  refine ⟨x.first ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun b e => by rw [show _ = s.mask from rfl, hm.1] at e; cases e) hu, k.2.2.1, by unfold cap; show s.count.val < _; omega, k.2.1, hv, k.2.2.2.1, ?_, y.slot, x.bare.1, x.bare.2.1, x.bare.2.2.1,
    x.bare.2.2.2.1, fun w e => ?_, fun w e => ?_, ?_, y.form, y.packed, fun w e => ?_, ?_⟩
  · show _ &&& a.2.plan.parties.preparers.val = _
    rw [W.parties]; exact k.2.2.2.2
  · have : s.mask = some w := e
    rw [hm.1] at this; cases this
  · have : s.out = some w := e
    rw [hm.2] at this; cases this
  · rintro _ ⟨⟩
    exact ⟨⟨by show a.1.2.val < a.2.plan.publics.val.length; omega, congrArg Shown.ring x5, congrArg (·.count.val) x5, not_given (u := a.2.plan.publics.val[a.1.2.val]!) x5⟩, congrArg Shown.ready x5⟩
  · have : s.voids = some w := e
    rw [x.bare.2.2.2.2] at this; cases this
  · rcases hk with ⟨i, e, b, e2, e3, e4⟩ | ⟨e, e3⟩ | ⟨e, e3, e4⟩ <;> simp only [e]
    · exact ⟨b, by rw [e2, one_pow b], e3, e4, hm.1, hm.2, rfl⟩
    · exact ⟨⟨hm.1, hm.2, rfl⟩, e3⟩
    · exact ⟨e3, e4, hm.1, hm.2, rfl⟩
end

end Refine.SeedEngine.Batch.Build
