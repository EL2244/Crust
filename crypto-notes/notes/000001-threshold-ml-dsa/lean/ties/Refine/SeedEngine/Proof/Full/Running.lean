import Refine.SeedEngine.Proof.Full.Rules.Dues
/-! # Each plan of a run keeps the rules that a party needs -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (le_most)
open Code
variable {d : Program} {n : ℕ}

theorem nodup_flat {α β : Type} [Inhabited α] {l : List α} {f : α → List β} (h : (l.flatMap f).Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) {a : β} (x : a ∈ f l[i]!) (y : a ∈ f l[j]!) : i = j := by
  have p := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 h).2
  rw [getElem!_pos l i hi] at x
  rw [getElem!_pos l j hj] at y
  rcases lt_trichotomy i j with e | e | e
  · exact (p i j hi hj e x y).elim
  · exact e
  · exact (p j i hj hi e y x).elim
theorem Core.stepOk [Mode] (g : Core d) (h : Firm d n) {s : Step} (hs : s ∈ d.plan.steps.val) :
    ∃ p v b, step d.plan p = s ∧ WireRing s.ring ∧ StepOk (tuned d.plan v b) p := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
  have e : step d.plan p = d.plan.steps.val[p] := getElem!_pos _ p hp
  have := (h.steps _ hs).1; have := h.small
  obtain ⟨v, b, x⟩ := (g.steps p hp).get (by rw [e]; omega)
  exact ⟨p, v, b, e, e ▸ (g.steps p hp).1, x⟩
theorem Spends.mask (h : Firm d n) {a : ℕ} (ha : a < d.plan.nodes.val.length) (x : Spends d.plan a) : From d.plan a .Mask :=
  x.resolve_right fun ⟨b, e, _⟩ => h.lowless (mem_get ha) b e

section
variable [M : Mode] (h : Firm d n) (g : Core d) (r : Rest d) (u : Unclosed d) (t : Turns d) (k : Dues d.plan)
  (shut : ∀ i < d.plan.regions.val.length, (region d.plan i).stream = .RunMask ∨ (region d.plan i).stream = .RunBlind)
  (adm : ∀ s ∈ d.plan.steps.val, (s.kind = .Kept ∨ s.kind = .Open) ∧ s.also.val = [])
include h g in
/-- The masks and wires of kept and opened places. -/
theorem kept_or_open {s : Step} (hs : s ∈ d.plan.steps.val) (hk : s.kind = .Kept ∨ s.kind = .Open) : 0 < s.round.val ∧
    (s.mask.isSome → s.out.isSome) ∧ (∀ o ∈ s.out, (node d.plan o.val).ready = s.round) ∧
    (∀ v ∈ s.public, (shown d.plan v.val).ready = s.round) ∧ (Served s.ring → ∀ f ∈ s.form, f.star = none) := by
  obtain ⟨p, v, b, e, -, x⟩ := g.stepOk h hs
  unfold StepOk at x
  rw [show step (tuned d.plan v b) p = s from e] at x
  obtain ⟨-, -, -, x4, -, -, -, -, -, -, -, -, -, -, x15, x16, -, -, x19⟩ := x
  refine ⟨x4, ?_, ?_, fun v hv => (x15 v hv).2, fun sv f hf => ?_⟩
  · rcases hk with y | y <;> simp only [y] at x19
    · obtain ⟨⟨_, _, _, -, o, -⟩, -⟩ := x19; simp [o]
    · simp [x19.1.1]
  · rcases hk with y | y <;> simp only [y] at x19
    · obtain ⟨⟨_, _, _, -, o, -, -, z⟩, -⟩ := x19
      rw [o]; rintro _ ⟨⟩; exact z
    · simp [x19.1.2.1]
  · cases e : f.star with
    | none => rfl
    | some a =>
      obtain ⟨p, -, y⟩ := (x16 f hf).1.1 a e
      rcases sv with (z | z | z | z) | z | z <;> simp [z] at y
omit M in
include shut in
theorem is_mask {w a : ℕ} (x : Reads d.plan w a .Mask) : IsMask d.plan w := by
  obtain ⟨x1, G, i, x2, -, x3, x4⟩ := x
  exact ⟨x1, G, i, x2, (shut _ x3).resolve_right fun e => by rw [e] at x4; cases x4⟩
include h g u shut adm in
theorem stays_of {w : ℕ} (x : Own d w) : Stays d.plan w := by
  obtain ⟨x1, x2, x3⟩ := has_iff.1 x.1
  refine ⟨x1, ?_, fun _ j hj a b => by have := x3 j hj; omega⟩
  cases e : (node d.plan w).op
  case Given => exact .inl rfl
  case Shown => exact .inr (.inl rfl)
  case Second => exact absurd e (h.secondless (mem_get x1) _ _)
  case Drawn G a =>
    rcases u.uses w x1 G a e with ⟨G', a', y1, y2⟩ | ⟨s, hs, y⟩ | ⟨j, hj, y⟩ | ⟨j, hj, y⟩
    · rcases shut _ (drawn_lt (g.nodes w x1) y1).1 with z | z <;> rw [z] at y2 <;> cases y2
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 y
      have hb : s.mask = some b := by simpa [spent, (adm s hs).2] using hb
      exact absurd (by rw [hb]; rfl) ((x2 s hs).1 ((kept_or_open h g hs (adm s hs).1).2.1 (by simp [hb])))
    · have := x3 j hj; omega
    · have := x.2 j hj; omega
  all_goals exact .inr (.inr trivial)
end
section
variable (h : Firm d n) (g : Core d) (r : Rest d) (u : Unclosed d) (t : Turns d) (k : Dues d.plan)
  (shut : ∀ i < d.plan.regions.val.length, (region d.plan i).stream = .RunMask ∨ (region d.plan i).stream = .RunBlind)
  (adm : ∀ s ∈ d.plan.steps.val, (s.kind = .Kept ∨ s.kind = .Open) ∧ s.also.val = [])
include h g r u t k shut adm in
theorem flowRun (few : d.plan.checks.val.length < 2 ^ 30) : FlowRun d.plan := by
  have out {w} (hw : w < d.plan.nodes.val.length) (e : (node d.plan w).op = .Shown) : ∃ s ∈ d.plan.steps.val, s.out.map (·.val) = some w := by
    obtain ⟨s, hs, y, -⟩ := g.shown w hw e
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 y
    have hb : s.out = some b := by simpa [gives, (adm s hs).2] using hb
    exact ⟨s, hs, by rw [hb]; rfl⟩
  refine ⟨g.regions.filled, fun _ => out, fun p hp => ⟨(adm _ (mem_get hp)).2, fun a ha => ?_⟩, fun s hs f hf =>
    ⟨(kept_or_open h g hs (adm s hs).1).2.2.2.2 (let ⟨_, _, _, _, y, _⟩ := g.stepOk h hs; y.served) f hf, fun w hw => stays_of h g u shut adm (r.named s hs f hf w hw)⟩, few, k.verdicts,
    fun j hj => ⟨(k.done j hj).2.rings.1, fun f hf => ?_⟩⟩
  · have sp {q} (e : (step d.plan q).mask = some a) : a ∈ spent d.plan.steps.val[q]! := List.mem_append_left _ (Option.mem_toList.2 e)
    obtain ⟨m1, m⟩ := g.masks.2 _ (mem_get hp) a (sp ha)
    obtain ⟨G, i, m2, m3⟩ := m.mask h m1
    exact ⟨is_mask shut ⟨m1, G, i, m2, Nat.zero_le _, (drawn_lt (g.nodes _ m1) m2).1, m3⟩,
      fun j hj x y => (k.done j hj).2.lives _ (mem_get hp) a (sp ha) ⟨x, y⟩, fun q hq e => nodup_flat g.masks.1 hq hp (sp e) (sp ha)⟩
  · have D := (k.done j hj).2
    have M := D.made f hf
    have told {i} (hi : i ∈ Check.order f) {v} (hv : v ∈ (line d.plan i).public) :
        ∃ s ∈ d.plan.steps.val, s.kind = .Open ∧ s.public = some v ∧ s.round.val ≤ f.weighed.val := by
      obtain ⟨y1, -, -, y2⟩ := M.rows.2 i hi
      have z := (r.lines _ (mem_get y1)).2.2.2
      change match (line d.plan i).slot with | some s => _ | none => _ at z
      split at z
      · obtain ⟨s, hs, a, b⟩ := ((z.2.2.2.2 v hv).told (.inl rfl)).2
        exact ⟨s, hs, a, b, (kept_or_open h g hs (.inr a)).2.2.2.1 v b ▸ (y2 v hv).2⟩
      · exact absurd (z.2.2.2.2.1.symm.trans hv) nofun
    refine ⟨⟨?_, M.weighed⟩, fun i hi => ⟨fun w hw => ?_, fun v hv => told hi hv⟩, fun a ha => ?_, fun w hw => ?_⟩
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ M.rows.1
      obtain ⟨y1, y2, y3, -⟩ := M.rows.2 i hi
      rcases y2 with y | y <;> obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 y
      · obtain ⟨z1, z2⟩ := t.wired _ (mem_get y1) a ha
        obtain ⟨s, hs, o⟩ := out z1 (z2.resolve_right fun y => by simp [h.plain] at y)
        obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 o
        obtain ⟨q1, -, q2, -⟩ := kept_or_open h g hs (adm s hs).1
        have := (y3 a.val (by simp [lineWires, nats, ha])).2
        rw [← e, q2 b hb] at this
        omega
      · obtain ⟨s, hs, a1, -, a2⟩ := told hi ha
        exact (kept_or_open h g hs (.inr a1)).1.trans_le a2
    · obtain ⟨y1, -, y3, -⟩ := M.rows.2 i hi
      have hw : w ∈ lineWires (line d.plan i) := by
        rw [rowWires, Build.reads_none (show (line d.plan i).form.star = none from h.starless (mem_get y1))] at hw
        simp only [lineWires, nats, List.mem_append, List.map_append, List.map_flatMap, List.map_cons, List.map_nil] at hw ⊢
        tauto
      exact ⟨stays_of h g u shut adm ((r.lines _ (mem_get y1)).1 w hw).1, (y3 w hw).2⟩
    · obtain ⟨y1, y2, y3, -, y4⟩ := M.last a ha
      refine ⟨is_mask shut y1, fun i hi x y => ?_, fun s hs e => y3 s hs (List.mem_append_left _ (Option.mem_toList.2 e)), y4⟩
      rw [k.apart i hi j hj _ ⟨x, y⟩ ⟨y2, (D.inside f hf).1 a ha⟩]
      exact (Nat.le_add_right ..).trans_lt M.weighed
    · obtain ⟨-, G, x, y1, y2, y3, y4⟩ := M.blinds w hw
      obtain ⟨z1, z2⟩ := (D.inside f hf).2 w hw G x y1
      exact ⟨G, x, y1, y2, z1, (shut _ y3).resolve_left fun e => (by rw [e] at y4; cases y4), congrArg (·.val) z2⟩
end

theorem grown_now {c : Program} {P : Plan} (m : May c .grow) (hP : (grow c).1 = some P) : Running P ∧ FlowRun P := by
  obtain ⟨run, ⟨-, p2⟩, ⟨p3, -, -, p4, p5⟩, p6⟩ := running_parts m hP
  obtain ⟨n, b, -, hn⟩ := m
  have b' : Built (grow c).2 _ := b.call .grow trivial le_rfl hn
  obtain ⟨e, ok, -⟩ := grow_plan hP
  have x := ripe_of b.firm.1 b.both.2 b.ordered ok
  obtain ⟨g, r, u⟩ := b'.ruled ok
  have k := b'.dues ok
  have ev := b'.even
  have t := b'.both.2 ok
  have h := b'.firm.1
  have h0 := b.firm.1.settle
  have g0 := (b.ruled.settle b.firm.1 x.refused).1
  have small := b.firm.2
  subst e
  generalize settle c = s at *
  generalize (grow c).2 = d at *
  have l := x.settles.same.2.2.2.2
  have few : d.plan.checks.val.length < 2 ^ 30 := by
    have a : (d.plan.checks.val.map (·.verdict.val)).Nodup := by
      have := k.verdicts.map (f := fun v : Usize => v.val) fun _ _ => UScalar.eq_of_val_eq
      rwa [List.map_map] at this
    have := a.length_le_of_subset (l₂ := List.range 256) fun v hv => List.mem_range.2 (lt_of_le_of_lt
      (le_most (List.mem_append_right _ (x.same.2.1 ▸ hv))) x.rounds.2)
    simp only [List.length_map, List.length_range] at this
    omega
  refine ⟨⟨⟨g0.plain h0 x.settles x.rounds.1 ⟨by have := x.rounds.2; omega, fun t ht => le_most (List.mem_append_left _ (List.mem_map_of_mem ht))⟩
    (by rw [if_pos run]; exact ⟨p3, u.none.2, p2, p4⟩) ⟨fun j hj => (k.done j hj).2.rings.2, by simp [p3]⟩ ev rfl (b'.ordered.guarded ok), run⟩,
    ⟨g0.drawable h0 x.settles (by simp [p3]) fun G hG => ?_, fun G hG => ?_⟩, ⟨fun y => ?_, fun f hf => ?_⟩, p5, p6⟩,
    flowRun h g r u t k (fun i hi => (x.closed.2 i (l ▸ hi)).2.1) (fun y hy => let z := x.admitted y (x.settles.same.2.1 ▸ hy); ⟨z.1, z.2.1⟩) few⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hG
    have a := (x.closed.2 i (l ▸ hi)).2.2.1
    rw [topRange_far] at a
    have b := ((List.take_sublist i s.plan.regions.val).map fun H : Region => H.len.val + 1).sum_le_sum (by simp)
    have := h0.sums.2.1
    rw [Proof.region_eq hi]
    omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hG
    rw [Proof.region_eq hi]
    exact settled_units h0 x.settles i hi
  · exact g.parties.2.2.2.2.2.2.resolve_right fun z => by rw [y] at z; cases (z.resolve_right nofun).1
  · simp only [Batch.allFolds, p3, List.nil_append, List.mem_flatMap] at hf
    obtain ⟨j, hj, hf⟩ := hf
    have a := ((k.done j hj).2.made f hf).ok
    have := (k.done j hj).2.rings.2.subset (List.mem_map_of_mem hf)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    unfold OkIn at a
    rcases this with z | z | z <;> simp only [z] at a ⊢ <;> exact a
theorem grown_holds : Grown := ⟨fun _ m _ hP => grown_now m hP, grown_later⟩

end Refine.SeedEngine.Batch.Full
