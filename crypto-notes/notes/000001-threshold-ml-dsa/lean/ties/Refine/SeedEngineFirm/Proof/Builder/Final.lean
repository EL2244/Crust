import Refine.SeedEngineFirm.Proof.Builder.Sound
import Refine.SeedEngine.Proof.Full.Rules.Plain
/-! # The rules that the plans of batches and of runs share -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (card word word_val vec_val)
open Full (Firm Core Rest Even Settles Wider WireRing Trim plainUse filed tuned mem_get)
variable {d : Program} {n R : ℕ} {P : Plan}

/-- P is the plan of d with its regions placed, R rounds filed, and its tallies. -/
structure Ends (d : Program) (n : ℕ) (P : Plan) (R : ℕ) : Prop where
  firm : Firm d n ∧ n < 2 ^ 31
  rules : Core d ∧ Rest d ∧ Even none d ∧ Kind d.plan ∧ 0 < span d.plan
  settles : Settles d P
  same : P.lines = d.plan.lines ∧ P.seals = d.plan.seals ∧ P.covered = d.plan.covered ∧ P.checks = d.plan.checks ∧ P.folds.val = []
  rounds : P.rounds = filed d.plan R ∧ R < 256 ∧ ∀ s ∈ d.plan.steps.val, s.round.val ≤ R
  bits : firmBits P ≤ 22 ∧ ∀ x ∈ d.plan.nodes.val, ∀ k, (x.ring = .Z k → k.val ≤ firmBits P) ∧ (x.ring = .L k → k.val = firmBits P)
  places : ∀ s ∈ d.plan.steps.val, (∀ v, s.kind ≠ .Loose v) ∧ (∀ k, s.kind ≠ .Cut k) ∧ ∀ k, s.ring = .Z k → s.kind = .Open ∧ s.parts.val = []
  regions : ∀ r < P.regions.val.length, let G := region P r
    G.start.val + blocksOf G.unit G.len.val < 2 ^ 50 ∧ (if P.run then G.stream = .RunMask ∨ G.stream = .RunBlind else plainUse G.stream = G.stream) ∧
      ((∃ k, Numbered k G.unit) → ∀ i ∈ G.copy, (region P i.val).start = G.start)
  tallies : (tallies P).length < 2 ^ 31 ∧ (tallies P).Pairwise (fun a b => a.commit.val + 1 < b.commit.val ∨ b.commit.val + 1 < a.commit.val) ∧
    ∀ k ∈ tallies P, Pre P k ∧ k.commit.val < R ∧ (k.tests.val.flatMap Slots.order).Nodup
/-- FirmOk follows from the rules of the mode, which may use these parts. -/
structure Shared (P : Plan) : Prop where
  framed : Framed P
  draw : Drawable P
  rings : ∀ x ∈ P.nodes.val, FirmRing (firmBits P) x.ring
  whole : (if P.run then OnlineOk P else BatchOk P) → FirmOk P

theorem trim_of (g : Core d) {s : Step} (hs : s ∈ d.plan.steps.val) : ∃ p < d.plan.steps.val.length, step d.plan p = s ∧ Trim d.plan p :=
  let ⟨p, hp, e⟩ := List.getElem_of_mem hs; ⟨p, hp, (Batch.Proof.step_eq hp).symm.trans e, (g.steps p hp).2.2⟩
/-- A place over 2^n has a wire of its ring. -/
theorem step_node (h : Firm d n) (g : Core d) {s : Step} (hs : s ∈ d.plan.steps.val) {k} (e : s.ring = .Z k ∨ s.ring = .L k) :
    ∃ y ∈ d.plan.nodes.val, y.ring = s.ring := by
  rcases e with e | e
  swap
  · obtain ⟨p, -, rfl, t⟩ := trim_of g hs
    exact let ⟨w, a, b⟩ := t.2.2.2.1 k e; ⟨_, mem_get a, b⟩
  obtain ⟨p, v, b, ep, -, x⟩ := g.stepOk h hs
  unfold StepOk at x
  rw [show step (tuned d.plan v b) p = s from ep] at x
  obtain ⟨y1, -, -, -, -, -, -, -, y2, -, -, -, -, -, -, y3, -⟩ := x
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 fun z : s.form = none => by simpa [e, PlainRing, ShortRing, WideStep, z] using y1
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ ((y3 f hf).2.1 (Option.eq_none_iff_forall_not_mem.2 fun t o => by simpa [e] using (y2 t o).1.1))
  exact let z := (y3 f hf).1.2.2 w hw; ⟨_, mem_get z.1, z.2.1⟩
theorem firm_of {b : ℕ} {r : Ring} (h : WireRing r) (x : ∀ k, (r = .Z k → k.val ≤ b) ∧ (r = .L k → k.val = b)) : FirmRing b r := by
  rcases h with (h | ⟨-, k, e, a, -⟩) | ⟨-, k, e, a, -⟩
  exacts [h.imp id .inl, .inr (.inr ⟨k, a, .inl ⟨e, (x k).1 e⟩⟩), .inr (.inr ⟨k, a, .inr ⟨e, (x k).2 e⟩⟩)]
theorem use_eq {u v : Use} {b : Bool} (hu : if b then u = .RunMask ∨ u = .RunBlind else plainUse u = u)
    (hv : if b then v = .RunMask ∨ v = .RunBlind else plainUse v = v) (e : plainUse u = plainUse v) : u = v := by
  cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at hu hv
  · rw [← hu, e, hv]
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | rfl | cases e
theorem readBy_length (L : Line) : (readBy L).length ≤ 2 * L.form.products.val.length + L.parts.val.length + 4 := by
  have one {α : Type} (o : Option α) : o.toList.length ≤ 1 := by cases o <;> simp
  have a := one L.dot; have b := one L.form.linear; have c := one L.wire
  simp only [readBy, nats, List.length_map, List.length_append, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul]
  omega

namespace Ends
variable (E : Ends d n P R)
include E
theorem rounds_eq : Batch.rounds P = R := by
  rw [Batch.rounds, E.rounds.1, Full.filed_val _ (E.rounds.2.1.trans (by norm_num))]; simp
theorem bits_eq : checkBits P = firmBits P := by simp [checkBits, firmBits, E.same.2.2.2.2]
theorem step_ring {s : Step} (hs : s ∈ d.plan.steps.val) (k) : (s.ring = .Z k → k.val ≤ firmBits P) ∧ (s.ring = .L k → k.val = firmBits P) :=
  ⟨fun e => let ⟨y, a, b⟩ := step_node E.firm.1 E.rules.1 hs (.inl e); (E.bits.2 y a k).1 (b.trans e),
    fun e => let ⟨y, a, b⟩ := step_node E.firm.1 E.rules.1 hs (.inr e); (E.bits.2 y a k).2 (b.trans e)⟩
theorem framed : Framed P := by
  obtain ⟨h, hn⟩ := E.firm
  have g := E.rules.1
  obtain ⟨hr, hR, hs⟩ := E.rounds
  have W := E.settles.wider
  obtain ⟨e1, e2, e3, e4, e5⟩ := E.settles.same
  have eR := E.rounds_eq
  obtain ⟨p1, p2, p3, -, p5, -⟩ := g.parties
  obtain ⟨F, eF⟩ := Option.isSome_iff_exists.1 (W.isSome.trans h.mode)
  refine ⟨W.terms ▸ h.terms, ?_, ?_, fun w hw => W.nodeOk (e1 ▸ hw) (g.nodes w (e1 ▸ hw)), fun p hp => ?_, fun p hp => ?_, fun r h1 h2 => ?_⟩
  · rw [W.preparers, W.parties, W.terms]
    exact ⟨p1, p2, p5.trans_le (Full.within_card p3), fun _ a => nomatch a.symm.trans eF⟩
  · have := h.room
    have : (d.plan.steps.val.map fun s => s.count.val).sum ≤ n := le_trans (List.sum_le_sum fun s _ => Nat.le_succ _) h.sums.1
    rw [eR, e1, e2, e3, e4, e5, Batch.Proof.cap_eq]
    omega
  · rw [e2] at hp
    have W' : Wider (tuned d.plan P.rounds F.wide) P := { W with firm := by rw [Full.fixed_tuned, W.firm] }
    have b : firmBits P = F.wide.val := by rw [firmBits, eF]; rfl
    exact W'.stepOk le_rfl hp (fun _ _ => by rw [Full.bits_tuned, if_pos (show _ = true from h.mode), E.bits_eq, b]) Build.vec_nil g.nodes
      ((g.steps p hp).2.1 P.rounds _ (le_of_le_of_eq (hs _ (mem_get hp)) eR.symm)
        fun k e => UScalar.eq_of_val_eq (((E.step_ring (mem_get hp) k).2 e).trans b))
  · rw [e3] at hp
    rw [W.shown hp]
    exact ⟨(g.publics _ (mem_get hp)).ok, by have := (h.shown hp).1; rw [Batch.Proof.cap_eq]; omega⟩
  · have hl := h.steps_le
    obtain ⟨a, b⟩ := filed_nats d.plan (R := R) (by omega) (by omega)
    rw [eR] at h2
    have := List.getElem_of_eq b (i := r - 1) (by simp; omega)
    simp only [Full.filedTo, List.getElem_map, List.getElem_range', show 1 + 1 * (r - 1) = r by omega] at this
    rw [Batch.places, hr, getElem!_pos _ _ (by omega), this, E.settles.step, e2]
theorem rings : ∀ x ∈ P.nodes.val, FirmRing (firmBits P) x.ring := fun x hx =>
  have hx := E.settles.same.1 ▸ hx
  firm_of (E.firm.1.nodes x hx).1 (E.bits.2 x hx)
theorem units {r : ℕ} (hr : r < P.regions.val.length) :
    (region P r).unit = .Word ∨ (region P r).unit = .String ∨ (region P r).unit = .Short ∨ (∃ k, Numbered k (region P r).unit) ∧ WideRegion P r := by
  have W := E.settles.wider
  have l := E.settles.same.2.2.2.2
  obtain ⟨y1, -, y2, -⟩ := E.firm.1.regions r (l ▸ hr)
  obtain ⟨z0, z1, z2, -, -, z3, -⟩ := W.parts (l ▸ hr)
  refine (z2 ▸ y1 :).imp id (.imp id (.imp id fun ⟨_, u⟩ => ⟨u, .inl u, fun _ => ?_, fun i hi => ?_, fun e => ?_⟩))
  · exact z1.trans (E.rules.1.regions.wide r (l ▸ hr) (z2 ▸ u)).1
  · have lt := y2 i (z3 ▸ hi)
    have li := lt.trans (l ▸ hr)
    obtain ⟨b1, -, -, b2⟩ := (E.rules.1.regions.wide r (l ▸ hr) (z2 ▸ u)).2 i (z3 ▸ hi)
    refine ⟨lt, (W.parts li).2.2.2.2.2.1.trans b1, .inl u, ?_⟩
    have s1 := (E.regions r hr).2.2 u i hi
    have s2 := use_eq (E.regions _ (lt.trans hr)).2.1 (E.regions r hr).2.1
      ((W.parts li).1.trans ((congrArg (plainUse ·.stream) b2).trans z0.symm))
    have a1 := (W.region r (l ▸ hr)).1
    have a2 := (W.region _ li).1
    have l1 := E.settles.lens r (l ▸ hr)
    have l2 := E.settles.lens _ li
    generalize region P r = a at *
    generalize region P i.val = b at *
    generalize region d.plan r = a' at *
    generalize region d.plan i.val = b' at *
    cases a; cases b; cases a'; cases b'
    simp_all
  · obtain ⟨_, _, o, -⟩ := u
    cases o.symm.trans e
theorem draw : Drawable P := by
  obtain ⟨h, hn⟩ := E.firm
  have g := E.rules.1
  have f := E.framed
  have W := E.settles.wider
  obtain ⟨e1, -, -, -, e5⟩ := E.settles.same
  have two {w r a} (hw : w < P.nodes.val.length) : (node P w).op ≠ .Second r a := by
    rw [E.settles.node]; exact h.secondless (mem_get (e1 ▸ hw)) r a
  refine ⟨f.terms, ⟨f.lengths.1, f.lengths.2.2.2.2.1, by simp [E.same.2.2.2.2, cap]⟩, fun w hw => ?_,
    ⟨E.bits_eq ▸ E.bits.1.trans (by norm_num), by simp [E.same.2.2.2.2]⟩, fun r hr => (E.units hr).imp id (.imp id (.imp id fun x => .inl x.2)),
    fun G hG => ?_, fun G hG => ?_, fun r hr _ _ _ e => ?_, by rw [E.settles.node, e1]; exact g.order, fun _ _ _ _ _ _ hw _ e => absurd e (two hw)⟩
  · have x := f.nodes w hw
    unfold PieceOk
    unfold NodeOk at x
    have z := fun r a => two (r := r) (a := a) hw
    cases e : (node P w).op <;> simp only [e] at x z ⊢
    · exact ⟨⟨x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1⟩, x.1, x.2.2.2.2.2.2.2.2⟩
    · exact absurd rfl (z _ _)
  · obtain ⟨r, hr, rfl⟩ := Full.Closed.region_mem hG
    obtain ⟨y1, y2, -⟩ := g.regions.regions r (e5 ▸ hr)
    obtain ⟨-, z1, -, z3, -⟩ := W.parts (e5 ▸ hr)
    have := h.region_len (G := region d.plan r) (mem_get (e5 ▸ hr))
    rw [z1, z3, E.settles.lens r (e5 ▸ hr), W.terms]
    exact ⟨y1, ⟨(Nat.le_add_right ..).trans_lt (E.regions r hr).1, by unfold cap; omega⟩, y2⟩
  · obtain ⟨r, hr, rfl⟩ := Full.Closed.region_mem hG
    obtain ⟨-, -, z2, -, -, z4, -⟩ := W.parts (e5 ▸ hr)
    rw [z2, z4]
    exact fun j hj => (W.parts (((h.regions r (e5 ▸ hr)).2.2.1 j hj).trans (e5 ▸ hr))).2.2.1.trans ((g.regions.regions r (e5 ▸ hr)).2.2.1 j hj)
  · rcases E.units hr with x | x | x | ⟨⟨_, _, x, -⟩, -⟩ <;> cases x.symm.trans e
theorem tallied : ∀ k ∈ SeedEngineFirm.tallies P, TallyOk P k := fun k hk =>
  let ⟨a, b, _⟩ := E.tallies.2.2 k hk
  a.done E.framed (E.settles.wider.parties ▸ E.rules.2.2.2.1.senders.2.2.2.1) E.rings
    (fun _ hG => let ⟨r, hr, e⟩ := Full.Closed.region_mem hG; e ▸ (E.regions r hr).2.1) (E.rounds_eq ▸ b)
theorem laid : Laid P := by
  refine ⟨E.framed, ⟨(fixed_parts E.settles.wider.firm).1 ▸ E.rules.2.2.2.2, fun s hs => (E.places s (E.settles.same.2.1 ▸ hs)).2.1⟩,
    E.tallies.1.trans (by norm_num [cap]), fun k hk => ⟨by simpa using (E.tallied k hk).rings.2.length_le, fun t ht => ?_⟩⟩
  have b := E.bits.1
  rcases ((E.tallied k hk).tests t ht).rules with a | a | a | ⟨o, a⟩
  exacts [.inl a.ring, .inr (.inl a.ring), .inr (.inr (.inr (.inr (.inl a.ring)))),
    .inr (.inr (.inl ⟨word (firmBits P), a.ring, by rw [word_val (by omega)]; omega⟩))]
theorem lines {L : Line} (hL : L ∈ P.lines.val) : (Slots.LineOk P L ∧ FirmRing (firmBits P) L.ring ∧ (L.slot = none → L.ring = .K) ∧
    (L.wire = none ∨ L.public = none) ∧ ∀ k, L.ring = .Z k → L.wire = none ∧ L.parts.val = []) ∧ (∀ k, L.ring ≠ .L k) ∧
    (Full.Whole L.ring → L.slot.elim 0 (·.val) = 0) ∧ (L.parts.val ≠ [] → LaneRing L.ring) := by
  rw [E.same.1] at hL
  have x := E.rules.2.1.lines L hL
  obtain ⟨a, b⟩ := lineOk_of E.firm.1 E.rules.1 x hL
  obtain ⟨-, -, x3, x4⟩ := x
  have lane : L.parts.val ≠ [] → LaneRing L.ring := fun e => let ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ e; (x3 w hw).1
  have parts (k) (e : L.ring = .Z k) : L.parts.val = [] := by_contra fun o => by simpa [e, LaneRing] using lane o
  replace a := lineOk_wider E.settles.wider a
  cases o : L.slot <;> simp only [o] at x4 b
  · exact ⟨⟨a, x4.1 ▸ .inl (.inr (.inr (.inl rfl))), fun _ => x4.1, .inl x4.2.2.2.1, fun k e => ⟨x4.2.2.2.1, parts k e⟩⟩, x4.1 ▸ nofun,
      fun _ => rfl, lane⟩
  obtain ⟨w, hw, e⟩ := b nofun
  obtain ⟨y1, y2, -, y3, -⟩ := x4
  refine ⟨⟨a, e ▸ E.rings _ (E.settles.same.1 ▸ mem_get hw), nofun, ?_, fun k z => ⟨?_, parts k z⟩⟩, y1.2.1.small, y2, lane⟩
  · cases u : L.wire
    exacts [.inl rfl, .inr (y3 _ u).2.1]
  · refine Option.eq_none_iff_forall_not_mem.2 fun v hv => ?_
    obtain ⟨t, ht, t1, t2⟩ := (y3 v hv).2.2 ⟨k, z⟩
    cases t1.symm.trans ((E.places t ht).2.2 k (t2.trans z)).1
theorem size : (P.lines.val.map fun L => L.dot.elim 0 fun d => max d.rows.val d.cols.val * d.inner.val * d.outer.val).sum < cap ∧
    (P.nodes.val.map (·.count.val + 1)).sum < 2 ^ 62 ∧ P.publics.val.length < 2 ^ 31 ∧ LinesOk P := by
  obtain ⟨h, hn⟩ := E.firm
  obtain ⟨e1, -, e3, e4, -⟩ := E.settles.same
  have l := h.lengths
  have s := h.sums.2.2.1
  refine ⟨?_, ?_, by rw [e3]; omega, fun c hc => ?_, fun L hL => ?_⟩
  · rw [E.same.1]
    refine lt_of_le_of_lt (le_trans (List.sum_le_sum fun L _ => ?_) s) (by unfold cap; omega)
    unfold Full.joinedOf
    cases L.dot <;> simp only [Option.elim] <;> omega
  · have := List.sum_le_card_nsmul (d.plan.nodes.val.map (·.count.val + 1)) (2 ^ 31) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := (h.nodes y hy).2.1
      omega
    rw [List.length_map, smul_eq_mul] at this
    rw [e1]; omega
  · obtain ⟨a, -, b⟩ := E.tallies.2.2 _ (mem_get hc)
    have lt : ∀ i ∈ under P c, i < P.lines.val.length := fun i hi =>
      let ⟨t, ht, hi⟩ := List.mem_flatMap.1 hi; ((a.tests t ht).1.lines i hi).1
    have := b.length_le_of_subset (l₂ := List.range P.lines.val.length) fun i hi => List.mem_range.2 (lt i hi)
    rw [List.length_range] at this
    exact ⟨this.trans_lt E.framed.lengths.2.2.2.1, lt⟩
  · obtain ⟨a, -, b, -⟩ := (E.lines hL).1.1
    rw [E.same.1] at hL
    obtain ⟨-, -, -, y1, y2, -⟩ := h.lines L hL
    refine ⟨?_, fun w hw => e1 ▸ y1 w (mem_readBy.1 hw), e3 ▸ y2⟩
    have := readBy_length L
    have : L.parts.val.length < 32 := by
      cases o : L.parts.val with
      | nil => simp
      | cons x _ => exact o ▸ (b x (by simp [o])).2.2
    have := (List.le_sum_of_mem (List.mem_map_of_mem hL)).trans s
    have := Nat.mul_le_mul_right (L.form.products.val.length + 1) (Nat.add_le_add_right (show 1 ≤ _ from a) 1)
    unfold cap
    omega
theorem shared : Shared P := by
  obtain ⟨h, hn⟩ := E.firm
  obtain ⟨g, -, v, k, -⟩ := E.rules
  have W := E.settles.wider
  obtain ⟨-, e2, e3, -⟩ := E.settles.same
  obtain ⟨s1, s2, s3, s4, s5⟩ := E.same
  obtain ⟨F, eF⟩ := firm_some h
  refine ⟨E.framed, E.draw, E.rings, fun mode => ⟨E.framed, E.laid, fun u hu => ?_, fun L hL => (E.lines hL).2.1,
    fun L hL => ⟨(h.lines L (s1 ▸ hL)).2.2.1, (E.lines hL).2.2⟩, fun p hp u hu => ?_,
    fun _ hG => let ⟨r, hr, e⟩ := Full.Closed.region_mem hG; e ▸ (E.regions r hr).1.le,
    ⟨W.isSome.trans h.mode, s2.trans (Option.map_eq_none_iff.1 v.kind), s3.trans v.covered, s5, s4 ▸ (h.extra F eF).modes.2.1,
      E.rounds_eq ▸ E.rounds.2.1⟩, (k.wider W).senders, ⟨E.bits.1, E.rings⟩, ⟨E.draw, fun G hG => ?_⟩, fun s hs => ?_,
    fun L hL => (E.lines hL).1, E.size, ⟨E.tallies.2.1, E.tallied⟩, mode⟩⟩
  · rcases g.publics u (e3 ▸ hu) with (x | ⟨-, j, x, -⟩) | ⟨-, j, x, -⟩
    exacts [x.imp id .inl, .inr (.inr ⟨j, .inl x⟩), .inr (.inr ⟨j, .inr x⟩)]
  · rw [E.settles.step, e2] at *
    obtain ⟨a, b, y⟩ := (g.steps p hp).2.2.2.1 u hu
    refine ⟨W.shown a ▸ b, fun q hq e => ?_⟩
    rcases lt_trichotomy q p with o | o | o
    exacts [absurd (y q o u e) (lt_irrefl _), o, absurd (((g.steps q hq).2.2.2.1 u e).2.2 p o u hu) (lt_irrefl _)]
  · obtain ⟨r, hr, rfl⟩ := Full.Closed.region_mem hG
    exact (E.units hr).imp id (.imp id (.imp id fun ⟨⟨_, b, x, _⟩, _⟩ => ⟨b, x⟩))
  · rw [e2] at hs
    obtain ⟨_, _, _, -, y, -⟩ := g.stepOk h hs
    refine ⟨firm_of y (E.step_ring hs), v.steps s hs, (E.places s hs).1, (E.places s hs).2.2, ?_⟩
    obtain ⟨p, -, rfl, t⟩ := trim_of g hs
    exact t.1
end Ends

end Refine.SeedEngineFirm.Builder
