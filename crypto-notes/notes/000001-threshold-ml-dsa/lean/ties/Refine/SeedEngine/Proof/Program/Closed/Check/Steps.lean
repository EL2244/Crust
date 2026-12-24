import Refine.SeedEngine.Proof.Program.Closed.Atoms
import Refine.SeedEngine.Proof.Program.Closed.Check.Counts
/-! # The levels, the last mask and the blinds -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c c' : Program} {n : ℕ} {whole : Ring}

/-- Place p has no form, and this kind, ring, count, panel and round. -/
def Hand (c : Program) (p : ℕ) (kind : Kind) (ring : Ring) (count : ℕ) (U : U32) (round : ℕ) : Prop :=
  p < c.plan.steps.val.length ∧ (step c.plan p).kind = kind ∧ (step c.plan p).ring = ring ∧ (step c.plan p).count.val = count ∧
    (step c.plan p).senders = U ∧ (step c.plan p).form = none ∧ (step c.plan p).round.val = round
theorem Hand.mono (e : Extends c c') {p kind ring count U round} (h : Hand c p kind ring count U round) : Hand c' p kind ring count U round := by
  obtain ⟨h1, h2⟩ := e.step h.1
  exact ⟨h1, by rw [h2]; exact h.2⟩
theorem Placed.at {p s} (h : Placed c c' p s) : p < c'.plan.steps.val.length ∧ step c'.plan p = s := by
  obtain ⟨rfl, h⟩ := h
  simp [step, h]
theorem Placed.mem {p s} (h : Placed c c' p s) {t} (ht : t ∈ c'.plan.steps.val) : t ∈ c.plan.steps.val ∨ t = s := by
  simpa [h.2] using ht
theorem wire_mono (e : Extends c c') {w ring k} (h : IsWire c.plan w ring k) : IsWire c'.plan w ring k := by
  obtain ⟨a, b, d, -⟩ := e.node h.1
  exact ⟨a, b.trans h.2.1, by rw [d]; exact h.2.2⟩
theorem shown_mono (e : Extends c c') {w ring k} (h : IsShown c.plan w ring k) : IsShown c'.plan w ring k := by
  obtain ⟨a, b⟩ := e.shown h.1
  exact ⟨a, by rw [b]; exact h.2⟩
theorem Made.isWire {w x} (h : Made c c' w x) : IsWire c'.plan w.val x.ring x.count.val := ⟨h.has.1, by rw [h.node], by rw [h.node]⟩
theorem Placed.hand {p s} (h : Placed c c' p s) (hf : s.form = none) : Hand c' p s.kind s.ring s.count.val s.senders s.round.val := by
  obtain ⟨a, b⟩ := h.at
  exact ⟨a, by rw [b]; exact ⟨rfl, rfl, rfl, rfl, hf, rfl⟩⟩
theorem card_ne {U : U32} {k : ℕ} (h : k < card U) : U.val ≠ 0 := by
  intro e
  simp [card, members, e] at h
theorem room_le (hw : CheckRing whole) (k : ℕ) : room whole k ≤ 256 * k := by
  rcases hw with rfl | rfl | ⟨_, rfl, -⟩ | rfl | rfl <;> simp only [room] <;> omega
theorem slotOf_zero (hs : c.slot.val = 0) (ring : Ring) : (slotOf c ring).val = 0 := by
  unfold slotOf; split <;> simp [hs]

/-- What the steps of a check keep. -/
structure Quiet (whole : Ring) (c c' : Program) (m top : ℕ) : Prop where
  atom : Grew c c' m
  lines : c'.plan.lines = c.plan.lines
  steps : ∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ s.form = none ∧ s.round.val ≤ top ∧ s.ring = whole
  passes : c.refused = false → c'.refused = false
theorem Quiet.refl (h : Inv c n) (top : ℕ) : Quiet whole c c n top := ⟨.refl h, rfl, fun _ h => .inl h, id⟩
theorem Quiet.trans {c'' : Program} {m top : ℕ} (h : Quiet whole c c' n top) (h' : Quiet whole c' c'' m top) : Quiet whole c c'' m top :=
  ⟨h.atom.trans h'.atom, h'.lines.trans h.lines, fun s hs => (h'.steps s hs).elim (h.steps s) .inr, fun ok => h'.passes (h.passes ok)⟩
theorem Quiet.mono {m top : ℕ} (h : Quiet whole c c' n top) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 20) : Quiet whole c c' m top :=
  ⟨h.atom.mono hm hs, h.lines, h.steps, h.passes⟩

theorem level_spec (hw : CheckRing whole) (h : Inv c n) (hn : n ≤ 2 ^ 31 + 2 ^ 24) {b l top : ℕ} (hb : 2 ≤ b ∧ b ≤ 8)
    (h1 : c.plan.weighed.val + 1 + l ≤ n + 200) (h2 : c.plan.weighed.val + 1 + l ≤ top) : let r := level whole b l c
    (Quiet whole c r.2 (n + 4000) top ∧ Calm c r.2) ∧ Hand r.2 r.1.val .Kept whole (2 * b - 2) c.plan.parties.wide (c.plan.weighed.val + 1 + l) := by
  have e1 : (word (c.plan.weighed.val + 1 + l)).val = c.plan.weighed.val + 1 + l := word_val (by omega)
  have e2 : (word (2 * b - 2)).val = 2 * b - 2 := word_val (by omega)
  have e3 : (word c.plan.steps.val.length).val = c.plan.steps.val.length := word_val (by have := h.1.steps_le; omega)
  have := room_le hw (2 * b - 2)
  obtain ⟨a1, a2, ⟨x, u, a3⟩, a4⟩ := level_grew h (m := n + 4000) (by omega) (count := word (2 * b - 2))
    (round := word (c.plan.weighed.val + 1 + l)) c.plan.parties.wide hw (by rw [e2]; omega) (by omega)
  refine ⟨⟨⟨a1.1, a2, fun s hs => (a3.mem hs).imp_right ?_, fun ok => a4.2 ⟨ok, by omega, by omega, ?_⟩⟩, a1.2⟩, ?_⟩
  · rintro rfl; exact ⟨rfl, by show (word _).val ≤ _; omega, rfl⟩
  · have g := (h.2 ok).1.parties
    exact ⟨card_ne g.2.2.2.2.1, g.2.2.1⟩
  · show Hand _ (word _).val _ _ _ _ _
    rw [e3, ← e1, ← e2]
    exact a3.hand rfl

theorem levels_spec (hw : CheckRing whole) (h : Inv c n) (hn : n ≤ 2 ^ 31 + 2 ^ 23) {blocks : List ℕ} {top : ℕ}
    (hb : ∀ b ∈ blocks, 2 ≤ b ∧ b ≤ 8) (hl : blocks.length ≤ 66) (h1 : c.plan.weighed.val ≤ n) (h2 : c.plan.weighed.val + blocks.length ≤ top) :
    let r := blocks.zipIdx.mapM (fun b => level whole b.1 b.2) c
    (Quiet whole c r.2 (n + 264000) top ∧ Calm c r.2) ∧ r.1.length = blocks.length ∧ ∀ l < blocks.length,
      Hand r.2 (r.1[l]!).val .Kept whole (2 * blocks[l]! - 2) c.plan.parties.wide (c.plan.weighed.val + 1 + l) := by
  obtain ⟨⟨a, b⟩, e⟩ := mapM_inv (fun b : ℕ × ℕ => level whole b.1 b.2) blocks.zipIdx (fun i a c' => (Quiet whole c c' (n + 4000 * i) top ∧ Calm c c') ∧ ∀ l < i,
    Hand c' (a[l]!).val .Kept whole (2 * blocks[l]! - 2) c.plan.parties.wide (c.plan.weighed.val + 1 + l)) c
    ⟨⟨.refl h top, fun _ => id⟩, by simp⟩ fun i hi a c' ha ⟨⟨q1, q0⟩, q2⟩ => by
      have hi : i < blocks.length := by simpa using hi
      have w : c'.plan.weighed = c.plan.weighed := q1.atom.grown.same.2.2.2.2.2.1
      obtain ⟨⟨r1, r0⟩, r2⟩ := level_spec hw q1.atom.inv (by omega) (b := blocks[i]) (l := i) (top := top) (hb _ (List.getElem_mem _))
        (by rw [w]; omega) (by rw [w]; omega)
      simp only [List.getElem_zipIdx, Nat.zero_add]
      refine ⟨⟨q1.trans (r1.mono (by omega) (by omega)), q0.trans r0⟩, fun l hl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · rw [show (a ++ [_])[l]! = a[l]! by simp [List.getElem?_append_left (ha ▸ hl)]]
        exact (q2 l hl).mono r1.atom.grown.ext
      · rw [show (a ++ [(level whole blocks[l] l c').1])[l]! = (level whole blocks[l] l c').1 by simp [← ha], getElem!_pos blocks l hi,
          ← w, ← q1.atom.grown.ext.fixed.2]
        exact r2
  rw [List.length_zipIdx] at a b e
  exact ⟨⟨a.1.mono (by omega) (by omega), a.2⟩, e, b⟩

theorem lastMask_spec (hw : CheckRing whole) (h : Inv c n) (hn : n ≤ 2 ^ 31 + 2 ^ 24) {levels : ℕ}
    (h1 : c.plan.weighed.val + levels + 1 ≤ n + 100) : let r := lastMask whole levels c
    (Quiet whole c r.2 (n + 400) (c.plan.weighed.val + levels + 1) ∧ Calm c r.2) ∧ IsWire r.2.plan r.1.1.val whole 1 ∧
      (r.2.refused = false → Stays r.2 r.1.1.val 0) ∧
      Hand r.2 r.1.2.val .Open whole 1 c.plan.parties.narrow (c.plan.weighed.val + levels + 1) ∧ c.plan.nodes.val.length ≤ r.1.1.val ∧
      (step r.2.plan r.1.2.val).public.isSome := by
  have e1 : (word (c.plan.weighed.val + levels + 1)).val = c.plan.weighed.val + levels + 1 := word_val (by omega)
  have := room_le hw 1
  have e0 : (1#usize).val = 1 := rfl
  obtain ⟨a1, a2, a3, -, -, ⟨op, a4⟩, ⟨G, x, a5, a6, a7, -⟩, a8⟩ := drawn_grew h (m := n + 300) (by omega) .Mask .All (count := 1#usize) hw.ok
    (by rw [e0]; omega)
  have a0 := drawn_calm h (m := n + 300) (by omega) (u := .Mask) nofun (ring := whole) (count := 1#usize) (.inl rfl) (by rw [e0]; omega)
  obtain ⟨b1, b2, -, -, b3, b4⟩ := told_grew a1.inv (m := n + 400) (by omega) (kind := .Open) (ring := whole) (count := 1#usize)
    (round := word (c.plan.weighed.val + levels + 1)) (U := c.plan.parties.narrow) (.inr ⟨rfl, hw⟩) (by rw [e0]; omega) (by omega)
  refine ⟨⟨⟨a1.trans b1, b2.trans a2, fun s hs => (b3.mem hs).imp (a3 ▸ id) ?_,
    fun ok => b4.2 ⟨a8.2 ⟨ok, ⟨trivial, .inl rfl⟩, by simp⟩, by simp, by omega, ?_⟩⟩, a0.trans (.of_eq rfl rfl)⟩,
    wire_mono b1.grown.ext a4.isWire, fun ok => Stays.mono (a1.inv.2 (b1.ok ok)).1 b1.grown
      ⟨a4.has, (congrArg (·.ready.val) a4.node).le, fun G' x' o => .inr ?_⟩, ?_, a4.new, (congrArg (·.public.isSome) b3.at.2).trans rfl⟩
  · rintro rfl; exact ⟨rfl, e1.le, rfl⟩
  · have g := (h.2 ok).1.parties
    rw [a1.grown.ext.fixed.2]
    exact ⟨card_ne g.2.2.2.2.2.1, g.2.2.2.1⟩
  · rcases o with o | o <;> cases a5.symm.trans o
    exact a7
  · rw [← e1]
    exact b3.hand rfl

theorem blinded_spec (hw : CheckRing whole) (h : Inv c n) (hn : n ≤ 2 ^ 31 + 2 ^ 24) {count : Usize} {slots : ℕ} (top : ℕ)
    (hc : count.val ≤ 96) (h0 : c.refused = false → 0 < count.val) (hs : slots < c.plan.terms.slots.val) (h6 : whole = .Six ∨ whole = .Large6 → slots = 0) :
    let r := blinded whole count slots c
    Quiet whole c r.2 (n + 425000) top ∧ r.1.2.length = slots ∧
      (r.2.refused = false → ∀ w ∈ r.1.1 :: r.1.2, IsWire r.2.plan w.val whole count.val ∧ From r.2.plan w.val .Blind) ∧
      ∀ S, Zones S c → ¬ S (unitOf whole) → Zones (fun u => S u ∨ u = unitOf whole) r.2 := by
  have := room_le hw count.val
  have hv := h.1.terms
  have h16 : c.plan.terms.slots.val ≤ 16 := by unfold Valid at hv; omega
  obtain ⟨a1, a2, a3, -, a9, ⟨op, a4⟩, ⟨G, x, a5, a6, a7, -⟩, a8⟩ := drawn_grew h (m := n + 25000) (by omega) .Blind .All (count := count) hw.ok
    (by omega)
  have z0 : ∀ S, Zones S c → ¬ S (unitOf whole) → let d := (drawn .Blind .All whole count false c).2
      Zones (fun u => S u ∨ u = unitOf whole) d ∧ region d.plan (d.plan.regions.val.length - 1) =
        { apartRegion .Blind whole count (slotOf c whole) none with apart := false } := fun S z hS => by
    have new : ¬ spot c .Blind .All whole < c.plan.regions.val.length := fun o => by
      have e := spot_spec c .Blind .All whole o
      have u : (region c.plan (spot c .Blind .All whole)).unit = unitOf whole := congrArg Region.unit e
      exact hS (u ▸ z.2 _ (get_mem o) (congrArg Region.stream e))
    have sp : spot c .Blind .All whole = c.plan.regions.val.length := le_antisymm (spot_le ..) (not_lt.1 new)
    have e : (drawn .Blind .All whole count false c).2.plan.regions.val =
        c.plan.regions.val ++ [{ apartRegion .Blind whole count (slotOf c whole) none with apart := false }] := by
      rw [drawn_regions, h.1.grown_val]
      unfold grown grownAs
      rw [if_neg new, beforeAs_new _ _ _ _ _ new, show spotAs .. = _ from sp, List.set_append_right _ _ le_rfl]
      simp [opensAs, apartRegionAs]
    refine ⟨⟨z.1.drawn h.1 _ _ _ _ _ (by omega) (.inl rfl) fun _ G a b q => hS (q ▸ z.2 G a b), fun G a b => ?_⟩,
      by rw [region, e, List.length_append, List.length_singleton, Nat.add_sub_cancel, getElem!_snoc]⟩
    exact (List.mem_append.1 (e ▸ a)).imp (z.2 G · b) fun o => by rw [List.mem_singleton.1 o]; rfl
  set a := drawn .Blind .All whole count false c
  have hr := a1.inv.1.regions_le
  obtain ⟨⟨b1, b2⟩, b3⟩ := mapM_inv (fun s => apart .Blind whole count (word s) (some (word (a.2.plan.regions.val.length - 1))))
    (List.range' 1 slots) (fun i l c' => Quiet whole c c' (n + 25000 * (i + 1)) top ∧ (Extends a.2 c' ∧ (c'.refused = false →
      ∀ w ∈ a.1 :: l, IsWire c'.plan w.val whole count.val ∧ From c'.plan w.val .Blind) ∧ ∀ S, Zones S c → ¬ S (unitOf whole) →
        Zones (fun u => S u ∨ u = unitOf whole) c' ∧ region c'.plan (a.2.plan.regions.val.length - 1) =
          { apartRegion .Blind whole count (slotOf c whole) none with apart := false })) a.2
    ⟨⟨a1, a2, fun s hs => .inl (a3 ▸ hs), fun ok => a8.2 ⟨ok, ⟨trivial, .inl rfl⟩, h0 ok⟩⟩, .refl _, fun _ w hw => by
      rw [List.mem_singleton.1 hw]
      exact ⟨a4.isWire, G, x, a5, a7⟩, z0⟩
    fun i hi l c' _ ⟨q1, q2, q3, q4⟩ => by
      have hi : i < slots := by simpa using hi
      have lt : a.2.plan.regions.val.length - 1 < c'.plan.regions.val.length := by have := q2.regions.1; omega
      have wv : (word (a.2.plan.regions.val.length - 1)).val = _ := word_val (by omega)
      simp only [List.getElem_range', Nat.one_mul]
      obtain ⟨r1, r2, r3, ⟨op, r4⟩, ⟨G, x, r5, r6, r7, -⟩, r8⟩ := apart_grew q1.atom.inv (m := n + 25000 * (i + 1 + 1)) (by omega) .Blind
        (count := count) (slot := word (1 + i)) (copy := some (word (a.2.plan.regions.val.length - 1))) hw.ok (by omega)
        (by rw [word_val (by omega), q1.atom.grown.ext.fixed.1]; omega) fun j hj => by rw [← Option.some.inj hj, wv]; exact lt
      refine ⟨⟨q1.atom.trans r1, r2.trans q1.lines, fun s hs => q1.steps s (r3 ▸ hs), fun ok => r8.2 ⟨q1.passes ok, h0 ok⟩⟩,
        q2.trans r1.grown.ext, fun ok w hw => ?_, fun S z hS => ?_⟩
      · rw [← List.cons_append, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · have := q3 (r1.ok ok) w hw
          exact ⟨wire_mono r1.grown.ext this.1, this.2.mono (q1.atom.inv.2 (r1.ok ok)).1 r1.grown this.1.1⟩
        · exact ⟨r4.isWire, G, x, r5, r7⟩
      · obtain ⟨y1, y2⟩ := q4 S z hS
        have s := q1.atom.inv.1
        refine ⟨⟨y1.1.apart s _ _ _ _ _ (by omega) fun j hj => ?_, fun H hH b => ?_⟩, ?_⟩
        · rw [← Option.some.inj hj, wv]
          refine ⟨?_, lt, _, false, .inr rfl, y2⟩
          rcases hw with rfl | rfl | ⟨_, rfl, -⟩ | rfl | rfl
          iterate 3 simp [unitOf]
          exacts [absurd (h6 (.inl rfl)) (by omega), absurd (h6 (.inr rfl)) (by omega)]
        · rw [apart_regions, s.snoc_regions] at hH
          exact (List.mem_append.1 hH).elim (y1.2 H · b) fun o => .inr (by rw [List.mem_singleton.1 o]; rfl)
        · rw [region, apart_regions, s.snoc_regions, getElem!_snoc_lt _ lt]; exact y2
  rw [List.length_range'] at b1 b3
  exact ⟨b1.mono (by omega) (by omega), b3, b2.2.1, fun S z hS => (b2.2.2 S z hS).1⟩

end Refine.SeedEngine.Batch.Build
