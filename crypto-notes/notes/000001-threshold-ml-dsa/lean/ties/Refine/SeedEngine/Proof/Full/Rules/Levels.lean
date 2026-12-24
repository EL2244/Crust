import Refine.SeedEngine.Proof.Full.Rules.Places
import Refine.SeedEngine.Proof.Full.Rules.Marks
import Refine.SeedEngine.Proof.Full.Rings
/-! # The places and wires of a check in a run -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes most bare told vec_val snoc_val word_val need_refused vec_nil)
open Code
variable [M : Mode] {c d e : Program} {m k n top : ℕ}

/-- d has grown from c by places with no form, up to round top. -/
structure Stage (c d : Program) (m top : ℕ) : Prop where
  firm : Firm d m
  marks : Marks c d m
  app : ∃ N U T, Appends c d N U T [] ∧ Newer c T ∧ ∀ s ∈ T, s.form = none ∧ s.round.val ≤ top
  core : d.refused = false → Core d
theorem Stage.refl (h : Firm c n) (g : c.refused = false → Core c) : Stage c c n top :=
  ⟨h, .refl h.under, ⟨_, _, _, .refl c, newer_nil c, by simp⟩, g⟩
theorem Stage.trans (a : Stage c d m top) (b : Stage d e k top) : Stage c e k top := by
  obtain ⟨N, U, T, a1, a2, a3⟩ := a.app
  obtain ⟨N', U', T', b1, b2, b3⟩ := b.app
  exact ⟨b.firm, a.marks.trans b.marks, ⟨_, _, _, a1.trans b1, a2.append a1 b2, fun s hs => (List.mem_append.1 hs).elim (a3 s) (b3 s)⟩, b.core⟩
theorem Stage.mono (a : Stage c d m top) (hk : m ≤ k) (hs : k < 2 ^ 32 - 2 ^ 22) : Stage c d k top :=
  ⟨a.firm.mono hk hs, a.marks.mono hk, a.app, a.core⟩
theorem Marks.firm (a : Marks c d m) (h : Firm d k) : Marks c d k := { a with under := h.under }
/-- A place of the check. -/
def IsLevel (P : Plan) (p : ℕ) (kind : Kind) (ring : Ring) (count : ℕ) (U : U32) (round : ℕ) : Prop := p < P.steps.val.length ∧
  (step P p).kind = kind ∧ (step P p).ring = ring ∧ (step P p).count.val = count ∧ (step P p).senders = U ∧ (step P p).form = none ∧
  (step P p).round.val = round
omit M in
theorem IsLevel.mono {P Q : Plan} (W : Wider P Q) {p kind ring count U round} (h : IsLevel P p kind ring count U round) :
    IsLevel Q p kind ring count U round := ⟨h.1.trans_le W.steps.length_le, W.step h.1 ▸ h.2⟩
/-- Wire w reads a region from number a on with the stream u. -/
def Reads (P : Plan) (w a : ℕ) (u : Use) : Prop := w < P.nodes.val.length ∧ ∃ G x, (node P w).op = .Drawn G x ∧ a ≤ G.val ∧
  G.val < P.regions.val.length ∧ plainUse (region P G.val).stream = u
omit M in
theorem Reads.mono {P Q : Plan} (W : Wider P Q) {w a b u} (hb : b ≤ a) (h : Reads P w a u) : Reads Q w b u := by
  obtain ⟨h1, G, x, h2, h3, h4, h5⟩ := h
  exact ⟨h1.trans_le W.nodes, G, x, (W.op h1).trans h2, hb.trans h3, h4.trans_le W.regions, (W.parts h4).1.trans h5⟩
omit M in
theorem whole_kind {ring : Ring} (hw : Whole ring) : Served ring ∧ ring ≠ .Bit := by
  rcases hw with rfl | rfl | rfl <;> simp [Served, PlainRing]

/-- A check ring. -/
def Checks (ring : Ring) : Prop := Whole ring ∨ WireRing ring ∧ ∃ n, ring = .L n
theorem Checks.wire {ring : Ring} (h : Checks ring) : WireRing ring ∧ ring ≠ .Bit :=
  h.elim (fun x => ⟨(whole_kind x).1.wire, (whole_kind x).2⟩) fun ⟨x, _, e⟩ => ⟨x, e ▸ nofun⟩
theorem Checks.plainly {ring : Ring} (x : Checks ring) (h : Firm d m) (g : Core d) (round : Usize) {kind : Kind} {count : Usize} (U : U32)
    (hk : kind = .Kept ∨ kind = .Open) (hc : count.val < cap)
    (hw : kind = .Open → ∃ w < d.plan.nodes.val.length, (node d.plan w).ring = ring := by nofun) : Plainly d (bare round kind ring count U) :=
  plainly_wide g round U x.wire.1 (fun _ => hk.imp id .inl) hc (fun y =>
    ⟨h.mode.trans (x.wire.1.elim (fun z => (z.resolve_left y).1) (·.1)), hk, (x.resolve_left fun z => y (whole_kind z).1).2⟩)
    fun _ => x.imp id fun y => ⟨y.2, hw⟩
theorem level_stage (h : Firm d m) (g : d.refused = false → Core d) {q : ℕ} (hs : m + q < 2 ^ 32 - 2 ^ 22) {ring : Ring} (hw : Checks ring)
    (hq : room ring 14 + 36 ≤ q) (U : U32) {b round : ℕ} (hb : b ≤ 8) (h1 : round ≤ m) (h2 : round ≤ top) :
    Stage d (level ring U b round d).2 (m + q) top ∧
      IsLevel (level ring U b round d).2.plan (level ring U b round d).1.val .Kept ring (2 * b - 2) U round := by
  obtain ⟨hr, nb⟩ := hw.wire
  have f := (h.level hs hr U (b := b) (round := round) hb (by omega) (by omega)).1
  have e1 : (word (2 * b - 2)).val = 2 * b - 2 := word_val (by omega)
  have e2 : (word round).val = round := word_val (by omega)
  have r := room_mono ring (show (word (2 * b - 2)).val ≤ 14 by omega)
  have x : (level ring U b round d).2 = (maskedIn (bare (word round) .Kept ring (word (2 * b - 2)) U) .All 0#u32 0#u32 d).2 := rfl
  have x' : (level ring U b round d).1.val = d.plan.steps.val.length := word_val (by have := h.room; omega)
  rw [x'] at *
  rw [x] at *
  have hm : m + room (bare (word round) .Kept ring (word (2 * b - 2)) U).ring (bare (word round) .Kept ring (word (2 * b - 2)) U).count.val < 2 ^ 32 := by
    show m + room ring (word (2 * b - 2)).val < _; omega
  obtain ⟨a, -, -, -⟩ := maskedIn_appends h _ .All 0#u32 0#u32 hm
  have mk := ((Marks.refl h.under).maskedIn _ .All 0#u32 0#u32 (by omega) fun G hG => by have := h.region_len hG; omega).1.firm f
  refine ⟨⟨f, mk, ⟨_, _, _, a, newer_masked h _ _ rfl, fun s hs => List.mem_singleton.1 hs ▸ ⟨rfl, e2.trans_le h2⟩⟩, fun ok => ?_⟩,
    by rw [a.lengths.2.2.1]; simp, ?_⟩
  · have g := g (a.refused ok)
    exact g.maskedIn h .All 0#u32 0#u32 (hw.plainly h g _ U (.inl rfl) (by rw [e1]; unfold cap; omega)) hm
      (by rw [listed_zero]; nofun) ok (.inr ⟨rfl, rfl, fun _ => nb⟩) (safe_all _)
  · rw [show step _ d.plan.steps.val.length = _ from a.step_new 0]
    exact ⟨rfl, rfl, e1, rfl, rfl, e2⟩
theorem levels_stage {ring : Ring} (hw : Checks ring) {q : ℕ} (hq : room ring 14 + 36 ≤ q) (U : U32) (w : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (d : Program) (m : ℕ), Firm d m → (d.refused = false → Core d) → m + q * l.length < 2 ^ 32 - 2 ^ 22 → (∀ b ∈ l, b.1 ≤ 8 ∧ w + 1 + b.2 ≤ m ∧ w + 1 + b.2 ≤ top) →
    let x := l.mapM (m := Makes) (fun b => level ring U b.1 (w + 1 + b.2)) d
    Stage d x.2 (m + q * l.length) top ∧ List.Forall₂ (fun b p => IsLevel x.2.plan p.val .Kept ring (2 * b.1 - 2) U (w + 1 + b.2)) l x.1
  | [], _, _, h, g, _, _ => ⟨.refl h g, .nil⟩
  | b :: l, d, m, h, g, hs, hb => by
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ q, ← Nat.add_assoc] at hs ⊢
    obtain ⟨b1, b2, b3⟩ := hb b List.mem_cons_self
    obtain ⟨a1, a2⟩ := level_stage h g ((Nat.le_add_right ..).trans_lt hs) hw hq U b1 b2 b3
    obtain ⟨a3, a4⟩ := levels_stage hw hq U w l _ _ a1.firm a1.core hs fun y hy => by
      have := hb y (List.mem_cons_of_mem _ hy); omega
    rw [mapM_cons']
    exact ⟨a1.trans a3, .cons (a2.mono a3.marks.wider) a4⟩
theorem last_stage (h : Firm d m) (g : d.refused = false → Core d) (hs : m + 200 < 2 ^ 32 - 2 ^ 22) {ring : Ring} (hw : Whole ring) (U : U32)
    (l : List ℕ) {round : ℕ} (h1 : round ≤ m) (h2 : round ≤ top) : let x := lastMask ring U l round d
    Stage d x.2 (m + 200) top ∧ (x.1.isSome ↔ l ≠ []) ∧ (x.2.refused = false → ∀ a ∈ x.1, IsWire x.2.plan a.1.val ring 1 ∧
      d.plan.nodes.val.length ≤ a.1.val ∧ Reads x.2.plan a.1.val 0 .Mask ∧ (∀ s ∈ x.2.plan.steps.val, a.1 ∉ spent s) ∧
      IsLevel x.2.plan a.2.val .Open ring 1 U round) := by
  obtain ⟨hr, nb⟩ := whole_kind hw
  have f := (h.lastMask (by omega) hr U l h1).1.mono (m := m + 200) (by omega) hs
  unfold lastMask at *
  split
  · exact ⟨(Stage.refl h g).mono (by omega) hs, by simp [*], fun _ _ ha => by cases ha⟩
  rename_i ne
  rw [if_neg ne] at f
  have r := room_le26 hr (k := 1)
  have rm := h.room
  have e2 : (word round).val = round := word_val (by omega)
  have hm : m + room ring (1#usize).val < 2 ^ 32 := by show m + room ring 1 < _; omega
  have f0 := h.drawnIn (m := m + 30) (by omega) .Mask .All hr.wire (count := 1#usize) 0#u32 false (by rw [listed_zero]; simp; omega) (by simp)
  obtain ⟨a0, -, -⟩ := drawnIn_appends h .Mask .All ring 1#usize 0#u32 false hm
  have m0 := (Marks.refl h.under).drawnIn (.inr (.inl rfl)) .All ring 1#usize 0#u32 false (by omega) fun G hG => by
    have := h.region_len hG; omega
  have g0 := fun ok => (g (a0.refused ok)).drawnIn h .Mask .All hr.wire 1#usize 0#u32 false hm (by unfold cap; simp) (by rw [listed_zero]; nofun) ok
    (safe_all _)
  have fr := fun ok => (drawn_from h (g ok) .Mask .All ring 1#usize 0#u32 false hm).1 0 (by omega)
  have nd := (a0.node_new 0).trans (drawnNodes_get .Mask .All ring 1#usize 0#u32 false (by omega))
  have l0 := a0.lengths
  rw [drawnNodes_length, listed_zero] at l0
  simp only [drawn] at f ⊢
  generalize (drawnIn .Mask .All ring 1#usize 0#u32 false d).2 = d0 at *
  obtain ⟨a1, e1, -⟩ := told_appends f0 (bare (word round) .Open ring 1#usize U)
  have m1 := (m0.told (bare (word round) .Open ring 1#usize U) ⟨rfl, vec_nil⟩ (by omega)).firm f
  have wn : (word d.plan.nodes.val.length).val = _ := word_val (by omega)
  have l1 := a1.lengths
  refine ⟨⟨f, m1, ⟨_, _, _, a0.trans a1, (newer_nil d).append a0 (newer_told f0 _ ⟨rfl, rfl, vec_nil, rfl⟩), fun s hs => ?_⟩, fun ok => ?_⟩,
    by simp [ne], fun ok => ?_⟩
  · obtain rfl : s = _ := by simpa using hs
    exact ⟨rfl, e2.trans_le h2⟩
  · have g := g0 (a1.refused ok)
    exact g.told f0 (plainly_bare g _ U hr (fun _ => .inr (.inl rfl)) (by unfold cap; simp) fun _ => hw) ok (.inr (.inl ⟨rfl, fun _ => nb⟩))
  · rintro _ ⟨⟩
    have ok0 := a1.refused ok
    have lt : d.plan.nodes.val.length < d0.plan.nodes.val.length := by simp at l0; omega
    dsimp only
    rw [e1, wn, word_val (n := d0.plan.steps.val.length) (by have := f0.room; omega)]
    refine ⟨a1.wider.isWire ⟨lt, by rw [show node d0.plan d.plan.nodes.val.length = _ from nd], by
      rw [show node d0.plan d.plan.nodes.val.length = _ from nd]; rfl⟩, le_rfl, Reads.mono a1.wider le_rfl ?_, fun s hs y => ?_,
      by rw [l1.2.2.1]; exact Nat.lt_succ_self _, ?_⟩
    · obtain ⟨G, x, y1, y2⟩ := fr (a0.refused ok0)
      exact ⟨lt, G, x, y1, Nat.zero_le _, (drawn_lt ((g0 ok0).nodes _ lt) y1).1, y2⟩
    · rw [a1.steps, a0.steps, List.append_nil] at hs
      rcases List.mem_append.1 hs with hs | hs
      · have := ((g (a0.refused ok0)).masks.2 s hs _ y).1; omega
      · rw [List.mem_singleton.1 hs] at y; simp [spent, toldStep, bare] at y
    · rw [show step _ d0.plan.steps.val.length = _ from a1.step_new 0]
      exact ⟨rfl, rfl, rfl, rfl, rfl, e2⟩
theorem apart_stage (h : Firm d m) (g : d.refused = false → Core d) (hs : m + 1700 < 2 ^ 32 - 2 ^ 22) {ring : Ring} (hr : Served ring)
    {count slot : Usize} {copy : Option Usize} (hc : count.val ≤ 62) (h1 : slot.val < d.plan.terms.slots.val)
    (h2 : ∀ i ∈ copy, i.val < d.plan.regions.val.length ∧ (region d.plan i.val).unit = unitOf ring) :
    let x := apart .Blind ring count slot copy d
    Stage d x.2 (m + 1700) top ∧ Reads x.2.plan x.1.val d.plan.regions.val.length .Blind ∧
      d.plan.regions.val.length < x.2.plan.regions.val.length ∧ (region x.2.plan d.plan.regions.val.length).unit = unitOf ring := by
  have r := room_le26 hr (k := count.val)
  have sl := h.slots_le.1
  have rm := h.room
  have f := h.apart (m := m + 1700) hs .Blind hr.wire (count := count) (slot := slot) (copy := copy) (by omega) (by omega) (by omega) fun i hi => (h2 i hi).1
  obtain ⟨a, e1, e2, -⟩ := apart_appends h .Blind ring count slot copy
  have mk := ((Marks.refl h.under).apart (.inr (.inr rfl)) ring count slot copy (by omega)).firm f
  have g1 := fun ok => ((g (a.refused ok)).apart h .Blind hr.wire count slot copy (by omega) (by unfold cap; omega) h1 h2 ok
    (hr.apartsafe (u := .Blind) nofun _ _ _)).1
  intro x
  have new : region x.2.plan d.plan.regions.val.length = apartRegion d .Blind ring count slot copy := by
    unfold region; rw [e2]; exact get_right _ _ 0
  have wr : (word d.plan.regions.val.length).val = _ := word_val (by omega)
  have lr : d.plan.regions.val.length < x.2.plan.regions.val.length := by rw [e2]; simp
  refine ⟨⟨f, mk, ⟨_, _, _, a, newer_nil d, by simp⟩, g1⟩, ⟨by rw [e1, a.lengths.1]; simp, _, _, by rw [e1]; exact congrArg Node.op (a.node_new 0),
    wr.ge, wr.trans_lt lr, by rw [wr, new]; rfl⟩, lr, by rw [new]; rfl⟩
theorem copies_stage {ring : Ring} (hr : Served ring) {count first : Usize} (hc : count.val ≤ 62) (w : Wire) (p : ℕ → Prop) (a : ℕ) :
    ∀ (l : List ℕ) (d : Program) (m : ℕ), Firm d m → (d.refused = false → Core d) → m + 1700 * l.length < 2 ^ 32 - 2 ^ 22 →
    (∀ s ∈ l, s < d.plan.terms.slots.val) → first.val < d.plan.regions.val.length → (region d.plan first.val).unit = unitOf ring →
    a ≤ d.plan.regions.val.length → Reads d.plan w.val a .Blind →
    let x := l.mapM (m := Makes) (fun s => if p s then apart .Blind ring count (word s) (some first) else pure w) d
    Stage d x.2 (m + 1700 * l.length) top ∧ ∀ y ∈ x.1, Reads x.2.plan y.val a .Blind
  | [], _, _, h, g, _, _, _, _, _, _ => ⟨.refl h g, fun _ hy => absurd hy List.not_mem_nil⟩
  | s :: l, d, m, h, g, hs, hl, h1, h2, h3, h4 => by
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ 1700, ← Nat.add_assoc] at hs ⊢
    have hs' : m + 1700 < 2 ^ 32 - 2 ^ 22 := (Nat.le_add_right ..).trans_lt hs
    have one : Stage d ((if p s then apart .Blind ring count (word s) (some first) else pure w : Makes Wire) d).2 (m + 1700) top ∧
        Reads ((if p s then apart .Blind ring count (word s) (some first) else pure w : Makes Wire) d).2.plan
          ((if p s then apart .Blind ring count (word s) (some first) else pure w : Makes Wire) d).1.val a .Blind := by
      split
      · obtain ⟨x1, x2, -⟩ := apart_stage (top := top) h g hs' hr (slot := word s) (copy := some first) hc
          ((word_le s).trans_lt (hl s List.mem_cons_self)) (by rintro _ ⟨⟩; exact ⟨h1, h2⟩)
        exact ⟨x1, x2.mono (.refl _) h3⟩
      · exact ⟨(Stage.refl h g).mono (Nat.le_add_right ..) hs', h4⟩
    have W := one.1.marks.wider
    obtain ⟨a3, a4⟩ := copies_stage hr hc w p a l _ _ one.1.firm one.1.core hs (fun y hy => W.terms ▸ hl y (List.mem_cons_of_mem _ hy))
      (h1.trans_le W.regions) ((W.parts h1).2.2.1.trans h2) (h3.trans W.regions) (h4.mono W le_rfl)
    rw [mapM_cons']
    exact ⟨one.1.trans a3, fun y hy =>
      (List.mem_cons.1 hy).elim (fun e => by rw [e]; exact one.2.mono a3.marks.wider le_rfl) (a4 y)⟩

end Refine.SeedEngine.Batch.Full
