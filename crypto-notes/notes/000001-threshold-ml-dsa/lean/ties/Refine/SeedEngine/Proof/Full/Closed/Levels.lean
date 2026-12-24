import Refine.SeedEngine.Proof.Full.Closed.Atoms
/-! # The places and the blinds of one check ring -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Closed
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card Makes addNode addShown addStep addLine told bare knows one upto word_val vec_val snoc_val vec_nil
  need_refused le_most most_le afterOf ownersOf opening roundsOf)
variable {c d e : Program} {n m : ℕ} {whole : Ring}

/-- Place p has no form, and this kind, ring, count, panel and round. -/
def Hand (c : Program) (p : ℕ) (kind : Kind) (ring : Ring) (count : ℕ) (U : U32) (round : ℕ) : Prop :=
  p < c.plan.steps.val.length ∧ (step c.plan p).kind = kind ∧ (step c.plan p).ring = ring ∧ (step c.plan p).count.val = count ∧
    (step c.plan p).senders = U ∧ (step c.plan p).form = none ∧ (step c.plan p).round.val = round
theorem Hand.mono (g : Grown c d) {p kind ring count U round} (h : Hand c p kind ring count U round) : Hand d p kind ring count U round := by
  obtain ⟨h1, h2⟩ := g.step h.1
  exact ⟨h1, by rw [h2]; exact h.2⟩
theorem Placed.hand {s k r} (h : Placed c d s) (hf : s.form = none) (hk : s.count.val = k) (hr : s.round.val = r) :
    Hand d c.plan.steps.val.length s.kind s.ring k s.senders r :=
  ⟨h.step.1, by rw [h.step.2]; exact ⟨rfl, rfl, hk, rfl, hf, hr⟩⟩
theorem whole_facts (hw : Whole whole) (k : ℕ) : Served whole ∧ whole ≠ .Bit ∧ room whole k ≤ 26 * k := by
  rcases hw with rfl | rfl | rfl <;> simp [Served, PlainRing, room, Build.room] <;> omega
/-- The lines stay, and new places have no form. -/
def Calm (c d : Program) : Prop := d.plan.lines = c.plan.lines ∧ ∀ s ∈ d.plan.steps.val, s ∈ c.plan.steps.val ∨ s.form = none
theorem Calm.refl (c : Program) : Calm c c := ⟨rfl, fun _ => .inl⟩
theorem Calm.trans (h : Calm c d) (h' : Calm d e) : Calm c e := ⟨h'.1.trans h.1, fun s hs => (h'.2 s hs).elim (h.2 s) .inr⟩
theorem Calm.of (h1 : d.plan.lines = c.plan.lines) (h2 : d.plan.steps = c.plan.steps) : Calm c d := ⟨h1, fun _ x => .inl (h2 ▸ x)⟩
theorem Placed.calm {s} (h : Placed c d s) (h1 : d.plan.lines = c.plan.lines) (hf : s.form = none) : Calm c d :=
  ⟨h1, fun _ ht => (List.mem_append.1 (h ▸ ht)).imp id fun y => (congrArg Step.form (List.mem_singleton.1 y)).trans hf⟩

variable (hw : Whole whole) (h : Good c n) {p : Use → program.Unit → Prop}
include hw h
theorem levels_spec (hn : n ≤ 2 ^ 31 + 2 ^ 22) (U : U32) {l : List ℕ} (hb : ∀ b ∈ l, 2 ≤ b ∧ b ≤ 8) (hl : l.length ≤ 66) {w : ℕ} (h1 : w ≤ n)
    (hp : ∀ y, p .Mask y) (nb : Streams p c) : let r := levels whole U l w c
    Atom c r.2 (n + 26400) ∧ Calm c r.2 ∧ Streams p r.2 ∧ r.1.length = l.length ∧
      (r.2.refused = false → ∀ i < l.length, Hand r.2 (r.1[i]!).val .Kept whole (2 * l[i]! - 2) U (w + 1 + i)) := by
  obtain ⟨a, ⟨b1, b2⟩, r, q⟩ := loop_atoms (fun b : ℕ × ℕ => level whole U b.1 (w + 1 + b.2)) 400 (n + 26400) (fun d => Calm c d ∧ Streams p d)
    (fun _ _ => True) (fun b y d => Hand d y.val .Kept whole (2 * b.1 - 2) U (w + 1 + b.2)) c n (fun _ _ _ _ _ g x => x.mono g) l.zipIdx
    (fun x hx d m _ _ a ⟨j1, j2⟩ => by
      have x1 := hb _ (List.fst_mem_of_mem_zipIdx hx)
      have x2 : x.2 < l.length := by simpa using List.snd_lt_of_mem_zipIdx hx
      obtain ⟨w1, w2, w3⟩ := whole_facts hw (2 * x.1 - 2)
      have e1 : (word (w + 1 + x.2)).val = w + 1 + x.2 := word_val (by omega)
      have e2 : (word (2 * x.1 - 2)).val = 2 * x.1 - 2 := word_val (by omega)
      have e3 : (word d.plan.steps.val.length).val = _ := word_val (by have := a.good.1.room; omega)
      obtain ⟨y1, y2, y3, y4, -⟩ := masked_atom a.good (m := m + 400) (by omega) (kind := .Kept) (count := word (2 * x.1 - 2))
        (round := word (w + 1 + x.2)) (U := U) (known := 0#u32) (family := .All) w1 (by rw [e2]; omega) (by omega) (.inr ⟨rfl, rfl, hw⟩)
      refine ⟨y1, ⟨j1.trans (y4.calm y2 rfl), y3 p (hp _) j2⟩, trivial, fun _ => ?_⟩
      show Hand _ (word _).val _ _ _ _ _
      rw [e3]
      exact y4.hand rfl e2 e1) c n le_rfl (by rw [List.length_zipIdx]; omega) (.refl h) ⟨.refl c, nb⟩
  rw [List.length_zipIdx] at a
  refine ⟨a.mono (by omega) (by omega), b1, b2, r.length_eq.symm.trans List.length_zipIdx, fun ok i hi => ?_⟩
  have := forall₂_get (q ok) (i := i) (by rwa [List.length_zipIdx])
  rwa [List.getElem_zipIdx, Nat.zero_add, ← getElem!_pos l i hi] at this
theorem lastMask_spec (hn : n ≤ 2 ^ 31 + 2 ^ 23) (U : U32) (l : List ℕ) {round : ℕ} (h1 : round ≤ n + 100) (hp : ∀ y, p .Mask y)
    (nb : Streams p c) : let r := lastMask whole U l round c
    Atom c r.2 (n + 100) ∧ Calm c r.2 ∧ Streams p r.2 ∧ match r.1 with
      | none => l = []
      | some a => l ≠ [] ∧ IsWire r.2.plan a.1.val whole 1 ∧ (r.2.refused = false → Stays r.2 a.1.val 0) ∧
          Hand r.2 a.2.val .Open whole 1 U round ∧ c.plan.nodes.val.length ≤ a.1.val := by
  unfold lastMask
  dsimp only
  split <;> rename_i x
  · exact ⟨.refl (h.mono (by omega) (by omega)), .refl c, nb, x⟩
  have e1 : (word round).val = round := word_val (by omega)
  obtain ⟨w1, w2, w3⟩ := whole_facts hw 1
  have e0 : (1#usize).val = 1 := rfl
  obtain ⟨a1, a2, a3, a4, ⟨op, a5⟩, a6⟩ := drawn_atom h (m := n + 50) (by omega) (u := .Mask) rfl .All (count := 1#usize) w1 (by rw [e0]; omega)
  obtain ⟨b1, b2, b3, b4, b5⟩ := told_atom a1.good (m := n + 100) (by omega) (kind := .Open) (count := 1#usize) (round := word round) (U := U) w1
    (by rw [e0]; omega) (by omega) (.inr ⟨rfl, hw⟩)
  refine ⟨a1.trans b1, (Calm.of a3 a2).trans (b4.calm b2 rfl), (a4 p (hp _) nb).same b1.grown b3, x, b1.grown.wider.isWire a5.isWire,
    fun ok => Stays.mono (a1.core (b1.ok ok)) b1.grown ⟨a5.has (b1.ok ok), (congrArg (·.ready.val) a5.node).le,
      fun _ _ _ => .inr (a6 (b1.ok ok)).1⟩, ?_, a5.new.1⟩
  rw [b5]
  exact b4.hand rfl rfl e1
theorem blinds_spec (hn : n ≤ 2 ^ 31 + 2 ^ 23) {count : Usize} {slots : ℕ} (hc : count.val ≤ 96) (hs : slots < c.plan.terms.slots.val)
    {S : List program.Unit} (hS : unitOf whole ∉ S) (nb : Streams (fun u y => u = .Blind → y ∈ S) c) :
    let a := drawn .Blind .All whole count false c
    let b := (List.range' 1 slots).mapM (m := Makes)
      (fun s => apart .Blind whole count (word s) (some (word (a.2.plan.regions.val.length - 1)))) a.2
    Atom c b.2 (n + 42000) ∧ Calm c b.2 ∧ Streams (fun u y => u = .Blind → y ∈ unitOf whole :: S) b.2 ∧ b.1.length = slots ∧
      (b.2.refused = false → ∀ w ∈ a.1 :: b.1, IsWire b.2.plan w.val whole count.val ∧ From b.2.plan w.val .Blind) := by
  obtain ⟨w1, -, w3⟩ := whole_facts hw count.val
  have h16 := h.1.slots_le.1
  obtain ⟨a1, a2, a3, a4, ⟨op, a5⟩, a6⟩ := drawn_atom h (m := n + 2600) (by omega) (u := .Blind) rfl .All (count := count) w1 (by omega)
  have pos := (h.1.drawnIn_grows .Blind .All whole count 0#u32 false).2
  obtain ⟨-, -, lt, -⟩ := found_facts h.1 .Blind .All whole 0#u32
  obtain ⟨-, -, -, len, -⟩ := drawnIn_appends h.1 .Blind .All whole count 0#u32 false (by omega)
  intro a
  replace len : a.2.plan.regions.val.length = _ := len
  have nb1 := a4 (fun u y => u = .Blind → y ∈ unitOf whole :: S) (fun _ => List.mem_cons_self) fun ok G hG x => List.mem_cons_of_mem _ (nb ok G hG x)
  have un (ok : a.2.refused = false) : (region a.2.plan (a.2.plan.regions.val.length - 1)).unit = unitOf whole := by
    obtain ⟨r, r1, r2, r3, r4⟩ := (a6 ok).2
    by_cases o : r < c.plan.regions.val.length
    · exact absurd (r3 ▸ (a1.grown.wider.parts o).2.2.1 ▸ nb (a1.ok ok) _ (mem_get o) ((a1.grown.streams r o).symm.trans r2)) hS
    · rw [← r4 (not_lt.1 o)]; exact r3
  have rm := a1.good.1.room
  have ew : (word (a.2.plan.regions.val.length - 1)).val = _ := word_val (by show (drawn ..).2.plan.regions.val.length - 1 < _; omega)
  obtain ⟨b1, ⟨b2, b3⟩, b4, b5⟩ := loop_atoms (fun s => apart .Blind whole count (word s) (some (word (a.2.plan.regions.val.length - 1)))) 2600
    (n + 42000) (fun d => Calm a.2 d ∧ Streams (fun u y => u = .Blind → y ∈ unitOf whole :: S) d) (fun _ _ => True)
    (fun _ y d => IsWire d.plan y.val whole count.val ∧ From d.plan y.val .Blind) a.2 (n + 2600)
    (fun _ _ _ _ g e x => ⟨e.wider.isWire x.1, From.mono g e x.1.1 x.2⟩) (List.range' 1 slots) (fun s hs d m _ _ e ⟨j1, j2⟩ => by
      have := List.mem_range'_1.1 hs
      have W := e.grown.wider
      have := W.regions
      obtain ⟨y1, y2, y3, y4, y5, y6⟩ := apart_atom e.good (m := m + 2600) (by omega) (u := .Blind) rfl (count := count) (slot := word s)
        (copy := some (word (a.2.plan.regions.val.length - 1))) w1 (by omega)
        (by rw [word_val (by omega), W.terms, a1.grown.wider.terms]; omega) (by rintro _ ⟨⟩; rw [ew]; omega)
        (by rintro ok _ ⟨⟩; rw [ew, (W.parts (by omega)).2.2.1]; exact un (e.ok ok))
      exact ⟨y1, ⟨j1.trans (.of y3 y2), y6 _ (fun _ => List.mem_cons_self) j2⟩, trivial, fun ok => ⟨y4.isWire, y5 ok⟩⟩)
    a.2 (n + 2600) le_rfl (by rw [List.length_range']; omega) (.refl a1.good) ⟨.refl _, nb1⟩
  rw [List.length_range'] at b1
  refine ⟨a1.trans (b1.mono (by omega) (by omega)), (Calm.of a3 a2).trans b2, b3, b4.length_eq.symm.trans List.length_range', fun ok w hw => ?_⟩
  rcases List.mem_cons.1 hw with rfl | hw
  · exact ⟨b1.grown.wider.isWire a5.isWire, From.mono (a1.core (b1.ok ok)) b1.grown a5.new.2 (a6 (b1.ok ok)).1⟩
  · obtain ⟨_, -, x⟩ := forall₂_right (b5 ok) hw
    exact x

end Refine.SeedEngine.Batch.Full.Closed
