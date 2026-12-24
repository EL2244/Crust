import Refine.SeedEngine.Proof.Full.Closed.Base
/-! # The parts of the link and of the check -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Closed
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card Makes addNode addShown addStep addLine told bare knows one upto word_val vec_val snoc_val vec_nil
  need_refused le_most most_le afterOf ownersOf opening roundsOf)
variable {c d : Program} {n m : ℕ}

/-- w is a new wire x. -/
structure Made (c d : Program) (w : Wire) (x : Node) : Prop where
  new : c.plan.nodes.val.length ≤ w.val ∧ w.val < d.plan.nodes.val.length
  node : node d.plan w.val = x
  has : d.refused = false → Own d w.val
theorem Made.isWire {w x} (h : Made c d w x) : IsWire d.plan w.val x.ring x.count.val := ⟨h.new.2, by rw [h.node], by rw [h.node]⟩
/-- s is the one new place. -/
def Placed (c d : Program) (s : Step) : Prop := d.plan.steps.val = c.plan.steps.val ++ [s]
theorem Placed.step {s} (h : Placed c d s) : c.plan.steps.val.length < d.plan.steps.val.length ∧ step d.plan c.plan.steps.val.length = s :=
  ⟨by rw [h]; simp, by unfold Batch.step; rw [h]; exact get_right _ _ 0⟩
theorem whole_bit {r : Ring} (h : Whole r) : r ≠ .Bit := by rintro rfl; simp [Whole] at h
theorem no_steps {p : Step → Prop} : ∀ s ∈ ([] : List Step), p s := fun _ h => absurd h List.not_mem_nil
theorem no_lines {p : Line → Prop} : ∀ s ∈ ([] : List Line), p s := fun _ h => absurd h List.not_mem_nil
theorem none0 : (listed (0#u32 : U32).val).length = 0 := by rw [listed_none]; rfl
theorem not0 {p : ℕ → Prop} : ∀ s ∈ listed (0#u32 : U32).val, p s := fun _ x => by rw [listed_none] at x; cases x
variable [M : Mode]
/-- The stream and the unit of the regions that a drawn wire opens. -/
theorem drawn_new (h : Firm c n) (g : Core c) (u family ring count sealed) (hm : n + room ring count.val < 2 ^ 32) {r : ℕ}
    (x : c.plan.regions.val.length ≤ r) (y : r < (drawnIn u family ring count 0#u32 sealed c).2.plan.regions.val.length) :
    let G := region (drawnIn u family ring count 0#u32 sealed c).2.plan r; G.stream = u ∧ G.unit = unitOf ring := by
  obtain ⟨-, -, -, len, -⟩ := drawnIn_appends h u family ring count 0#u32 sealed hm
  obtain ⟨-, two, -⟩ := found_facts h u family ring 0#u32
  obtain ⟨-, -, r2, -, r3, -⟩ := drawn_region h g u family ring count 0#u32 sealed hm (i := 0) (by omega)
  rw [none0] at two
  obtain rfl : r = spot c u family ring 0#u32 := by omega
  exact ⟨r2, r3⟩
omit M in
theorem addLine_eq (ring count f w u slot rule) (c : Program) :
    addLine ring count f w u slot rule c = addRow ⟨ring, count, f, w, u, slot, Build.ruled rule, none, vec [], 0#usize⟩ c := rfl
omit M in
theorem below_cap {k : ℕ} (h : k ≤ m) (hm : m < 2 ^ 32 - 2 ^ 22) : k < cap := by unfold cap; omega
omit M in
theorem slotOf_zero (hs : c.slot.val = 0) (ring : Ring) : (slotOf c ring).val = 0 := by
  unfold slotOf; split
  · rfl
  · exact hs

variable (h : Good c n)
include h
theorem need_atom (p : Prop) : Atom c (Build.need c p) n :=
  atom_of h (h.1.need p) (need_appends p) (newer_nil c) fun _ g => ⟨g.need p, no_lines, no_steps, fun _ a b => absurd b (not_lt.2 a)⟩
variable (hm : m < 2 ^ 32 - 2 ^ 22)
include hm
theorem drawn_atom {u : Use} (hu : plainUse u = u) (family : Family) {ring : Ring} {count : Usize} (hr : Served ring)
    (h1 : n + room ring count.val + count.val + 1 ≤ m) : let d := drawn u family ring count false c
    Atom c d.2 m ∧ d.2.plan.steps = c.plan.steps ∧ d.2.plan.lines = c.plan.lines ∧ (∀ p, p u (unitOf ring) → Streams p c → Streams p d.2) ∧
      (∃ op, Made c d.2 d.1 ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, false, op⟩) ∧
      (d.2.refused = false → From d.2.plan d.1.val u ∧ ∃ r < d.2.plan.regions.val.length, (region d.2.plan r).stream = u ∧
        (region d.2.plan r).unit = unitOf ring ∧ (c.plan.regions.val.length ≤ r → r + 1 = d.2.plan.regions.val.length)) := by
  intro d
  have hb : n + room ring count.val < 2 ^ 32 := by omega
  obtain ⟨a, -, k, len, -⟩ := drawnIn_appends h.1 u family ring count 0#u32 false hb
  have rm := h.1.room
  have l := a.lengths.1
  rw [drawnNodes_length, none0] at l
  have e1 : d.1.val = c.plan.nodes.val.length := word_val (by omega)
  have A : Atom c d.2 m := atom_of h (h.1.drawn hm u family hr.wire false (by omega) (by omega)) a (newer_nil c) fun ok g =>
    ⟨g.drawnIn h.1 u family hr.wire count 0#u32 false hb (below_cap (by omega) hm) not0 ok (hr.safe _ _), no_lines, no_steps,
      fun r x y => by rw [show (region d.2.plan r).stream = u from (drawn_new h.1 g u family ring count false hb x y).1, hu]⟩
  have core (ok : d.2.refused = false) := (h.2 (A.ok ok)).1
  refine ⟨A, rfl, rfl, fun p z nb => nb.grown A.grown fun ok r x y => ?_, ⟨_, ⟨e1.ge, e1 ▸ by show _ < (drawnIn ..).2.plan.nodes.val.length; omega⟩,
    e1 ▸ (a.node_new 0).trans (drawnNodes_get u family ring count 0#u32 false (by omega)),
    fun ok => Own.new (core ok) a e1.ge (e1 ▸ by omega) no_steps⟩, fun ok => ⟨?_, ?_⟩⟩
  · obtain ⟨y1, y2⟩ := drawn_new h.1 (core ok) u family ring count false hb x y
    rw [show (region d.2.plan r).stream = u from y1, show (region d.2.plan r).unit = _ from y2]; exact z
  · rw [e1, ← hu]; exact (drawn_from h.1 (core ok) u family ring count 0#u32 false hb).1 0 (by omega)
  · obtain ⟨r1, -, r2, -, r3, -⟩ := drawn_region h.1 (core ok) u family ring count 0#u32 false hb (i := 0) (by omega)
    obtain ⟨-, two, -⟩ := found_facts h.1 u family ring 0#u32
    refine ⟨_, r1, r2, r3, fun x => ?_⟩
    have len : d.2.plan.regions.val.length = _ := len
    have r1 : _ < d.2.plan.regions.val.length := r1
    rw [none0] at two
    omega
theorem apart_atom {u : Use} (hu : plainUse u = u) {ring : Ring} {count slot : Usize} {copy : Option Usize} (hr : Served ring)
    (h1 : n + room ring count.val + count.val + 1 ≤ m) (hs : slot.val < c.plan.terms.slots.val)
    (h2 : ∀ i ∈ copy, i.val < c.plan.regions.val.length) (h3 : c.refused = false → ∀ i ∈ copy, (region c.plan i.val).unit = unitOf ring)
    (h4 : u ≠ .Mask := by nofun) :
    let d := apart u ring count slot copy c
    Atom c d.2 m ∧ d.2.plan.steps = c.plan.steps ∧ d.2.plan.lines = c.plan.lines ∧ Made c d.2 d.1 (apartNode c ring count slot) ∧
      (d.2.refused = false → From d.2.plan d.1.val u) ∧ ∀ p, p u (unitOf ring) → Streams p c → Streams p d.2 := by
  intro d
  obtain ⟨a, e1, e2, -⟩ := apart_appends h.1 u ring count slot copy
  replace a : Appends c d.2 _ _ _ _ := a
  replace e1 : d.1.val = _ := e1
  replace e2 : d.2.plan.regions.val = _ := e2
  have l := a.lengths.1
  have nw (r) (x : c.plan.regions.val.length ≤ r) (y : r < d.2.plan.regions.val.length) : region d.2.plan r = apartRegion c u ring count slot copy := by
    obtain rfl : r = c.plan.regions.val.length := by rw [e2] at y; simp at y; omega
    unfold region; rw [e2]; exact get_right _ _ 0
  have sl := h.1.slots_le.1
  have core (ok : d.2.refused = false) (g : Core c) := g.apart h.1 u hr.wire count slot copy (by omega) (below_cap (by omega) hm) hs
    (fun i hi => ⟨h2 i hi, h3 (a.refused ok) i hi⟩) ok (hr.apartsafe (hu.symm ▸ h4) _ _ _)
  have A : Atom c d.2 m := atom_of h (h.1.apart hm u hr.wire (by omega) (by omega) (by omega) h2) a (newer_nil c) fun ok g =>
    ⟨(core ok g).1, no_lines, no_steps, fun r x y => by rw [nw r x y]; exact hu⟩
  simp only [List.length_singleton] at l
  exact ⟨A, rfl, rfl, ⟨⟨e1.ge, by omega⟩, e1 ▸ a.node_new 0, fun ok => Own.new (h.2 (A.ok ok)).1 a e1.ge (by omega) no_steps⟩,
    fun ok => e1 ▸ hu ▸ (core ok (h.2 (A.ok ok)).1).2, fun p z nb => nb.grown A.grown fun _ r x y => by rw [nw r x y]; exact z⟩
theorem given_atom {count ready : Usize} (h1 : n + 1 ≤ m) (h2 : count.val ≤ m) (h3 : ready.val ≤ m) : let d := given .K count ready 0#u32 c
    Atom c d.2 m ∧ d.2.plan.steps = c.plan.steps ∧ d.2.plan.regions = c.plan.regions ∧
      Made c d.2 d.1 ⟨.K, count, ready, 0#u32, false, slotOf c .K, false, .Given⟩ := by
  intro d
  have f := h.1.need ((0#u32).val = 0 ∨ Ring.K = .Bit)
  obtain ⟨a, e1⟩ := addNode_appends f ⟨.K, count, ready, 0#u32, false, slotOf c .K, false, .Given⟩
  replace a : Appends c d.2 _ _ _ _ := (need_appends _).trans a
  replace e1 : d.1.val = c.plan.nodes.val.length := e1
  have l := a.lengths.1
  have nd : node d.2.plan c.plan.nodes.val.length = _ := a.node_new 0
  have A : Atom c d.2 m := atom_of h (f.addNode hm h1 ⟨served_k, h2, h3, h.1.slotOf_lt _, nofun, nofun⟩) a (newer_nil c) fun ok g =>
    ⟨(g.need _).addNode f _ nofun nofun (by
      show NodeOk d.2.plan c.plan.nodes.val.length
      unfold NodeOk
      simp only [nd]
      exact ⟨served_k.ok, ((need_refused ..).1 ok).2, below_cap h2 hm, g.slotOf_lt _, trivial⟩), no_lines, no_steps,
      fun _ a b => absurd b (not_lt.2 a)⟩
  simp only [List.nil_append, List.length_singleton] at l
  exact ⟨A, rfl, rfl, ⟨e1.ge, by omega⟩, e1 ▸ nd, fun ok => Own.new (h.2 (A.ok ok)).1 a e1.ge (by omega) no_steps⟩
/-- An input, or the place of a level. -/
theorem masked_atom {kind : Kind} {ring : Ring} {count round : Usize} {U known : U32} {family : Family} (hr : Served ring)
    (h1 : n + room ring count.val + count.val + 4 ≤ m) (h2 : round.val ≤ m)
    (hk : (∃ j, kind = .Input j ∧ family = .Known j 0#u32 ∧ U = one j ∧ known = one j ∧ ¬ ShortRing ring) ∨
      kind = .Kept ∧ known = 0#u32 ∧ Whole ring) :
    let s := bare round kind ring count U; let d := masked s family known c
    Atom c d.2 m ∧ d.2.plan.lines = c.plan.lines ∧ (∀ p, p .Mask (unitOf ring) → Streams p c → Streams p d.2) ∧ Placed c d.2 (maskedStep c s 0#u32) ∧
      Made c d.2 d.1 ⟨ring, count, round, known, false, slotOf c ring, false, .Shown⟩ ∧
      c.plan.nodes.val.length < d.2.plan.nodes.val.length ∧ (node d.2.plan c.plan.nodes.val.length).known = knows c family := by
  intro s d
  have hb : n + room s.ring s.count.val < 2 ^ 32 := by show n + room ring count.val < _; omega
  obtain ⟨a, -, er, k⟩ := maskedIn_appends h.1 s family known 0#u32 hb
  obtain ⟨l, n1, n2⟩ := masked_nodes h.1 s family known 0#u32 hb (i := 0) (by omega)
  obtain ⟨m1, -⟩ := maskedStep_lists h.1 s 0#u32
  rw [none0] at l n2 m1
  replace a : Appends c d.2 _ _ _ _ := a
  replace l : d.2.plan.nodes.val.length = _ := l
  have rm := h.1.room
  have e1 : d.1.val = c.plan.nodes.val.length + 1 := word_val (by omega)
  have st (g : Core c) (r) (x : c.plan.regions.val.length ≤ r) (y : r < d.2.plan.regions.val.length) :
      (region d.2.plan r).stream = .Mask ∧ (region d.2.plan r).unit = unitOf ring := by
    have := drawn_new h.1 g .Mask family s.ring s.count false hb x (er ▸ y)
    unfold region at *
    rwa [← er] at this
  have A : Atom c d.2 m := atom_of h (h.1.masked hm (s := s) family known hr.wire h1 ⟨h2, by simp [s, bare], nofun⟩) a
    (newer_masked h.1 s 0#u32 rfl) fun ok g => ⟨g.maskedIn h.1 family known 0#u32
      (plainly_bare g round U hr (fun z => hk.elim (fun ⟨_, y⟩ => absurd z y.2.2.2.2) fun y => .inl y.1) (below_cap (by omega) hm)
        fun z => hk.elim (fun ⟨_, y⟩ => by simp [y.1] at z) (·.2.2)) hb
      not0 ok (hk.imp (fun ⟨j, y1, y2, y3, y4, _⟩ => ⟨j, y1, by have := (k.1 ok).1.2.1; rw [y2] at this; exact this.1, y3, y4, rfl⟩)
        fun y => ⟨y.1, y.2.1, fun _ => whole_bit y.2.2⟩) (hr.safe _ _), no_lines,
      fun t ht f hf => (by rw [List.mem_singleton.1 ht] at hf; cases hf), fun r x y => by rw [(st g r x y).1]; rfl⟩
  refine ⟨A, rfl, fun p z nb => nb.grown A.grown fun ok r x y => (by rw [(st (h.2 (A.ok ok)).1 r x y).1, (st (h.2 (A.ok ok)).1 r x y).2]; exact z), a.steps,
    ⟨⟨by omega, by omega⟩, e1 ▸ n2, fun ok => Own.new (h.2 (A.ok ok)).1 a (by omega) (by omega) fun t ht b hb => ?_⟩, by omega,
    congrArg Node.known n1⟩
  rw [List.mem_singleton.1 ht] at hb
  have : b.val ∈ nats (spent (maskedStep c s 0#u32)) := List.mem_map_of_mem hb
  have := List.mem_range'_1.1 (m1 ▸ this)
  omega
theorem told_atom {kind : Kind} {ring : Ring} {count round : Usize} {U : U32} (hr : Served ring) (h1 : n + count.val + 2 ≤ m) (h2 : round.val ≤ m)
    (hk : (∃ j, kind = .Note j ∧ j.val < 32 ∧ U = one j ∧ (ring = .Residue ∨ ring = .Short)) ∨ kind = .Open ∧ Whole ring) :
    let s := bare round kind ring count U; let d := told s c
    Atom c d.2 m ∧ d.2.plan.lines = c.plan.lines ∧ d.2.plan.regions = c.plan.regions ∧ Placed c d.2 (toldStep c s) ∧
      d.1.1.val = c.plan.steps.val.length := by
  intro s d
  obtain ⟨a, e, -⟩ := told_appends h.1 s
  have rm := h.1.room
  refine ⟨atom_of h (h.1.told hm (s := s) h1 ⟨h2, by simp [s, bare], nofun, rfl⟩) a (newer_told h.1 s ⟨rfl, rfl, vec_nil, rfl⟩) fun ok g =>
    ⟨g.told h.1 (plainly_bare g round U hr (fun _ => .inr (hk.elim (fun ⟨j, y, _⟩ => .inr ⟨j, y⟩) fun y => .inl y.1)) (below_cap (by omega) hm)
      fun z => hk.elim (fun ⟨_, y⟩ => by simp [y.1] at z) (·.2)) ok
      (hk.imp (fun ⟨j, y1, y2, y3, y4⟩ => ⟨j, y1, y2, y3, rfl, y4.imp id .inl⟩) fun y => .inl ⟨y.1, fun _ => whole_bit y.2⟩), no_lines,
      fun t ht f hf => (by rw [List.mem_singleton.1 ht] at hf; cases hf), fun _ a b => absurd b (not_lt.2 a)⟩, rfl, rfl, a.steps,
    word_val (n := c.plan.steps.val.length) (by omega)⟩
theorem line_atom {L : Line} (h1 : n + (L.count.val + 1) * (L.form.products.val.length + 1) + joinedOf L ≤ m)
    (hl : Served L.ring ∧ L.form.star = none ∧ (L.dot = none → formWires L.form ≠ []) ∧ (∀ w ∈ lineWires L, w < c.plan.nodes.val.length) ∧
      (∀ u ∈ L.public, u.val < c.plan.publics.val.length) ∧ ∀ s ∈ L.slot, s.val < 32)
    (hf : c.refused = false → LineFits (addRow L c) L) : Atom c (addRow L c) m :=
  atom_of h (h.1.addRow hm h1 ⟨hl.1.wire, hl.2⟩) (addRow_appends h.1 L) (newer_nil c) fun ok g =>
    ⟨g.addRow h.1 L, fun _ x => List.mem_singleton.1 x ▸ hf ok, no_steps, fun _ a b => absurd b (not_lt.2 a)⟩
theorem coin_atom {after : ℕ} (hs : c.slot.val = 0) (h1 : n + 16 ≤ m) (h2 : after + 1 ≤ m) : let r := coin after c
    Atom c r.2 m ∧ (NoBlind c → NoBlind r.2) ∧ IsPlace r.2.plan r.1.val .Open .K 1 ∧ (step r.2.plan r.1.val).round.val = after + 1 := by
  obtain ⟨A, -, -, nb, ⟨op, M⟩, -⟩ := drawn_atom h (m := n + 6) (by omega) (u := .Source) rfl .All (ring := .K) (count := 1#usize) served_k
    (by simp [room, Build.room])
  simp only [coin, source]
  have sl : (slotOf c .K).val = 0 := slotOf_zero hs _
  generalize drawn .Source .All .K 1#usize false c = a at *
  generalize hU : c.plan.parties.narrow = U
  have fw : formWires (lone (some a.1)) = [a.1.val] := by simp [formWires, lone]
  have hd : Build.head a.2 (lone (some a.1)) = _ := (show _ = node a.2.plan a.1.val by rw [Build.head, fw]; rfl).trans M.node
  have ro : readyOf a.2 (lone (some a.1)) = 0 := by rw [readyOf, fw, List.map_singleton, M.node]; rfl
  have es : sends a.2 .Open (lone (some a.1)) U (word after) =
      { bare (word (after + 1)) .Open .K 1#usize U with form := some (lone (some a.1)), slot := slotOf c .K } := by
    simp only [sends, sent, hd, ro, word_val (show after < 2 ^ 32 by omega), Nat.zero_max]
    rw [if_neg fun x => x.2.2.1 (.inl rfl)]; rfl
  have F := A.good.1.opened hm (f := lone (some a.1)) rfl (by simp [fw]) (by simpa [fw] using M.new.2) U (word after) 8
    (by rw [hd]; simp [lone]; omega) (by have := word_le after; omega)
  simp only [opened, addLine_eq] at F ⊢
  generalize sends a.2 .Open (lone (some a.1)) U (word after) = s at F es ⊢
  generalize (Shaped a.2 (lone (some a.1)) ∧ _ : Prop) = p at F ⊢
  have hS := es.symm
  have fw' : reads (lone (some a.1)) = [a.1.val] := by rw [reads, fw]; rfl
  have f0 := A.good.1.need p
  have rm := f0.room
  obtain ⟨t, e, -⟩ := told_appends f0 s
  have er : s.round.val = after + 1 := by rw [← hS]; exact word_val (by omega)
  have f1 : Firm (told s (Build.need a.2 p)).2 m := f0.told hm (by rw [← hS]; simp [bare]; omega)
    ⟨by omega, by rw [← hS]; show (slotOf c .K).val < _; omega, fun _ _ => by omega, by rw [← hS]; rfl⟩
  have nw := newer_told f0 s (by rw [← hS]; exact ⟨rfl, rfl, vec_nil, rfl⟩)
  have all := (need_appends p).trans (t.trans (addRow_appends f1 ⟨s.ring, s.count, lone (some a.1), none, some (told s (Build.need a.2 p)).1.2,
    some s.slot, Build.ruled 8, none, vec [], 0#usize⟩))
  have pl : Placed a.2 _ (toldStep a.2 s) := all.steps
  have B : Atom a.2 _ m := atom_of A.good F all nw fun ok g => by
    have hw := (M.has (all.refused ok)).append all nw
    have x : Plainly (Build.need a.2 p) s := by
      rw [← hS]
      refine ⟨⟨served_k.wire, nofun⟩, by simp [bare, cap], ⟨rfl, rfl, vec_nil, rfl⟩, sl.trans_lt f0.terms.2.2.2.2.1, nofun, ⟨nofun, fun _ => rfl⟩,
        by simp [bare], ?_, nofun, absurd served_k, fun _ _ => nofun, nofun, nofun⟩
      rintro _ ⟨⟩
      refine ⟨⟨nofun, by simp [lone, cap], fun w hw => ?_⟩, fun _ => by simp [fw], fun w hw => ?_⟩
      · rw [fw, List.mem_singleton] at hw
        exact hw ▸ M.isWire
      · obtain rfl : w = a.1.val := by simpa [fw', dotWires, bare] using hw
        refine ⟨M.new.2, ?_⟩
        show (node a.2.plan _).ready.val < (word (after + 1)).val
        rw [M.node, word_val (by omega)]; simp
    refine ⟨((g.need p).told f0 x ok (.inr (.inl (by rw [← hS]; exact ⟨rfl, nofun⟩)))).addRow f1 _, fun l hl => ?_, fun t ht f hf => ?_,
      fun _ a b => absurd b (not_lt.2 a)⟩
    · obtain rfl := List.mem_singleton.1 hl
      refine ⟨fun w y => ?_, nofun, by simp, ⟨by rw [← hS]; exact sl.trans_lt f0.terms.2.2.2.2.1, by rw [← hS]; exact served_k.form,
        by simp [starWires, lone], by simp [lone]⟩, fun _ => by rw [← hS]; exact sl,
        all.wider.formOk (x.form _ (by rw [← hS]; rfl)).1, nofun, ?_⟩
      · obtain rfl : w = a.1.val := by simpa [lineWires, fw, nats] using y
        exact ⟨hw, by rw [all.node M.new.2, M.node]; exact Nat.zero_le _⟩
      · rintro _ ⟨⟩
        have v : (told s (Build.need a.2 p)).1.2.val = a.2.plan.publics.val.length := word_val (n := a.2.plan.publics.val.length) (by simp at rm; omega)
        have sh := all.shown_new 0
        have := all.lengths.2.1
        refine answers_of ?_ ⟨toldStep a.2 s, by rw [pl]; simp, by rw [← hS]; rfl, rfl⟩
        rw [IsShown, v, show shown _ a.2.plan.publics.val.length = _ from sh]
        exact ⟨lt_of_lt_of_eq (Nat.lt_succ_self _) this.symm, rfl, rfl, fun y => by cases y.1⟩
    · obtain rfl : t = toldStep (Build.need a.2 p) s := by simpa using ht
      obtain rfl : lone (some a.1) = f := by rw [← hS] at hf; exact Option.some.inj hf
      refine ⟨fun w y => ?_, fun _ => ⟨_, List.mem_singleton_self _, rfl, by rw [← hS]; rfl, by rw [← hS]; rfl, rfl, rfl, rfl, .inr ⟨by rw [← hS]; rfl, rfl, rfl⟩⟩⟩
      obtain rfl : w = a.1.val := by rw [← hS] at y; simpa [fw', dotWires, bare, toldStep, nats] using y
      exact hw
  have v : (told s (Build.need a.2 p)).1.1.val = a.2.plan.steps.val.length := word_val (n := a.2.plan.steps.val.length) (by simp at rm; omega)
  obtain ⟨p1, p2⟩ := pl.step
  rw [v]
  refine ⟨A.trans B, fun z => (nb _ (.inl rfl) z).same B.grown rfl, ⟨p1, ?_⟩, (congrArg (·.round.val) p2).trans er⟩
  rw [show step _ a.2.plan.steps.val.length = _ from p2, ← hS]
  exact ⟨rfl, rfl, rfl⟩

end Refine.SeedEngine.Batch.Full.Closed
