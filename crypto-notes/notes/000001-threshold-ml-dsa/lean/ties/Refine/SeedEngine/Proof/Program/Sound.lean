import Refine.SeedEngine.Proof.Program.Seals
/-! # What each program under construction keeps, refused or not -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- The operations of plain programs, on names under these bounds. -/
def OpOk (nodes regions : ℕ) : Op → Prop
  | .Pick .. => False
  | .Drawn r _ | .Second r _ => r.val < regions
  | .Low a => a.val < nodes
  | _ => True
abbrev OpIn (c : Program) (op : Op) : Prop := OpOk c.plan.nodes.val.length c.plan.regions.val.length op
theorem OpOk.mono {a b a' b' : ℕ} {op : Op} (h : OpOk a b op) (ha : a ≤ a') (hb : b ≤ b') : OpOk a' b' op := by
  cases op <;> first | exact h | exact Nat.lt_of_lt_of_le h hb | exact Nat.lt_of_lt_of_le h ha
/-- The units that plain programs read. -/
def UnitOk (u : program.Unit) : Prop := u ≠ .Short ∧ unitBytes u ≤ 8
/-- The lanes of the two wires of a star. -/
def starCount (P : Plan) (f : Form) : ℕ := ((starWires f).map fun w => (node P w).count.val).sum
theorem starCount_none (P : Plan) {f : Form} (h : f.star = none) : starCount P f = 0 := by simp [starCount, starWires, h]
theorem reads_none {f : Form} (h : f.star = none) : reads f = formWires f := by simp [reads, starWires, h]
theorem mem_reads {f : Form} {w : ℕ} (h : w ∈ formWires f) : w ∈ reads f := List.mem_append_left _ h
theorem mem_reads' {f : Form} {w : ℕ} (h : w ∈ starWires f) : w ∈ reads f := List.mem_append_right _ h
theorem starCount_start {P Q : Plan} (h : P.nodes.val <+: Q.nodes.val) {f : Form} (hf : ∀ w ∈ reads f, w < P.nodes.val.length) :
    starCount Q f = starCount P f :=
  congrArg List.sum (List.map_congr_left fun w hw => by unfold node; rw [getElem!_prefix h (hf w (mem_reads' hw))])
theorem RingOk.up {r : Ring} (h : RingOk r) : Batch.RingOk r := h.imp_right .inl
theorem ok_bit : RingOk .Bit := .inl (.inl rfl)
theorem ok_res : RingOk .Residue := .inl (.inr (.inl rfl))
theorem ok_k : RingOk .K := .inl (.inr (.inr (.inl rfl)))
theorem ok_f : RingOk .F := .inl (.inr (.inr (.inr rfl)))
theorem ok_p : RingOk .P := .inr (.inr (.inl rfl))
theorem ok_six : RingOk .Six := .inr (.inr (.inr (.inl rfl)))
theorem ok_large6 : RingOk .Large6 := .inr (.inr (.inr (.inr (.inr rfl))))
theorem ok_z {n : Usize} (h : 1 ≤ n.val ∧ n.val ≤ 41) : RingOk (.Z n) := .inr (.inl ⟨n, .inl rfl, h⟩)
theorem ok_l {n : Usize} (h : 1 ≤ n.val ∧ n.val ≤ 41) : RingOk (.L n) := .inr (.inl ⟨n, .inr rfl, h⟩)
theorem zRing_eq (n : ℕ) : zRing n = .Z (word n) := rfl
theorem ok_17 : RingOk (zRing 17) := ok_z (n := word 17) (by rw [word_val (by norm_num)]; omega)
theorem ok_41 : RingOk (zRing 41) := ok_z (n := word 41) (by rw [word_val (by norm_num)]; omega)
theorem room_z (n : Usize) (k : ℕ) : room (.Z n) k = k := rfl
/-- Lengths, counts and rounds are at most n, and all names point at something. -/
structure Sound (c : Program) (n : ℕ) : Prop where
  small : n < 2 ^ 32 - 2 ^ 20
  terms : Valid c.plan.terms
  modes : c.follows = false ∧ c.«name» = (0#usize, 0#usize) ∧ c.plan.run = false ∧ c.plan.checks.val = []
  slot : c.slot.val < c.plan.terms.slots.val
  lengths : c.plan.nodes.val.length ≤ n ∧ c.plan.publics.val.length ≤ n ∧ c.plan.ties.val.length ≤ n ∧ c.plan.factors.val.length ≤ n ∧
    c.plan.folds.val.length ≤ n
  sums : (c.plan.steps.val.map fun s => s.count.val + 1).sum ≤ n ∧ (c.plan.regions.val.map fun G => G.len.val + 1).sum ≤ n ∧
    (c.plan.lines.val.map fun L => (L.count.val + 1) * (L.form.products.val.length + 1)).sum ≤ n ∧
    (c.plan.numbers.val.map fun x => 16 * x.bits.val.length + 1).sum ≤ n
  nodes : ∀ x ∈ c.plan.nodes.val, RingOk x.ring ∧ x.count.val ≤ n ∧ x.ready.val ≤ n ∧ x.slot.val < c.plan.terms.slots.val ∧ OpIn c x.op
  publics : ∀ x ∈ c.plan.publics.val, RingOk x.ring ∧ x.count.val ≤ n ∧ x.ready.val ≤ n
  steps : ∀ s ∈ c.plan.steps.val, s.round.val ≤ n ∧ s.dot = none ∧ s.parts.val = [] ∧ s.also.val = [] ∧
    ∀ a ∈ s.mask, a.val < c.plan.nodes.val.length
  lines : ∀ L ∈ c.plan.lines.val, RingOk L.ring ∧ L.dot = none ∧ L.parts.val = [] ∧ formWires L.form ≠ [] ∧
    (∀ w ∈ reads L.form, w < c.plan.nodes.val.length) ∧ ∀ s ∈ L.slot, s.val < c.plan.terms.slots.val
  ties : ∀ t ∈ c.plan.ties.val, ∃ w, t.val = [w] ∧ w.val < c.plan.nodes.val.length
  numbers : ∀ x ∈ c.plan.numbers.val, x.modulus.val = 0 ∧ x.count.val ≤ n ∧ ∀ b ∈ x.bits.val, b.1.val < c.plan.nodes.val.length
  factors : c.plan.factors_ready.val ≤ n ∧ ∀ x ∈ c.plan.factors.val, x.val ≤ n
  regions : ∀ r < c.plan.regions.val.length, let G := region c.plan r
    UnitOk G.unit ∧ G.also = 0#u32 ∧ G.«name» = (0#usize, 0#usize) ∧ ∀ i ∈ G.copy, i.val < r
  stars : (c.plan.lines.val.map fun L => (L.count.val + 1) * (L.form.products.val.length + 1) + starCount c.plan L.form).sum ≤ n
  wide : ∀ b ∈ c.wide, 1 ≤ b.val ∧ b.val ≤ 41
  picks : ∀ x ∈ c.plan.publics.val, ¬ IsPicks x
  kind : c.plan.firm = none ∧ Noted c.plan

theorem length_le_sum {α : Type} (l : List α) (f : α → ℕ) (h : ∀ x, 1 ≤ f x) : l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => have := h x; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
theorem sum_set {α : Type} [Inhabited α] (f : α → ℕ) (y : α) : ∀ (l : List α) (r : ℕ), r < l.length →
    ((l.set r y).map f).sum + f l[r]! = (l.map f).sum + f y
  | x :: l, 0, _ => by simp; omega
  | x :: l, r + 1, h => by
    have := sum_set f y l r (by simpa using h)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem!_cons_succ]; omega
theorem Sound.steps_le {c n} (h : Sound c n) : c.plan.steps.val.length ≤ n := (length_le_sum _ _ fun _ => by omega).trans h.sums.1
theorem Sound.regions_le {c n} (h : Sound c n) : c.plan.regions.val.length ≤ n := (length_le_sum _ _ fun _ => by omega).trans h.sums.2.1
theorem Sound.lines_le {c n} (h : Sound c n) : c.plan.lines.val.length ≤ n :=
  (length_le_sum _ _ fun _ => Nat.mul_pos (by omega) (by omega)).trans h.sums.2.2.1
theorem Sound.numbers_le {c n} (h : Sound c n) : c.plan.numbers.val.length ≤ n := (length_le_sum _ _ fun _ => by omega).trans h.sums.2.2.2
theorem Sound.wire {c n} (h : Sound c n) {w : ℕ} (hw : w < c.plan.nodes.val.length) : let x := node c.plan w
    RingOk x.ring ∧ x.count.val ≤ n ∧ x.ready.val ≤ n ∧ x.slot.val < c.plan.terms.slots.val ∧ OpIn c x.op :=
  h.nodes _ (Proof.node_eq hw ▸ List.getElem_mem hw)
theorem Sound.mono {c n m} (h : Sound c n) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 20) : Sound c m := by
  refine ⟨hs, h.terms, h.modes, h.slot, ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, h.lines, h.ties, fun x hx => ?_,
    ⟨h.factors.1.trans hm, fun x hx => (h.factors.2 x hx).trans hm⟩, h.regions, h.stars.trans hm, h.wide, h.picks, h.kind⟩
  · have := h.lengths; omega
  · have := h.sums; omega
  · obtain ⟨a, b, c, d⟩ := h.nodes x hx; exact ⟨a, b.trans hm, c.trans hm, d⟩
  · obtain ⟨a, b, c⟩ := h.publics x hx; exact ⟨a, b.trans hm, c.trans hm⟩
  · obtain ⟨a, b⟩ := h.steps x hx; exact ⟨a.trans hm, b⟩
  · obtain ⟨a, b, c⟩ := h.numbers x hx; exact ⟨a, b.trans hm, c⟩
theorem Sound.slotOf_lt {c n} (h : Sound c n) (ring : Ring) : (slotOf c ring).val < c.plan.terms.slots.val := by
  have := h.slot
  unfold slotOf; split
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
  · exact this
theorem Sound.shown {c n} (h : Sound c n) {p : ℕ} (hp : p < c.plan.publics.val.length) : let x := shown c.plan p
    RingOk x.ring ∧ x.count.val ≤ n ∧ x.ready.val ≤ n := h.publics _ (Proof.shown_eq hp ▸ List.getElem_mem hp)
theorem Sound.region_len {c n} (h : Sound c n) {r : ℕ} (hr : r < c.plan.regions.val.length) : (region c.plan r).len.val + 1 ≤ n :=
  (List.le_sum_of_mem (List.mem_map_of_mem (f := fun G : Region => G.len.val + 1) (Proof.region_eq hr ▸ List.getElem_mem hr))).trans h.sums.2.1
theorem Sound.beforeAs_len {c n} (h : Sound c n) (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) :
    (beforeAs c u family unit slot).len.val ≤ n := by
  by_cases e : spotAs c u family unit slot < c.plan.regions.val.length
  · have := h.region_len e; rw [beforeAs_old c _ _ _ _ e]; omega
  · rw [beforeAs_new c _ _ _ _ e]; exact Nat.zero_le _
theorem Sound.before_len {c n} (h : Sound c n) (u : Use) (family : Family) (ring : Ring) : (before c u family ring).len.val ≤ n :=
  h.beforeAs_len ..
theorem unitOf_plain {ring : Ring} (h : PlainRing ring) : unitOf ring = .Word ∨ unitOf ring = .String := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [unitOf]
theorem bytes_val (n : ℕ) : (word (if n ≤ 16 then 2 else if n ≤ 32 then 4 else 8)).val = if n ≤ 16 then 2 else if n ≤ 32 then 4 else 8 :=
  word_val (by split_ifs <;> norm_num)
theorem unitOf_ok (ring : Ring) : UnitOk (unitOf ring) := by
  cases ring <;> simp only [unitOf, UnitOk, unitBytes, bytes_val] <;> first | (simp; done) | (refine ⟨nofun, ?_⟩; split_ifs <;> omega)
theorem card_le (U : U32) : card U ≤ 32 := Proof.members_le _
/-- The lists after one more item. -/
theorem Sound.snoc_nodes {c n} (h : Sound c n) (x) : (snoc c.plan.nodes x).val = c.plan.nodes.val ++ [x] :=
  snoc_val x (by have := h.lengths; have := h.small; omega)
theorem Sound.snoc_publics {c n} (h : Sound c n) (x) : (snoc c.plan.publics x).val = c.plan.publics.val ++ [x] :=
  snoc_val x (by have := h.lengths; have := h.small; omega)
theorem Sound.snoc_ties {c n} (h : Sound c n) (x) : (snoc c.plan.ties x).val = c.plan.ties.val ++ [x] :=
  snoc_val x (by have := h.lengths; have := h.small; omega)
theorem Sound.snoc_factors {c n} (h : Sound c n) (x) : (snoc c.plan.factors x).val = c.plan.factors.val ++ [x] :=
  snoc_val x (by have := h.lengths; have := h.small; omega)
theorem Sound.snoc_folds {c n} (h : Sound c n) (x) : (snoc c.plan.folds x).val = c.plan.folds.val ++ [x] :=
  snoc_val x (by have := h.lengths; have := h.small; omega)
theorem Sound.snoc_steps {c n} (h : Sound c n) (x) : (snoc c.plan.steps x).val = c.plan.steps.val ++ [x] :=
  snoc_val x (by have := h.steps_le; have := h.small; omega)
theorem Sound.snoc_lines {c n} (h : Sound c n) (x) : (snoc c.plan.lines x).val = c.plan.lines.val ++ [x] :=
  snoc_val x (by have := h.lines_le; have := h.small; omega)
theorem Sound.snoc_regions {c n} (h : Sound c n) (x) : (snoc c.plan.regions x).val = c.plan.regions.val ++ [x] :=
  snoc_val x (by have := h.regions_le; have := h.small; omega)
theorem Sound.snoc_numbers {c n} (h : Sound c n) (x) : (snoc c.plan.numbers x).val = c.plan.numbers.val ++ [x] :=
  snoc_val x (by have := h.numbers_le; have := h.small; omega)
theorem Sound.snoc_two {c n} (h : Sound c n) (x y) : (snoc (snoc c.plan.nodes x) y).val = c.plan.nodes.val ++ [x, y] := by
  rw [snoc_val y (by rw [h.snoc_nodes]; have := h.lengths; have := h.small; simp; omega), h.snoc_nodes]; simp
theorem Sound.grownAs_val {c n} (h : Sound c n) (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) (k : ℕ) :
    (vec (grownAs c u family unit slot k)).val = grownAs c u family unit slot k :=
  vec_val (by rw [grownAs_length]; have := spotAs_le c u family unit slot; have := h.regions_le; have := h.small; omega)
theorem Sound.grown_val {c n} (h : Sound c n) (u : Use) (family : Family) (ring : Ring) (count : Usize) :
    (vec (grown c u family ring count)).val = grown c u family ring count := h.grownAs_val ..
theorem Sound.spot_val {c n} (h : Sound c n) (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) :
    (word (spotAs c u family unit slot)).val = spotAs c u family unit slot :=
  word_val (by have := spotAs_le c u family unit slot; have := h.regions_le; have := h.small; omega)
/-- The words of lengths. -/
theorem Sound.word_nodes {c n} (h : Sound c n) : (word c.plan.nodes.val.length).val = c.plan.nodes.val.length :=
  word_val (by have := h.lengths; have := h.small; omega)
theorem Sound.word_publics {c n} (h : Sound c n) : (word c.plan.publics.val.length).val = c.plan.publics.val.length :=
  word_val (by have := h.lengths; have := h.small; omega)
theorem Sound.word_steps {c n} (h : Sound c n) : (word c.plan.steps.val.length).val = c.plan.steps.val.length :=
  word_val (by have := h.steps_le; have := h.small; omega)
theorem Sound.word_regions {c n} (h : Sound c n) : (word c.plan.regions.val.length).val = c.plan.regions.val.length :=
  word_val (by have := h.regions_le; have := h.small; omega)
theorem Sound.outOf_val {c n} (h : Sound c n) (s : Step) (family : Family) : (outOf c s family).val = c.plan.nodes.val.length + 1 :=
  Build.outOf_val c s family (by have := h.lengths; have := h.small; omega)
theorem Sound.head {c n} (h : Sound c n) {f : Form} (hf : Named c f) : let x := head c f
    RingOk x.ring ∧ x.count.val ≤ n ∧ x.ready.val ≤ n ∧ x.slot.val < c.plan.terms.slots.val ∧ OpIn c x.op := by
  refine h.wire (hf.2 _ (mem_reads ?_)).1
  rw [getElem!_pos (formWires f) 0 (List.length_pos_iff.2 hf.1)]
  exact List.getElem_mem _
theorem Sound.readyOf_le {c n} (h : Sound c n) {f : Form} (hf : ∀ w ∈ reads f, w < c.plan.nodes.val.length) : readyOf c f ≤ n :=
  most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (h.wire (hf w hw)).2.2.1

/-! ## The parts of calls keep Sound -/
section
variable {c : Program} {n m : ℕ} (h : Sound c n) (hm : m < 2 ^ 32 - 2 ^ 20)
include h
theorem Sound.need (p : Prop) : Sound (need c p) n :=
  ⟨h.small, h.terms, h.modes, h.slot, h.lengths, h.sums, h.nodes, h.publics, h.steps, h.lines, h.ties, h.numbers, h.factors, h.regions,
    h.stars, h.wide, h.picks, h.kind⟩
theorem Sound.turnTo {s : Usize} (hs : s.val < c.plan.terms.slots.val) : Sound (turnTo s c) n :=
  ⟨h.small, h.terms, h.modes, hs, h.lengths, h.sums, h.nodes, h.publics, h.steps, h.lines, h.ties, h.numbers, h.factors, h.regions,
    h.stars, h.wide, h.picks, h.kind⟩
theorem Sound.checkRing {b : Usize} (hb : 1 ≤ b.val ∧ b.val ≤ 41) : Sound (checkRing b c) n :=
  ⟨h.small, h.terms, h.modes, h.slot, h.lengths, h.sums, h.nodes, h.publics, h.steps, h.lines, h.ties, h.numbers, h.factors, h.regions,
    h.stars, fun _ e => Option.some.inj e ▸ hb, h.picks, h.kind⟩
theorem Sound.guard (U : U32) (lean : Bool) : Sound (guard U lean c) n :=
  ⟨h.small, h.terms, h.modes, h.slot, h.lengths, h.sums, h.nodes, h.publics, h.steps, h.lines, h.ties, h.numbers, h.factors, h.regions,
    h.stars, h.wide, h.picks, h.kind.1, .guard U lean c⟩
theorem Sound.seal (on : Bool) : Sound («seal» on c) n :=
  ⟨h.small, h.terms, h.modes, h.slot, h.lengths, h.sums, h.nodes, h.publics, h.steps, h.lines, h.ties, h.numbers, h.factors, h.regions,
    h.stars, h.wide, h.picks, h.kind.1, h.kind.2.seal on⟩
/-- Other wires, no fewer than before. -/
theorem Sound.withNodes (v : alloc.vec.Vec Node) (h1 : c.plan.nodes.val.length ≤ v.val.length) (h2 : v.val.length ≤ n) (hv : ∀ x ∈ v.val,
    RingOk x.ring ∧ x.count.val ≤ n ∧ x.ready.val ≤ n ∧ x.slot.val < c.plan.terms.slots.val ∧ OpIn c x.op)
    (hc : ∀ w < c.plan.nodes.val.length, (v.val[w]!).count = (node c.plan w).count) : Sound { c with plan.nodes := v } n := by
  refine ⟨h.small, h.terms, h.modes, h.slot, ⟨h2, h.lengths.2⟩, h.sums, fun x hx => ?_, h.publics, fun s hs => ?_, fun L hL => ?_, fun t ht => ?_,
    fun x hx => ?_, h.factors, h.regions, (le_of_eq (congrArg List.sum (List.map_congr_left fun L hL => ?_))).trans h.stars, h.wide, h.picks, h.kind⟩
  · obtain ⟨a, b, c, d, e⟩ := hv x hx; exact ⟨a, b, c, d, e.mono h1 le_rfl⟩
  · obtain ⟨a, b, c, d, e⟩ := h.steps s hs; exact ⟨a, b, c, d, fun x hx => (e x hx).trans_le h1⟩
  · obtain ⟨a, b, c, e, f, g⟩ := h.lines L hL; exact ⟨a, b, c, e, fun x hx => (f x hx).trans_le h1, g⟩
  · obtain ⟨w, a, b⟩ := h.ties t ht; exact ⟨w, a, b.trans_le h1⟩
  · obtain ⟨a, b, c⟩ := h.numbers x hx; exact ⟨a, b, fun y hy => (c y hy).trans_le h1⟩
  · exact congrArg _ (congrArg List.sum (List.map_congr_left fun w hw =>
      congrArg (·.val) (hc w ((h.lines L hL).2.2.2.2.1 w (mem_reads' hw)))))
theorem Sound.withRegions (v : alloc.vec.Vec Region) (h0 : c.plan.regions.val.length ≤ v.val.length) (h1 : (v.val.map fun G => G.len.val + 1).sum ≤ n) (hv : ∀ r < v.val.length,
    let G := v.val[r]!
    UnitOk G.unit ∧ G.also = 0#u32 ∧ G.«name» = (0#usize, 0#usize) ∧ ∀ i ∈ G.copy, i.val < r) :
    Sound { c with plan.regions := v } n :=
  ⟨h.small, h.terms, h.modes, h.slot, h.lengths, ⟨h.sums.1, h1, h.sums.2.2⟩,
    fun x hx => let ⟨a, b, c, d, e⟩ := h.nodes x hx; ⟨a, b, c, d, e.mono le_rfl h0⟩, h.publics, h.steps, h.lines, h.ties, h.numbers,
    h.factors, hv, h.stars, h.wide, h.picks, h.kind⟩
/-- The same under one bound, where the list that grows has room. -/
theorem Sound.addNode' (x : Node) (h1 : c.plan.nodes.val.length + 1 ≤ n)
    (hx : RingOk x.ring ∧ x.count.val ≤ n ∧ x.ready.val ≤ n ∧ x.slot.val < c.plan.terms.slots.val ∧ OpIn c x.op) :
    Sound (addNode x c).2 n := by
  refine (h.withNodes _ ?_ ?_ (fun y hy => ?_) fun w hw => by rw [h.snoc_nodes, getElem!_snoc_lt _ hw]; rfl).need _
  · simp [h.snoc_nodes]
  · simp [h.snoc_nodes]; omega
  · rw [h.snoc_nodes] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.nodes y hy
    · rw [List.mem_singleton.1 hy]; exact hx
theorem Sound.addShown' {ring : Ring} {count ready : Usize} (b : Bool) (h1 : c.plan.publics.val.length + 1 ≤ n)
    (hx : RingOk ring ∧ count.val ≤ n ∧ ready.val ≤ n) (hb : b = false ∨ ring = .Bit := by simp) :
    Sound (addShown ring count ready b c).2 n := by
  refine ⟨h.small, h.terms, h.modes, h.slot, ⟨h.lengths.1, ?_, h.lengths.2.2⟩, h.sums, h.nodes, fun y hy => ?_, h.steps, h.lines, h.ties,
    h.numbers, h.factors, h.regions, h.stars, h.wide, fun y hy => ?_, h.kind⟩
  · simp [h.snoc_publics]; omega
  · rw [addShown_publics, h.snoc_publics] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.publics y hy
    · rw [List.mem_singleton.1 hy]; exact hx
  · rw [addShown_publics, h.snoc_publics] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.picks y hy
    · rw [List.mem_singleton.1 hy]; rcases hb with rfl | rfl <;> simp [IsPicks]
theorem Sound.addStep' (s : Step) (h1 : (c.plan.steps.val.map fun s => s.count.val + 1).sum + s.count.val + 1 ≤ n)
    (hs : s.round.val ≤ n ∧ s.dot = none ∧ s.parts.val = [] ∧ s.also.val = [] ∧ ∀ a ∈ s.mask, a.val < c.plan.nodes.val.length) :
    Sound (addStep s c).2 n := by
  refine ⟨h.small, h.terms, h.modes, h.slot, h.lengths, ⟨?_, h.sums.2⟩, h.nodes, h.publics, fun y hy => ?_, h.lines, h.ties,
    h.numbers, h.factors, h.regions, h.stars, h.wide, h.picks, h.kind.1, h.kind.2.addStep (by have := h.steps_le; have := h.small; omega) s⟩
  · simp only [addStep_steps, h.snoc_steps, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]; omega
  · rw [addStep_steps, h.snoc_steps] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.steps y hy
    · rw [List.mem_singleton.1 hy]; exact hs
include hm
theorem Sound.addNode (x : Node) (h1 : n + 1 ≤ m)
    (hx : RingOk x.ring ∧ x.count.val ≤ m ∧ x.ready.val ≤ m ∧ x.slot.val < c.plan.terms.slots.val ∧ OpIn c x.op) :
    Sound (addNode x c).2 m := (h.mono (by omega) hm).addNode' x (by have := h.lengths; omega) hx
theorem Sound.addShown {ring : Ring} {count ready : Usize} (b : Bool) (h1 : n + 1 ≤ m)
    (hx : RingOk ring ∧ count.val ≤ m ∧ ready.val ≤ m) (hb : b = false ∨ ring = .Bit := by simp) :
    Sound (addShown ring count ready b c).2 m :=
  (h.mono (by omega) hm).addShown' b (by have := h.lengths; omega) hx hb
theorem Sound.addStep (s : Step) (h1 : n + s.count.val + 1 ≤ m) (hs : s.round.val ≤ m ∧ s.dot = none ∧ s.parts.val = [] ∧ s.also.val = [] ∧
    ∀ a ∈ s.mask, a.val < c.plan.nodes.val.length) : Sound (addStep s c).2 m :=
  (h.mono (by omega) hm).addStep' s (by have := h.sums; omega) hs
theorem Sound.addLineStar {ring : Ring} {count : Usize} {f : Form} (w : Option Wire) (u : Option Public) {slot : Option Usize} (rule : ℕ)
    (h1 : n + (count.val + 1) * (f.products.val.length + 1) + starCount c.plan f ≤ m) (hl : RingOk ring ∧ formWires f ≠ [] ∧
    (∀ w ∈ reads f, w < c.plan.nodes.val.length) ∧ ∀ s ∈ slot, s.val < c.plan.terms.slots.val) :
    Sound (addLine ring count f w u slot rule c) m := by
  have h' := h.mono (by omega) hm
  refine ⟨hm, h.terms, h.modes, h.slot, h'.lengths, ⟨h'.sums.1, h'.sums.2.1, ?_, h'.sums.2.2.2⟩, h'.nodes, h'.publics, h'.steps,
    fun y hy => ?_, h.ties, h'.numbers, h'.factors, h.regions, ?_, h.wide, h.picks, h.kind⟩
  · have := h.sums.2.2.1; simp only [addLine_lines, h.snoc_lines, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, lineOf]; omega
  · rw [addLine_lines, h.snoc_lines] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.lines y hy
    · rw [List.mem_singleton.1 hy]; exact ⟨hl.1, rfl, vec_nil, hl.2⟩
  · have := h.stars
    show ((snoc c.plan.lines (lineOf ring count f w u slot rule)).val.map fun L : Line =>
      (L.count.val + 1) * (L.form.products.val.length + 1) + starCount c.plan L.form).sum ≤ m
    simp only [h.snoc_lines, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lineOf]; omega
theorem Sound.addLine {ring : Ring} {count : Usize} {f : Form} (w : Option Wire) (u : Option Public) {slot : Option Usize} (rule : ℕ)
    (h1 : n + (count.val + 1) * (f.products.val.length + 1) ≤ m) (hl : RingOk ring ∧ f.star = none ∧ formWires f ≠ [] ∧
    (∀ w ∈ formWires f, w < c.plan.nodes.val.length) ∧ ∀ s ∈ slot, s.val < c.plan.terms.slots.val) :
    Sound (addLine ring count f w u slot rule c) m :=
  h.addLineStar hm w u rule (by rw [starCount_none _ hl.2.1]; exact h1) ⟨hl.1, hl.2.2.1, reads_none hl.2.1 ▸ hl.2.2.2.1, hl.2.2.2.2⟩
theorem Sound.drawnAs (u : Use) (family : Family) {ring : Ring} {count : Usize} {unit : program.Unit} (slot : Usize) (sealed : Bool)
    (hr : RingOk ring) (hu : UnitOk unit) (h1 : n + room ring count.val + 1 ≤ m) (h2 : count.val ≤ m) :
    Sound (drawnAs u family ring count unit slot sealed c).2 m := by
  have h' := h.mono (by omega) hm
  have hb := h.beforeAs_len u family unit slot
  have hw : (word ((beforeAs c u family unit slot).len.val + room ring count.val)).val = _ := word_val (by omega)
  have hl := grownAs_length c u family unit slot (room ring count.val)
  have a : Sound { c with plan.regions := vec (grownAs c u family unit slot (room ring count.val)) } m := by
    refine h'.withRegions _ (by rw [h.grownAs_val]; omega) ?_ fun r hr => ?_
    · rw [h.grownAs_val]
      have := h.sums.2.1
      by_cases e : spotAs c u family unit slot < c.plan.regions.val.length
      · have s := sum_set (fun G : Region => G.len.val + 1)
          { beforeAs c u family unit slot with len := word ((beforeAs c u family unit slot).len.val + room ring count.val) } _ _ e
        simp only [hw] at s
        have e' : c.plan.regions.val[spotAs c u family unit slot]! = beforeAs c u family unit slot := (beforeAs_old c _ _ _ _ e).symm
        simp only [grownAs, if_pos e, List.append_nil]
        rw [e'] at s; omega
      · have e' : spotAs c u family unit slot = c.plan.regions.val.length := by have := spotAs_le c u family unit slot; omega
        have z : (beforeAs c u family unit slot).len.val = 0 := by rw [beforeAs_new c _ _ _ _ e]; rfl
        simp only [grownAs, if_neg e]
        rw [e', List.set_append_right _ _ le_rfl]
        simp only [Nat.sub_self, List.set_cons_zero, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, hw]
        omega
    · rw [h.grownAs_val] at hr ⊢
      by_cases e : r = spotAs c u family unit slot
      · obtain ⟨-, -, b1, -, b2, b3, b4, -⟩ := beforeAs_fields c u family unit slot
        rw [e, grownAs_spot]
        exact ⟨by show UnitOk (beforeAs c u family unit slot).unit; rw [b1]; exact hu, b2, b3, by simp [b4]⟩
      · have : r < c.plan.regions.val.length := by have := spotAs_le c u family unit slot; omega
        rw [grownAs_other c _ _ _ _ _ this e]; exact h.regions r this
  refine (a.need (Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unit ≠ .Large))).addNode' (drawnNodeAs c u family ring count unit slot sealed)
    (by have := h.lengths; show c.plan.nodes.val.length + 1 ≤ m; omega) ⟨hr, h2, Nat.zero_le _, h.slotOf_lt ring, ?_⟩
  show (word _).val < (vec _).val.length
  rw [h.spot_val, h.grownAs_val]; omega
theorem Sound.drawn (u : Use) (family : Family) {ring : Ring} {count : Usize} (sealed : Bool) (hr : RingOk ring)
    (h1 : n + room ring count.val + 1 ≤ m) (h2 : count.val ≤ m) : Sound (drawn u family ring count sealed c).2 m :=
  h.drawnAs hm u family _ sealed hr (unitOf_ok ring) h1 h2
theorem Sound.apartAs (u : Use) {ring : Ring} {count slot : Usize} {copy : Option Usize} {unit : program.Unit} (sealed : Bool) (hr : RingOk ring)
    (hu : UnitOk unit) (h1 : n + room ring count.val + 1 ≤ m) (h2 : count.val ≤ m) (hs : slot.val < c.plan.terms.slots.val)
    (hc : ∀ i ∈ copy, i.val < c.plan.regions.val.length) : Sound (apartAs u ring count slot copy unit sealed c).2 m := by
  have h' := h.mono (by omega) hm
  have a : Sound { c with plan.regions := snoc c.plan.regions (apartRegionAs u ring count slot copy unit) } m := by
    refine h'.withRegions _ (by simp [h.snoc_regions]) ?_ fun r hr => ?_
    · have := h.sums.2.1
      have hw : (word (room ring count.val)).val = _ := word_val (by omega)
      simp only [h.snoc_regions, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        apartRegionAs, hw]
      omega
    · rw [h.snoc_regions] at hr ⊢
      by_cases e : r < c.plan.regions.val.length
      · rw [getElem!_snoc_lt _ e]; exact h.regions r e
      · have : r = c.plan.regions.val.length := by simp at hr; omega
        rw [this, getElem!_snoc]; exact ⟨hu, rfl, rfl, hc⟩
  refine a.addNode' (apartNodeAs c ring count slot sealed) (by have := h.lengths; show c.plan.nodes.val.length + 1 ≤ m; omega)
    ⟨hr, h2, Nat.zero_le _, hs, ?_⟩
  show (word _).val < (snoc _ _).val.length
  rw [h.word_regions, h.snoc_regions]; simp
theorem Sound.apart (u : Use) {ring : Ring} {count slot : Usize} {copy : Option Usize} (hr : RingOk ring)
    (h1 : n + room ring count.val + 1 ≤ m) (h2 : count.val ≤ m) (hs : slot.val < c.plan.terms.slots.val)
    (hc : ∀ i ∈ copy, i.val < c.plan.regions.val.length) : Sound (apart u ring count slot copy c).2 m :=
  h.apartAs hm u false hr (unitOf_ok ring) h1 h2 hs hc
theorem Sound.second {w : Wire} (hw : w.val < c.plan.nodes.val.length) {ring : Ring} (hr : RingOk ring) (sealed : Bool) (h1 : n + 1 ≤ m) :
    Sound (second w ring sealed c).2 m := by
  have x := h.wire hw
  unfold Build.second
  split
  · rename_i r a e
    refine h.addNode hm _ h1 ⟨hr, x.2.1.trans (by omega), Nat.zero_le _, h.slotOf_lt _, ?_⟩
    have := x.2.2.2.2
    rw [show (node c.plan w.val).op = _ from e] at this
    exact this
  · exact h.mono (by omega) hm
theorem Sound.low {a : Wire} (ha : a.val < c.plan.nodes.val.length) (h1 : n + 1 ≤ m) : Sound (low a c).2 m :=
  let x := h.wire ha
  (h.need _).addNode hm _ h1 ⟨ok_bit, x.2.1.trans (by omega), x.2.2.1.trans (by omega), h.slotOf_lt _, ha⟩
theorem Sound.masked (s : Step) (family : Family) (known : U32) (hr : RingOk s.ring)
    (h1 : n + s.count.val + room s.ring s.count.val + 4 ≤ m) (hs : s.round.val ≤ m ∧ s.dot = none ∧ s.parts.val = [] ∧ s.also.val = []) :
    Sound (masked s family known c).2 m := by
  have hl := h.lengths
  have hu := h.sums
  have a := h.drawn hm .Mask family (count := s.count) false hr (by omega) (by omega)
  have b := a.addShown' (ring := s.ring) (count := s.count) (ready := s.round) false (by rw [drawn_publics]; omega) ⟨hr, by omega, hs.1⟩
  have d := b.addNode' ⟨s.ring, s.count, s.round, known, false, slotOf c s.ring, false, .Shown⟩
    (by rw [addShown_nodes, drawn_nodes, h.snoc_nodes]; simp; omega) ⟨hr, by show s.count.val ≤ m; omega, hs.1, h.slotOf_lt _, trivial⟩
  rw [masked_eq]
  refine d.addStep' _ (by rw [addNode_steps, addShown_steps, drawn_steps]; show _ + s.count.val + 1 ≤ m; omega)
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, fun x hx => ?_⟩
  rw [← Option.some.inj hx, drawn_fst, h.word_nodes, addNode_nodes, addShown_nodes, drawn_nodes, h.snoc_two]; simp
theorem Sound.told (s : Step) (hr : RingOk s.ring) (h1 : n + s.count.val + 2 ≤ m)
    (hs : s.round.val ≤ m ∧ s.dot = none ∧ s.parts.val = [] ∧ s.also.val = [] ∧ s.mask = none) : Sound (told s c).2 m := by
  have h' := h.mono (by omega) hm
  refine ⟨hm, h.terms, h.modes, h.slot, ⟨h'.lengths.1, ?_, h'.lengths.2.2⟩, ⟨?_, h'.sums.2⟩, h'.nodes, fun y hy => ?_, fun y hy => ?_,
    h.lines, h.ties, h'.numbers, h'.factors, h.regions, h'.stars, h.wide, fun y hy => ?_, h.kind.1,
    h.kind.2.enrolled (by have := h.steps_le; omega) rfl (by simp [h.snoc_steps])⟩
  · have := h.lengths; simp [h.snoc_publics]; omega
  · have := h.sums.1; simp only [told_steps, h.snoc_steps, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]; omega
  · rw [told_publics, h.snoc_publics] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h'.publics y hy
    · rw [List.mem_singleton.1 hy]; exact ⟨hr, by show s.count.val ≤ m; omega, hs.1⟩
  · rw [told_steps, h.snoc_steps] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h'.steps y hy
    · rw [List.mem_singleton.1 hy]
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun a ha => by rw [show _ = s.mask from rfl, hs.2.2.2.2] at ha; cases ha⟩
  · rw [told_publics, h.snoc_publics] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.picks y hy
    · rw [List.mem_singleton.1 hy]; simp [IsPicks]
omit hm in
theorem Sound.tied_eq {i : ℕ} (hi : i < c.plan.ties.val.length) : ∃ w < c.plan.nodes.val.length, sides c.plan i = [w] ∧
    tied c.plan i = (node c.plan w).count.val := by
  obtain ⟨w, a, b⟩ := h.ties _ (List.getElem_mem hi)
  have : sides c.plan i = [w.val] := by rw [← Proof.sides_eq hi, a]; rfl
  exact ⟨w.val, b, this, by simp [tied, this]⟩
omit hm in
theorem Sound.countOf_le {y : Factors} (hy : match y with
    | .Direct i _ => i.val < c.plan.ties.val.length
    | .Given s => s.val < c.plan.factors.val.length) : (countOf c y).val ≤ n := by
  cases y with
  | Direct i a =>
    obtain ⟨w, hw, -, e⟩ := h.tied_eq hy
    have := (h.wire hw).2.1
    have := h.small
    rw [countOf, word_val (by omega)]; omega
  | Given s => exact h.factors.2 _ (by rw [countOf, getElem!_pos c.plan.factors.val _ hy]; exact List.getElem_mem _)
omit hm in
theorem Sound.sends_round {f : Form} (hf : Named c f) (kind : Kind) (U : U32) {after : Usize} (ha : n + after.val + 1 < 2 ^ 32) :
    (sends c kind f U after).round.val = max (readyOf c f) after.val + 1 := by
  have := h.readyOf_le fun w hw => (hf.2 w hw).1
  exact word_val (by omega)
theorem Sound.opened {f : Form} (hf : Named c f) (U : U32) (after : Usize) (rule : ℕ)
    (h1 : n + (f.products.val.length + 2) * ((Build.head c f).count.val + 1) + starCount c.plan f + after.val + 1 ≤ m) :
    Sound (opened f U after rule c).2 m := by
  have hh := h.head hf
  have hr := h.readyOf_le fun w hw => (hf.2 w hw).1
  have e := h.sends_round hf .Open U (after := after) (by omega)
  have e2 : (f.products.val.length + 2) * ((Build.head c f).count.val + 1) =
    ((Build.head c f).count.val + 1) * (f.products.val.length + 1) + ((Build.head c f).count.val + 1) := by ring
  have a := (h.need (Sendable c .Open f U after)).told (m := n + (Build.head c f).count.val + 2 + after.val) (by omega) (sends c .Open f U after) hh.1
    (by show n + (Build.head c f).count.val + 2 ≤ _; omega) ⟨by omega, rfl, vec_nil, vec_nil, rfl⟩
  exact a.addLineStar hm _ _ _ (by show _ + ((Build.head c f).count.val + 1) * _ + starCount c.plan f ≤ m; omega)
    ⟨hh.1, hf.1, fun w hw => (hf.2 w hw).1, fun s hs => Option.some.inj hs ▸ hh.2.2.2.1⟩
theorem Sound.keep {f : Form} (hf : Named c f) (U : U32) (after : Usize) (h1 : n + ((f.products.val.length + 2) * ((Build.head c f).count.val + 1) +
    room (Build.head c f).ring (Build.head c f).count.val + starCount c.plan f + after.val + 5) ≤ m) : Sound (keep f U after c).2 m := by
  have hh := h.head hf
  have hr := h.readyOf_le fun w hw => (hf.2 w hw).1
  have e := h.sends_round hf .Kept U (after := after) (by omega)
  have e2 : (f.products.val.length + 2) * ((Build.head c f).count.val + 1) =
    ((Build.head c f).count.val + 1) * (f.products.val.length + 1) + ((Build.head c f).count.val + 1) := by ring
  have a := (h.need (Sendable c .Kept f U after ∧ slotOf c (sends c .Kept f U after).ring = (sends c .Kept f U after).slot)).masked
    (m := n + (Build.head c f).count.val + room (Build.head c f).ring (Build.head c f).count.val + 4 + after.val) (by omega)
    (sends c .Kept f U after) .All 0#u32 hh.1 (Nat.le_add_right ..) ⟨by omega, rfl, vec_nil, vec_nil⟩
  refine a.addLineStar hm _ _ _ ?_ ⟨hh.1, hf.1, fun w hw => ?_, fun s hs => Option.some.inj hs ▸ hh.2.2.2.1⟩
  · rw [starCount_start (P := c.plan) (by rw [masked_nodes, (h.need _).snoc_two]; exact List.prefix_append ..) fun w hw => (hf.2 w hw).1]
    show _ + ((Build.head c f).count.val + 1) * _ + _ ≤ m; omega
  · have := (hf.2 w hw).1
    rw [masked_nodes, (h.need _).snoc_two]; simp; omega
theorem Sound.keepUnder {f : Form} (hf : Named c f) (U : U32) (after : Usize) {w : Wire} (hw : w.val < c.plan.nodes.val.length)
    (h1 : n + ((f.products.val.length + 2) * ((Build.head c f).count.val + 1) + starCount c.plan f + after.val + 5) ≤ m) :
    Sound (keepUnder f U after w c).2 m := by
  have hh := h.head hf
  have hr := h.readyOf_le fun w hw => (hf.2 w hw).1
  have e := h.sends_round hf .Kept U (after := after) (by omega)
  have e2 : (f.products.val.length + 2) * ((Build.head c f).count.val + 1) =
    ((Build.head c f).count.val + 1) * (f.products.val.length + 1) + ((Build.head c f).count.val + 1) := by ring
  simp only [Build.keepUnder]
  generalize hd : Build.need c _ = d
  have sd : Sound d n := hd ▸ h.need _
  have pd : d.plan = c.plan := by rw [← hd]; rfl
  have a := sd.low (m := n + after.val + 1) (by omega) (a := w) (pd ▸ hw) (by omega)
  obtain ⟨x0, na⟩ : ∃ x, (Build.low w d).2.plan.nodes.val = c.plan.nodes.val ++ [x] := ⟨_, by rw [← pd]; exact sd.snoc_nodes _⟩
  have b := a.addShown (m := n + after.val + 2) (by omega) (ring := (sends c .Kept f U after).ring) (count := (sends c .Kept f U after).count)
    (ready := (sends c .Kept f U after).round) false (by omega) ⟨hh.1, hh.2.1.trans (by omega), by omega⟩
  have o := b.addNode (m := n + after.val + 3) (by omega) ⟨(sends c .Kept f U after).ring, (sends c .Kept f U after).count,
    (sends c .Kept f U after).round, 0#u32, false, slotOf _ (sends c .Kept f U after).ring, false, .Shown⟩ (by omega)
    ⟨hh.1, hh.2.1.trans (by omega), by show (sends c .Kept f U after).round.val ≤ _; omega, b.slotOf_lt _, trivial⟩
  have no := b.snoc_nodes ⟨(sends c .Kept f U after).ring, (sends c .Kept f U after).count, (sends c .Kept f U after).round, 0#u32, false,
    slotOf (Build.addShown (sends c .Kept f U after).ring (sends c .Kept f U after).count (sends c .Kept f U after).round false (Build.low w d).2).2
      (sends c .Kept f U after).ring, false, .Shown⟩
  rw [addShown_nodes, na] at no
  refine (o.addStep (m := n + after.val + (Build.head c f).count.val + 4) (by omega) _ (by show _ + (Build.head c f).count.val + 1 ≤ _; omega)
    ⟨by show (sends c .Kept f U after).round.val ≤ _; omega, rfl, vec_nil, vec_nil, fun x hx => ?_⟩).addLineStar hm _ _ _ ?_
    ⟨hh.1, hf.1, fun v hv => ?_, fun s hs => ?_⟩
  · rw [← Option.some.inj hx]
    show (word d.plan.nodes.val.length).val < _
    rw [sd.word_nodes, pd, addNode_nodes, addShown_nodes, no]; simp
  · rw [starCount_start (P := c.plan) (by rw [addStep_nodes, addNode_nodes, addShown_nodes, no, List.append_assoc]; exact List.prefix_append ..)
      fun w hw => (hf.2 w hw).1]
    show _ + ((Build.head c f).count.val + 1) * _ + _ ≤ m; omega
  · have := (hf.2 v hv).1
    rw [addStep_nodes, addNode_nodes, addShown_nodes, no]; simp; omega
  · rw [← Option.some.inj hs]
    show _ < d.plan.terms.slots.val
    rw [pd]; exact hh.2.2.2.1
theorem Sound.withPublic {a : Wire} {p : Public} (op : Op) (ho : OpIn c op) (ha : a.val < c.plan.nodes.val.length)
    (hp : p.val < c.plan.publics.val.length) (h1 : n + 1 ≤ m) : Sound (withPublic a p op c).2 m := by
  have b1 := h.wire ha
  have b2 := h.shown hp
  refine (h.need _).addNode hm _ h1 ⟨ok_bit, b2.2.1.trans (by omega), ?_, h.slotOf_lt _, ho⟩
  show (word (max (node c.plan a.val).ready.val (Batch.shown c.plan p.val).ready.val)).val ≤ m
  rw [word_val (by omega)]; omega
omit h hm in
theorem mapM_snoc {α β : Type} (f : α → Makes β) (l : List α) (x : α) (c : Program) :
    (l ++ [x]).mapM f c = ((l.mapM f c).1 ++ [(f x (l.mapM f c).2).1], (f x (l.mapM f c).2).2) := by
  rw [List.mapM_append, List.mapM_cons, List.mapM_nil]; rfl
omit hm in
theorem Sound.slots_le : c.plan.terms.slots.val ≤ 16 := by have := h.terms; unfold Valid at this; omega
omit h hm in
/-- The first k wires of a source that is held in each slot. -/
def inSlotsAs (c : Program) (ring : Ring) (count : Usize) (unit : program.Unit) (sealed : Bool) (k : ℕ) : List Wire × Program :=
  (List.range k).mapM (m := Makes)
    (fun s => apartAs .Source ring count (word s) (if 0 < s then some (word c.plan.regions.val.length) else none) unit sealed) c
omit h hm in
abbrev inSlots (c : Program) (count : Usize) (k : ℕ) : List Wire × Program := inSlotsAs c .K count (unitOf .K) false k
omit h hm in
theorem inSlotsAs_succ (c : Program) (ring : Ring) (count : Usize) (unit : program.Unit) (sealed : Bool) (k : ℕ) :
    inSlotsAs c ring count unit sealed (k + 1) = (let b := (apartAs .Source ring count (word k)
      (if 0 < k then some (word c.plan.regions.val.length) else none) unit sealed (inSlotsAs c ring count unit sealed k).2)
    ((inSlotsAs c ring count unit sealed k).1 ++ [b.1], b.2)) := by rw [inSlotsAs, List.range_succ, mapM_snoc]; rfl
omit h hm in
theorem inSlots_succ (c : Program) (count : Usize) (k : ℕ) : inSlots c count (k + 1) =
    (let b := apart .Source .K count (word k) (if 0 < k then some (word c.plan.regions.val.length) else none) (inSlots c count k).2
    ((inSlots c count k).1 ++ [b.1], b.2)) := inSlotsAs_succ ..
omit h hm in
theorem sourceInAll_eq (c : Program) (count : Usize) :
    sourceInAll count c = (vec (inSlots c count c.plan.terms.slots.val).1, (inSlots c count c.plan.terms.slots.val).2) := rfl
omit h hm in
theorem sourceSmall_eq (c : Program) (count : Usize) : sourceSmall count c =
    (let a := inSlotsAs c (zRing 17) count .Small true c.plan.terms.slots.val
    let b := second a.1[0]! .P false a.2
    let d := second a.1[0]! .Residue false b.2
    ((b.1, d.1, vec a.1), d.2)) := rfl
omit h hm in
/-- It adds wires and regions alone. -/
theorem inSlotsAs_frame (c : Program) (ring : Ring) (count : Usize) (unit : program.Unit) (sealed : Bool) (k : ℕ) :
    ∃ N R b, (inSlotsAs c ring count unit sealed k).2 = { c with plan.nodes := N, plan.regions := R, refused := b } := by
  induction k with
  | zero => exact ⟨_, _, _, rfl⟩
  | succ k ih =>
    obtain ⟨N, R, b, e⟩ := ih
    rw [inSlotsAs_succ, e]
    exact ⟨_, _, _, rfl⟩
omit h hm in
theorem inSlots_frame (c : Program) (count : Usize) (k : ℕ) : ∃ N R b, (inSlots c count k).2 =
    { c with plan.nodes := N, plan.regions := R, refused := b } := inSlotsAs_frame ..
omit h hm in
theorem second_frame (c : Program) (w : Wire) (ring : Ring) (sealed : Bool) :
    ∃ N b, (second w ring sealed c).2 = { c with plan.nodes := N, refused := b } := by
  unfold Build.second; split <;> exact ⟨_, _, rfl⟩
omit hm in
theorem Sound.inSlotsAs {ring : Ring} (hr : RingOk ring) (count : Usize) {unit : program.Unit} (hu : UnitOk unit) (sealed : Bool) (k : ℕ)
    (hc : count.val ≤ room ring count.val) (hk : k ≤ c.plan.terms.slots.val) (h1 : n + k * (room ring count.val + 1) < 2 ^ 32 - 2 ^ 20) :
    let a := inSlotsAs c ring count unit sealed k
    Sound a.2 (n + k * (room ring count.val + 1)) ∧ a.2.plan.regions.val.length = c.plan.regions.val.length + k ∧
      a.2.plan.nodes.val.length = c.plan.nodes.val.length + k ∧ a.1 = (List.range k).map fun i => word (c.plan.nodes.val.length + i) := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; exact ⟨h, rfl, rfl, rfl⟩
  | succ k ih =>
    have e : (k + 1) * (room ring count.val + 1) = k * (room ring count.val + 1) + (room ring count.val + 1) := by ring
    obtain ⟨a, l, l', l''⟩ := ih (by omega) (by omega)
    obtain ⟨N, R, b, f⟩ := inSlotsAs_frame c ring count unit sealed k
    have t : (Build.inSlotsAs c ring count unit sealed k).2.plan.terms = c.plan.terms := by rw [f]
    have := h.slots_le
    rw [inSlotsAs_succ]
    refine ⟨a.apartAs h1 .Source sealed hr hu (by omega) (by omega) (by rw [t, word_val (by omega)]; omega) fun i hi => ?_,
      by simp only [apartAs_regions, a.snoc_regions]; simp [l]; omega, by simp only [apartAs_nodes, a.snoc_nodes]; simp [l']; omega,
      by simp only [apartAs_fst, l', l'', List.range_succ, List.map_append, List.map_cons, List.map_nil]⟩
    split at hi
    · rw [← Option.some.inj hi, h.word_regions]; omega
    · cases hi
omit hm in
theorem Sound.inSlots (count : Usize) (k : ℕ) (hk : k ≤ c.plan.terms.slots.val) (h1 : n + k * (4 * count.val + 1) < 2 ^ 32 - 2 ^ 20) :
    Sound (inSlots c count k).2 (n + k * (4 * count.val + 1)) ∧
      (inSlots c count k).2.plan.regions.val.length = c.plan.regions.val.length + k :=
  let a := h.inSlotsAs ok_k count (unitOf_ok .K) false k (by show _ ≤ 4 * _; omega) hk h1
  ⟨a.1, a.2.1⟩
omit h hm in
theorem unit_up : UnitOk .Up := ⟨nofun, by decide⟩
omit h hm in
theorem unit_down : UnitOk .Down := ⟨nofun, by decide⟩
omit h hm in
theorem unit_small : UnitOk .Small := ⟨nofun, by decide⟩
omit hm in
/-- The first wire of a small source. -/
theorem Sound.small_first (count : Usize) (h1 : n + 16 * (count.val + 1) < 2 ^ 32 - 2 ^ 20) :
    let a := Build.inSlotsAs c (zRing 17) count .Small true c.plan.terms.slots.val
    Sound a.2 (n + 16 * (count.val + 1)) ∧ a.1[0]! = word c.plan.nodes.val.length ∧ c.plan.nodes.val.length < a.2.plan.nodes.val.length := by
  have b := Nat.mul_le_mul_right (count.val + 1) h.slots_le
  have p := h.slot
  obtain ⟨x, -, y, z⟩ := h.inSlotsAs ok_17 count unit_small true _ le_rfl le_rfl (by show n + _ * (count.val + 1) < _; omega)
  refine ⟨x.mono (by show n + _ * (count.val + 1) ≤ _; omega) h1, ?_, by omega⟩
  rw [z, getElem!_pos _ _ (by simp; omega)]; simp
theorem Sound.call (x : Call) (hx : x.Ok c) (h1 : n + x.cost c ≤ m) : Sound (x.next c) m := by
  have hl := h.lengths
  have hu := h.sums
  cases x with
  | turnTo s => exact (h.turnTo hx).mono (by simp [Call.cost] at h1; omega) hm
  | output w =>
    have e : (vec (c.plan.nodes.val.set w.val { Build.wire c w with output := true })).val = _ := vec_val (by simp; omega)
    refine (h.withNodes _ ?_ ?_ (fun y hy => ?_) fun v hv => ?_).mono (by simp [Call.cost] at h1; omega) hm
    · simp [e]
    · simp [e, hl.1]
    · rw [e] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · exact h.nodes y hy
      · exact h.wire hx.1
    · rw [e]
      by_cases o : w.val = v
      · subst o; rw [getElem!_pos _ _ (by simpa using hv), List.getElem_set_self]; rfl
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne o, ← List.getElem!_eq_getElem?_getD]; rfl
  | source y r k => simp only [Call.cost] at h1; exact (h.need _).drawn hm _ y _ hx (by omega) (by omega)
  | paired k =>
    simp only [Call.cost] at h1
    have r : room .Residue k.val = k.val := rfl
    have z : (0#usize).val < c.plan.terms.slots.val := Nat.lt_of_le_of_lt (Nat.zero_le _) h.slot
    have a := h.apart (m := n + k.val + 1) (by omega) .Source (count := k) (copy := none) ok_res (by omega) (by omega) z (by simp)
    simp only [Call.next, Build.paired]
    split
    · exact a.mono (by omega) hm
    · refine a.apart hm .Source ok_res (by omega) (by omega) h.slot fun i hi => ?_
      rw [← Option.some.inj hi, h.word_regions, apart_regions, h.snoc_regions]; simp
  | given r k t U => simp only [Call.cost] at h1; exact (h.need _).addNode hm _ (by omega) ⟨hx, by simp; omega, by simp; omega, h.slotOf_lt _, trivial⟩
  | ofSet U k t =>
    simp only [Call.cost] at h1; exact (h.need _).addNode hm _ (by omega) ⟨ok_bit, by simp; omega, by simp; omega, h.slotOf_lt _, trivial⟩
  | givenPublic k t => simp only [Call.cost] at h1; exact h.addShown hm _ (by omega) ⟨ok_bit, by omega, by omega⟩
  | xor a b =>
    simp only [Call.cost] at h1
    have b1 := h.wire hx.1.1
    have b2 := h.wire hx.2.1
    refine (h.need _).addNode hm _ h1 ⟨ok_bit, b1.2.1.trans (by omega), ?_, h.slotOf_lt _, trivial⟩
    show (word (max (node c.plan a.val).ready.val (node c.plan b.val).ready.val)).val ≤ m
    rw [word_val (by omega)]; omega
  | not a =>
    simp only [Call.cost] at h1
    have b1 := h.wire hx.1
    exact (h.need _).addNode hm _ h1 ⟨ok_bit, b1.2.1.trans (by omega), b1.2.2.1.trans (by omega), h.slotOf_lt _, trivial⟩
  | and a p => exact h.withPublic hm _ trivial hx.1.1 hx.2 h1
  | flip a p => exact h.withPublic hm _ trivial hx.1.1 hx.2 h1
  | concat l =>
    simp only [Call.cost] at h1
    have b : most (l.map fun x => (Build.wire c x.1).ready.val) ≤ n := most_le fun y hy => by
      obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hy
      exact (h.wire (hx x hx').1.1).2.2.1
    refine (h.need _).addNode hm _ (by omega) ⟨ok_bit, ?_, ?_, h.slotOf_lt _, trivial⟩
    · show (word _).val ≤ m
      rw [word_val (by omega)]; omega
    · show (word _).val ≤ m
      rw [word_val (by omega)]; omega
  | input j r k t =>
    simp only [Call.cost] at h1
    exact (h.need _).masked hm _ _ _ hx (by show n + k.val + room r k.val + 4 ≤ m; omega) ⟨by show t.val ≤ m; omega, rfl, vec_nil, vec_nil⟩
  | keep f U t => exact h.keep hm hx U t h1
  | «open» f U t => simp only [Call.cost] at h1; exact h.opened hm hx U t 1 (by unfold starCount; omega)
  | loose r k v U t =>
    simp only [Call.cost] at h1
    have a := (h.need ((r = .K ∨ r = .F) ∧ v.val ∈ allTargets c.plan ∧ Panel c U True ∧ c.slot.val = 0)).drawn hm
      (count := k) .Mask .All true hx (by omega) (by omega)
    refine a.addStep' _ (by rw [drawn_steps, need_plan]; show _ + k.val + 1 ≤ m; omega)
      ⟨by show t.val ≤ m; omega, rfl, vec_nil, vec_nil, fun x hx => ?_⟩
    rw [← Option.some.inj hx, drawn_fst, drawn_nodes, need_plan, h.snoc_nodes, h.word_nodes]; simp
  | sum U k t =>
    simp only [Call.cost] at h1
    exact h.told hm _ ok_res (by show n + k.val + 2 ≤ m; omega) ⟨by show t.val ≤ m; omega, rfl, vec_nil, vec_nil, rfl⟩
  | cut U k y t =>
    simp only [Call.cost] at h1
    have g : k.val / max y.group.val 1 * card U ≤ k.val * 32 := Nat.mul_le_mul (Nat.div_le_self ..) (card_le U)
    have a := (h.need (0 < y.group.val ∧ y.group.val ∣ k.val ∧ 0 < y.kept.val ∧ y.kept.val ≤ y.bits.val ∧ y.bits.val ≤ 13 ∧
      y.offset.val < 2 ^ 13)).addShown hm (ring := .Residue) (count := k) (ready := t) false (by omega) ⟨ok_res, by omega, by omega⟩
    have b := a.addShown' (ring := .Bit) (count := word (k.val / max y.group.val 1 * card U)) (ready := t) false
      (by rw [addShown_publics, need_plan, h.snoc_publics]; simp; omega) ⟨ok_bit, by rw [word_val (by omega)]; omega, by omega⟩
    exact b.addStep' _ (by rw [addShown_steps, addShown_steps, need_plan]; show _ + k.val + 1 ≤ m; omega)
      ⟨by show t.val ≤ m; omega, rfl, vec_nil, vec_nil, fun x hx => by cases hx⟩
  | claim f =>
    simp only [Call.cost] at h1
    have hh := h.head hx
    exact (h.need _).addLineStar hm _ _ _ (by rw [Nat.mul_comm, Nat.add_assoc]; exact h1)
      ⟨hh.1, hx.1, fun w hw => (hx.2 w hw).1, fun s hs => Option.some.inj hs ▸ h.slot⟩
  | sourceInAll k =>
    simp only [Call.cost] at h1
    have := Nat.mul_le_mul_right (4 * k.val + 1) h.slots_le
    exact (h.inSlots k _ le_rfl (by omega)).1.mono (by omega) hm
  | sumOf l b =>
    simp only [Call.cost] at h1
    have b0 := h.wire (hx.2 l[0]! (by rw [getElem!_pos l 0 (List.length_pos_iff.2 hx.1)]; exact List.getElem_mem _)).1
    have b : most (l.map fun x => (Build.wire c x).ready.val) ≤ n := most_le fun y hy => by
      obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hy
      exact (h.wire (hx.2 x hx').1).2.2.1
    refine (h.need _).addNode hm _ (by omega) ⟨ok_bit, b0.2.1.trans (by omega), ?_, h.slotOf_lt _, trivial⟩
    show (word _).val ≤ m
    rw [word_val (by omega)]; omega
  | zeros k => simp only [Call.cost] at h1; exact h.addNode hm _ (by omega) ⟨ok_bit, by simp; omega, by simp, h.slotOf_lt _, trivial⟩
  | note j k t =>
    simp only [Call.cost] at h1
    exact (h.need _).told hm _ ok_res (by show n + k.val + 2 ≤ m; omega) ⟨by show t.val ≤ m; omega, rfl, vec_nil, vec_nil, rfl⟩
  | checkRing b => exact (h.checkRing hx).mono (by simp [Call.cost] at h1; omega) hm
  | guard U b => exact (h.guard U b).mono (by simp [Call.cost] at h1; omega) hm
  | «seal» b => exact (h.seal b).mono (by simp [Call.cost] at h1; omega) hm
  | sourceUp k =>
    simp only [Call.cost] at h1
    have a := h.drawnAs (m := n + k.val + 1) (by omega) .Source .All (count := k) c.slot false ok_17 unit_up le_rfl (by omega)
    exact a.second hm (by rw [drawnAs_fst, h.word_nodes, drawnAs_nodes, h.snoc_nodes]; simp) ok_p true (by omega)
  | sourceDown k =>
    simp only [Call.cost] at h1
    have a := h.drawnAs (m := n + k.val + 1) (by omega) .Source .All (count := k) c.slot true ok_p unit_down le_rfl (by omega)
    exact a.second hm (by rw [drawnAs_fst, h.word_nodes, drawnAs_nodes, h.snoc_nodes]; simp) ok_41 false (by omega)
  | sourceSmall k =>
    simp only [Call.cost] at h1
    obtain ⟨a, e, l⟩ := h.small_first k (by omega)
    simp only [Call.next, sourceSmall_eq, e]
    have b := a.second (m := n + 16 * (k.val + 1) + 1) (by omega) (w := word c.plan.nodes.val.length) (by rw [h.word_nodes]; exact l) ok_p false le_rfl
    refine b.second hm ?_ ok_res false (by omega)
    rw [h.word_nodes]
    unfold Build.second; split
    · rw [addNode_nodes, a.snoc_nodes]; simp; omega
    · exact l
  | low a => exact h.low hm hx.1 h1
  | keepUnder f U t w => simp only [Call.cost] at h1; exact h.keepUnder hm hx.1 U t hx.2.1 (by unfold starCount; omega)
  | tie w =>
    simp only [Call.cost] at h1
    have h' := h.mono (by omega) hm
    refine ⟨hm, h.terms, h.modes, h.slot, ⟨h'.lengths.1, h'.lengths.2.1, ?_, h'.lengths.2.2.2⟩, h'.sums, h'.nodes, h'.publics,
      h'.steps, h.lines, fun y hy => ?_, h'.numbers, h'.factors, h.regions, h'.stars, h.wide, h.picks, h.kind⟩
    · show (snoc c.plan.ties (vec [w])).val.length ≤ m
      simp [h.snoc_ties]; omega
    · rw [show (Call.next c (.tie w)).plan.ties.val = _ from h.snoc_ties (vec [w])] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact h.ties y hy
      · rw [List.mem_singleton.1 hy]; exact ⟨w, vec_val (by simp), hx.1⟩
  | factors k t =>
    simp only [Call.cost] at h1
    have h' := h.mono (by omega) hm
    have := h.factors.1
    refine ⟨hm, h.terms, h.modes, h.slot, ⟨h'.lengths.1, h'.lengths.2.1, h'.lengths.2.2.1, ?_, h'.lengths.2.2.2.2⟩, h'.sums, h'.nodes,
      h'.publics, h'.steps, h.lines, h.ties, h'.numbers, ⟨?_, fun y hy => ?_⟩, h.regions, h'.stars, h.wide, h.picks, h.kind⟩
    · show (snoc c.plan.factors k).val.length ≤ m
      simp [h.snoc_factors]; omega
    · show (word (max c.plan.factors_ready.val t.val)).val ≤ m
      rw [word_val (by omega)]; omega
    · rw [show (Call.next c (.factors k t)).plan.factors.val = _ from h.snoc_factors k] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact h'.factors.2 y hy
      · rw [List.mem_singleton.1 hy]; omega
  | numbers j l y =>
    simp only [Call.cost] at h1
    have h' := h.mono (by omega) hm
    have e : (vec l).val = l := vec_val (by omega)
    have e' : (Call.next c (.numbers j l y)).plan.numbers.val = _ := h.snoc_numbers ⟨j, countOf c y, vec l, y, 0#usize⟩
    refine ⟨hm, h.terms, h.modes, h.slot, h'.lengths, ⟨h'.sums.1, h'.sums.2.1, h'.sums.2.2.1, ?_⟩, h'.nodes, h'.publics,
      h'.steps, h.lines, h.ties, fun z hz => ?_, h'.factors, h.regions, h'.stars, h.wide, h.picks, h.kind⟩
    · simp only [e', List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e]; omega
    · rw [e'] at hz
      rcases List.mem_append.1 hz with hz | hz
      · exact h'.numbers z hz
      · rw [List.mem_singleton.1 hz]
        exact ⟨rfl, (h.countOf_le hx.2).trans (by omega), fun b hb => (hx.1 b (e ▸ hb)).1⟩
end

theorem keepUnder_frame (c : Program) (f : Form) (U : U32) (t : Usize) (w : Wire) : let d := (keepUnder f U t w c).2
    d.plan.link = c.plan.link ∧ d.plan.folds = c.plan.folds ∧ d.plan.regions = c.plan.regions ∧ d.plan.terms = c.plan.terms ∧
    d.plan.parties = c.plan.parties ∧ d.plan.ties = c.plan.ties ∧ d.plan.numbers = c.plan.numbers ∧ d.plan.factors = c.plan.factors ∧
    d.plan.factors_ready = c.plan.factors_ready ∧ d.slot = c.slot ∧ d.wide = c.wide := by
  simp only [keepUnder, low, newNode_eq, addLine_link, addStep_link, addNode_link, addShown_link, need_plan, addLine_folds, addStep_folds,
    addNode_folds, addShown_folds, addLine_regions, addStep_regions, addNode_regions, addShown_regions, addLine_terms, addStep_terms,
    addNode_terms, addShown_terms, addLine_parties, addStep_parties, addNode_parties, addShown_parties, addLine_ties, addStep_ties,
    addNode_ties, addShown_ties, addLine_numbers, addStep_numbers, addNode_numbers, addShown_numbers, addLine_factors, addStep_factors,
    addNode_factors, addShown_factors, addLine_factors_ready, addStep_factors_ready, addNode_factors_ready, addShown_factors_ready,
    addLine_slot, addStep_slot, addNode_slot, addShown_slot, need_slot, addLine_wide, addStep_wide, addNode_wide, addShown_wide, need_wide,
    and_self]
/-- Before finish a program has no link, no check and no blind. -/
def Unclosed (c : Program) : Prop := c.plan.link = none ∧ c.plan.folds.val = [] ∧ ∀ G ∈ c.plan.regions.val, G.stream = .Source ∨ G.stream = .Mask
theorem Sound.packing {c n} (h : Sound c n) (on : Bool) : Sound (packing on c) n :=
  ⟨h.small, h.terms, h.modes, h.slot, h.lengths, h.sums, h.nodes, h.publics, h.steps, h.lines, h.ties, h.numbers, h.factors, h.regions,
    h.stars, h.wide, h.picks, h.kind⟩
theorem Built.sound {c n} (h : Built c n) : Sound c n := by
  induction h with
  | new t p m ht _ hm =>
    refine ⟨by omega, ht, ⟨rfl, rfl, rfl, vec_nil⟩, ht.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, .plain rfl⟩ <;> simp [Build.new]
  | call x _ hx h1 hm ih => exact ih.call (by omega) x hx h1
  | pack on _ ih => exact ih.packing on
theorem Built.lt {c n} (h : Built c n) : n < 2 ^ 31 := by induction h <;> assumption
/-- All regions after a draw from the stream u are earlier ones or read u. -/
theorem mem_grownAs {c : Program} {u : Use} {family : Family} {unit : program.Unit} {slot : Usize} {k : ℕ} {G : Region}
    (h : G ∈ grownAs c u family unit slot k) : G ∈ c.plan.regions.val ∨ G.stream = u := by
  rcases List.mem_or_eq_of_mem_set h with h | rfl
  · rcases List.mem_append.1 h with h | h
    · exact .inl h
    · split at h
      · cases h
      · rw [List.mem_singleton.1 h]; exact .inr rfl
  · exact .inr (beforeAs_fields c u family unit slot).1
theorem mem_grown {c : Program} {u : Use} {family : Family} {ring : Ring} {count : Usize} {G : Region} (h : G ∈ grown c u family ring count) :
    G ∈ c.plan.regions.val ∨ G.stream = u := mem_grownAs h
theorem Unclosed.grown {c c' : Program} {n} (h : Sound c n) (g : Unclosed c) {u : Use} {family : Family} {unit : program.Unit} {slot : Usize}
    {k : ℕ} (hu : u = .Source ∨ u = .Mask) (h1 : c'.plan.link = c.plan.link) (h2 : c'.plan.folds = c.plan.folds)
    (h3 : c'.plan.regions = vec (grownAs c u family unit slot k)) : Unclosed c' := by
  refine ⟨h1 ▸ g.1, h2 ▸ g.2.1, fun G hG => ?_⟩
  rw [h3, h.grownAs_val] at hG
  rcases mem_grownAs hG with a | a
  · exact g.2.2 G a
  · rw [a]; exact hu
theorem Unclosed.drawnAs {c : Program} {n} (h : Sound c n) (g : Unclosed c) (family : Family) (ring : Ring) (count : Usize)
    (unit : program.Unit) (slot : Usize) (sealed : Bool) : Unclosed (drawnAs .Source family ring count unit slot sealed c).2 :=
  g.grown h (.inl rfl) rfl rfl (drawnAs_regions c _ family ring count unit slot sealed)
theorem Unclosed.second {c : Program} (g : Unclosed c) (w : Wire) (ring : Ring) (sealed : Bool) : Unclosed (second w ring sealed c).2 := by
  unfold Build.second; split <;> exact g
theorem Unclosed.drawn {c : Program} {n} (h : Sound c n) (g : Unclosed c) {u : Use} (hu : u = .Source ∨ u = .Mask) (family : Family)
    (ring : Ring) (count : Usize) (sealed : Bool) : Unclosed (drawn u family ring count sealed c).2 :=
  g.grown h hu (drawn_link c u family ring count sealed) (drawn_folds c u family ring count sealed) (drawn_regions c u family ring count sealed)
theorem Unclosed.masked {c : Program} {n} (h : Sound c n) (g : Unclosed c) (s : Step) (family : Family) (known : U32) :
    Unclosed (masked s family known c).2 :=
  g.grown h (.inr rfl) (masked_link c s family known) (masked_folds c s family known) (masked_regions c s family known)
theorem Unclosed.need {c : Program} (g : Unclosed c) (p : Prop) : Unclosed (need c p) := g
theorem Unclosed.addLine {c : Program} (g : Unclosed c) (ring count f w u slot rule) : Unclosed (addLine ring count f w u slot rule c) := g
theorem Unclosed.addStep {c : Program} (g : Unclosed c) (s) : Unclosed (addStep s c).2 := g
theorem Unclosed.apartAs {c : Program} {n} (h : Sound c n) (g : Unclosed c) (ring : Ring) (count slot : Usize) (copy : Option Usize)
    (unit : program.Unit) (sealed : Bool) : Unclosed (apartAs .Source ring count slot copy unit sealed c).2 := by
  refine ⟨g.1, g.2.1, fun G hG => ?_⟩
  rw [apartAs_regions, h.snoc_regions] at hG
  rcases List.mem_append.1 hG with a | a
  · exact g.2.2 G a
  · rw [List.mem_singleton.1 a]; exact .inl rfl
theorem Unclosed.apart {c : Program} {n} (h : Sound c n) (g : Unclosed c) (ring : Ring) (count slot : Usize) (copy : Option Usize) :
    Unclosed (apart .Source ring count slot copy c).2 := g.apartAs h ..
theorem Unclosed.inSlotsAs {c : Program} {n} (h : Sound c n) (g : Unclosed c) {ring : Ring} (hr : RingOk ring) (count : Usize)
    {unit : program.Unit} (hu : UnitOk unit) (sealed : Bool) (hc : count.val ≤ room ring count.val) (k : ℕ) (hk : k ≤ c.plan.terms.slots.val)
    (h1 : n + k * (room ring count.val + 1) < 2 ^ 32 - 2 ^ 20) : Unclosed (inSlotsAs c ring count unit sealed k).2 := by
  induction k with
  | zero => exact g
  | succ k ih =>
    have e : (k + 1) * (room ring count.val + 1) = k * (room ring count.val + 1) + (room ring count.val + 1) := by ring
    rw [inSlotsAs_succ]
    exact (ih (by omega) (by omega)).apartAs (h.inSlotsAs hr count hu sealed k hc (by omega) (by omega)).1 ..
theorem Unclosed.call {c : Program} {n m} (ih : Unclosed c) (h : Sound c n) (x : Call) (h1 : n + x.cost c ≤ m) (hm : m < 2 ^ 31) :
    Unclosed (x.next c) := by
    cases x with
    | source y r k => exact (ih.need _).drawn (h.need _) (.inl rfl) y r k false
    | input j r k t => simp only [Call.next, Build.input, listed']; exact (ih.need _).masked (h.need _) ..
    | keep f U t => simp only [Call.next, Build.keep]; exact ((ih.need _).masked (h.need _) ..).addLine ..
    | loose r k v U t => simp only [Call.next, Build.loose]; exact ((ih.need _).drawn (h.need _) (.inr rfl) ..).addStep _
    | paired k =>
      simp only [Call.cost] at h1
      have z : (0#usize).val < c.plan.terms.slots.val := Nat.lt_of_le_of_lt (Nat.zero_le _) h.slot
      have a := h.apart (m := n + k.val + 1) (by omega) .Source (count := k) (copy := none) ok_res le_rfl (by omega) z (by simp)
      simp only [Call.next, Build.paired]
      split
      · exact ih.apart h ..
      · exact (ih.apart h ..).apart a ..
    | sourceInAll k =>
      simp only [Call.cost] at h1
      have := Nat.mul_le_mul_right (4 * k.val + 1) h.slots_le
      exact ih.inSlotsAs h ok_k k (unitOf_ok .K) false (by show _ ≤ 4 * _; omega) _ le_rfl (by show n + _ * (4 * k.val + 1) < _; omega)
    | sourceUp k => exact (ih.drawnAs h ..).second ..
    | sourceDown k => exact (ih.drawnAs h ..).second ..
    | sourceSmall k =>
      simp only [Call.cost] at h1
      have := Nat.mul_le_mul_right (k.val + 1) h.slots_le
      exact ((ih.inSlotsAs h ok_17 k unit_small true le_rfl _ le_rfl (by show n + _ * (k.val + 1) < _; omega)).second ..).second ..
    | keepUnder f U t w =>
      have e := keepUnder_frame c f U t w
      simp only [Call.next, Unclosed]
      rw [e.1, e.2.1, e.2.2.1]; exact ih
    | low a => exact ih
    | checkRing b => exact ih
    | «open» f U t => exact ih
    | claim f => exact ih
    | _ => exact ih
theorem Built.unclosed {c n} (h : Built c n) : Unclosed c := by
  induction h with
  | new t p m ht _ hm => exact ⟨rfl, vec_nil, by simp [Build.new]⟩
  | call x b hx h1 hm ih => exact ih.call b.sound x h1 hm
  | pack _ _ ih => exact ih
/-- The call x may follow on a sound program. -/
def Can (c : Program) (x : Call) : Prop := ∃ n, Sound c n ∧ x.Ok c ∧ n + x.cost c < 2 ^ 31
theorem May.can {c x} (h : May c x) : Can c x := let ⟨n, a, b, d⟩ := h; ⟨n, a.sound, b, d⟩
theorem Built.mono {c n m} (h : Built c n) (hm : n ≤ m) (hs : m < 2 ^ 31) : Built c m := by
  induction h with
  | new t p _ ht hf _ => exact .new t p m ht hf hs
  | call x h1 h2 h3 _ => exact .call x h1 h2 (h3.trans hm) hs
  | pack on _ ih => exact (ih hm).pack on

end Refine.SeedEngine.Batch.Build
