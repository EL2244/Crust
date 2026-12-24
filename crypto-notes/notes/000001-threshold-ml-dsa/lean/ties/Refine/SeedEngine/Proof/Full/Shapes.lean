import Refine.SeedEngine.Proof.Full.Drawn
import Refine.SeedEngine.Proof.Program.Shape
import Refine.SeedEngine.Proof.Program.More
/-! # The shape of a form, and the place that sends it -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val snoc_val vec_eq word_eq word_of_val most_le getElem!_snoc getElem!_prefix)
open Build.Code (wiresOf pairs Forms.bind_eq Forms.take_loop Forms.take_mem Forms.empty_eq Forms.toVec_eq Forms.most_snoc Forms.ruled_eq
  Forms.wires_map Forms.wires_length Forms.all_none Forms.all_some Forms.ringNe_eq Forms.isOpen_eq Forms.formClone_eq Forms.multiplies_eq
  Forms.set_last Forms.kept_rule Forms.plan_ext shape_loop0_eq head_linear head_product mod32 mod32_val shl_eq shr_eq bitAt bit_one_iff
  bit_zero_iff bitAt_zero word_wide)
open Build (Starred Binary Inner most_append most_cons most_nil)
open Build.Code (binary_eq Forms.multiple_eq)

/-- The wires of a form exist. -/
abbrev Exists (c : Program) (f : Form) : Prop := Build.Code.Lies c f
theorem multiplies_none {f : Form} (h : f.star = none) : f.multiplies = ok (decide (f.products.val ≠ [])) := by
  rw [Forms.multiplies_eq]; simp [h]
theorem starOk_iff (ring : Ring) {x s : Usize} (hx : x.val < c.plan.nodes.val.length) (hs : s.val < c.plan.nodes.val.length)
    (k : ℕ) : StarOk c.plan ring k x.val s.val ↔ ((wire c x).ring = ring ∧ (wire c s).ring = ring) ∧
      if ring = .P ∨ ring = .Large then k ≤ 256 ∧ (wire c x).count.val = (wire c s).count.val ∧ 256 ∣ (wire c s).count.val ∧ (wire c s).count.val ≤ 8192
      else ((256 ∣ k ∧ 256 ∣ (wire c s).count.val) ∧ 256 * (wire c x).count.val = (wire c s).count.val * k) ∧ Binary ring := by
  unfold StarOk IsWire
  constructor
  · rintro ⟨p, ⟨-, a, b⟩, ⟨z, d, -, e, f⟩ | ⟨z, d, q, -, e, f⟩⟩
    · obtain ⟨m, rfl⟩ := z
      exact ⟨⟨e, a⟩, by rw [if_neg (by simp)]; exact ⟨⟨⟨d, p, b⟩, by unfold wire; rw [f, b]; ring⟩, m, rfl⟩⟩
    · exact ⟨⟨e, a⟩, by rw [if_pos z]; exact ⟨d, f.trans b.symm, ⟨p, b⟩, by unfold wire; omega⟩⟩
  · rintro ⟨⟨a, b⟩, d⟩
    split at d
    · obtain ⟨d, e, ⟨p, f⟩, g⟩ := d
      exact ⟨p, ⟨hs, b, f⟩, .inr ⟨‹_›, d, by omega, hx, a, e.trans f⟩⟩
    · obtain ⟨⟨⟨d, p, f⟩, g⟩, z⟩ := d
      refine ⟨p, ⟨hs, b, f⟩, .inl ⟨z, d, hx, a, Nat.eq_of_mul_eq_mul_left (show 0 < 256 by norm_num) ?_⟩⟩
      rw [f, Nat.mul_assoc] at g; exact g
/-- On values modulo 2^n the rule on slots is that of plain programs. -/
theorem here_binary {w : Wire} (h : Binary (wire c w).ring) : Here c w ↔ Build.Here c w := by
  obtain ⟨k, e⟩ := h
  simp [Here, Build.Here, e, slotOf]
variable [M : Mode]
theorem checks_any {ring : Ring} (hr : WireRing ring) : program.checks ring = ok (decide (Inner ring)) := by
  unfold program.checks; rcases wide_ok hr with ((rfl | rfl | rfl | rfl) | rfl | rfl) | ⟨-, k, rfl | rfl⟩ <;> simp [Build.Inner]
theorem _root_.Refine.SeedEngine.Batch.Full.FormRing.outer {ring : Ring} (hr : FormRing ring) : ¬ Inner ring := by
  rcases hr with ((rfl | rfl | rfl | rfl) | rfl | rfl) | ⟨-, k, rfl, -⟩ <;> simp [Build.Inner]
theorem head_facts (h : Firm c n) {f : Form} (hf : Exists c f) : WireRing (head c f).ring ∧ (head c f).count.val ≤ n ∧ (head c f).slot.val < 32 := by
  rw [hf.head]
  have := h.wire hf.first
  exact ⟨this.1, this.2.1, this.2.2.2.1⟩
theorem ready_le (h : Firm c n) {l : List Usize} (hw : ∀ w ∈ l, w.val < c.plan.nodes.val.length) :
    most (l.map fun w => (wire c w).ready.val) ≤ n := most_le fun x hx => by
  obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hx
  exact (h.wire (hw w hw')).2.2.1
theorem reads_le (h : Firm c n) {f : Form} (hf : ∀ w ∈ reads f, w < c.plan.nodes.val.length) : Build.readyOf c f ≤ n :=
  most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (h.wire (hf w hw)).2.2.1
theorem shape_loop1_eq (h : Firm c n) (l : List Usize) (hl : l.length < 2 ^ 32 - 1) (h0 : 0 < l.length)
    (hw : ∀ w ∈ l, w.val < c.plan.nodes.val.length) (ring : Ring) (count : Usize) {r : ℕ} (hr0 : r ≤ n) :
    Program.shape_loop1 ⟨0#usize, (vec l).len⟩ c (vec l) ring count (word r) = ok (need c (∀ w ∈ l, (wire c w).ring = ring ∧
      (wire c w).count = count ∧ Here c w ∧ (wire c w).slot = (wire c l[0]!).slot ∧ (wire c w).sealed = false),
      word (max r (most (l.map fun w => (wire c w).ready.val)))) := by
  have e0 : (vec l).val = l := vec_val (by omega)
  have hs := h.small
  unfold Program.shape_loop1
  have := Forms.take_loop l (fun (iter1, self1, ready1) => Program.shape_loop1.body (vec l) ring count iter1 self1 ready1)
    (fun t => (need c (∀ w ∈ t, (wire c w).ring = ring ∧ (wire c w).count = count ∧ Here c w ∧ (wire c w).slot = (wire c l[0]!).slot ∧
      (wire c w).sealed = false), word (max r (most (t.map fun w => (wire c w).ready.val))))) id (vec l).len (by simp [e0])
    (fun i it it' hi e => ?_) fun it it' s e => ?_
  · rwa [need_true _ (by simp), List.map_nil, most_nil, Nat.max_zero] at this
  · have hm := hw _ (Forms.take_mem hi)
    have hz := hw _ (Forms.take_mem h0)
    have hr := h.wire hm
    have hb := ready_le h (l := l.take i.val) fun w hw' => hw w (List.mem_of_mem_take hw')
    have hb' := word_val (show max r (most ((l.take i.val).map fun w => (wire c w).ready.val)) < 2 ^ 32 by omega)
    simp only [Program.shape_loop1.body, e, bind_tc_ok, unc, idx (vec l) i (by rwa [e0]), idx (vec l) 0#usize (by rwa [e0]), e0,
      Build.need_plan, nodeAt c _ hm, ringEq_eq, fun p => count_at (need c p) _ hm, need_eq, fun p => here_eq (c := need c p) _ hm hr.1,
      need_need, show (0#usize).val = 0 from rfl, nodeAt c _ hz, fun p => ready_at (need c p) _ hm, larger_eq, Build.Code.need_wire, need_here,
      hb', List.map_append, List.map_singleton, Forms.most_snoc, max_assoc]
    congr 4
    refine need_congr _ ?_
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true]
    tauto
  · simp only [Program.shape_loop1.body, e, bind_tc_ok]; rfl
theorem starred_eq (W : Words64) (h : Firm c n) (ring : Ring) {x s : Usize} (hx : x.val < c.plan.nodes.val.length)
    (hs : s.val < c.plan.nodes.val.length) (count : Usize) (hc : count.val ≤ n) : Program.starred c x s ring count =
      ok (word (max (wire c x).ready.val (wire c s).ready.val),
        need c (StarOk c.plan ring count.val x.val s.val ∧ ∀ w ∈ [x, s], Build.Here c w ∧ (wire c w).sealed = false)) := by
  have small := h.small
  have bx : (wire c x).count.val ≤ n := (h.wire hx).2.1
  have bs : (wire c s).count.val ≤ n := (h.wire hs).2.1
  have m1 : 256#usize * (wire c x).count = ok (word (256 * (wire c x).count.val)) := mul_wide W _ _ (by simp; omega)
  have lt : (wire c s).count.val * count.val < 2 ^ 64 :=
    (Nat.mul_lt_mul'' (show _ < 2 ^ 32 by omega) (show _ < 2 ^ 32 by omega)).trans_eq (by norm_num)
  have m2 := mul_wide W _ _ lt
  have m3 : 32#usize * 256#usize = ok 8192#usize := (mul_wide W _ _ (by simp)).trans (congrArg ok (word_eq (x := 8192#usize) (by simp)).symm)
  rw [need_congr c (q := StarOk c.plan ring count.val x.val s.val ∧ ∀ w ∈ [x, s], Here c w ∧ (wire c w).sealed = false)
    (and_congr_right fun a => ?_)]
  swap
  · obtain ⟨⟨e1, e2⟩, b⟩ := (starOk_iff ring hx hs _).1 a
    have r : WireRing ring := e1 ▸ (h.wire hx).1
    rw [if_neg (by rcases wide_ok r with ((z | z | z | z) | z | z) | ⟨-, _, z | z⟩ <;> simp [z])] at b
    simp only [List.forall_mem_cons, here_binary (e1 ▸ b.2 : Binary (wire c x).ring), here_binary (e2 ▸ b.2 : Binary (wire c s).ring),
      List.not_mem_nil, false_imp_iff, implies_true]
  unfold Program.starred
  simp only [nodeAt c x hx, nodeAt c s hs, bind_tc_ok, ringEq_eq, Forms.multiple_eq]
  refine Forms.bind_eq (a := (s, decide ((wire c x).ring = ring ∧ (wire c s).ring = ring))) (by split <;> simp_all) ?_
  simp only [unc, count_at c x hx, count_at c s hs, bind_tc_ok, m1, m2, m3]
  refine Forms.bind_eq (a := decide (256 ∣ count.val ∧ 256 ∣ (wire c s).count.val)) (by split <;> simp_all) ?_
  refine Forms.bind_eq (a := decide ((256 ∣ count.val ∧ 256 ∣ (wire c s).count.val) ∧
    256 * (wire c x).count.val = (wire c s).count.val * count.val)) ?_ ?_
  · have : word (256 * (wire c x).count.val) = word ((wire c s).count.val * count.val) ↔
        256 * (wire c x).count.val = (wire c s).count.val * count.val := by
      rw [UScalar.eq_equiv, word_wide W (by omega), word_wide W lt]
    split <;> simp_all
  refine Forms.bind_eq (a := decide (count.val ≤ 256 ∧ (wire c x).count.val = (wire c s).count.val ∧ 256 ∣ (wire c s).count.val ∧
    (wire c s).count.val ≤ 8192)) ?_ ?_
  · simp only [UScalar.le_equiv, UScalar.eq_equiv (x := (wire c x).count)]
    split_ifs <;> simp_all
  simp only [binary_eq, need_eq, bind_tc_ok, Build.need_plan, nodeAt c x hx, nodeAt c s hs, need_need,
    fun p => here_eq (c := need c p) x hx (h.wire hx).1, fun p => here_eq (c := need c p) s hs (h.wire hs).1,
    fun p => ready_at (need c p) x hx, fun p => ready_at (need c p) s hs, Build.Code.need_wire, need_here, larger_eq, decide_eq_true_eq,
    Bool.or_eq_true, starOk_iff ring hx hs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  split_ifs <;> refine congrArg (fun y => ok (_, y)) (need_congr _ ?_) <;> simp_all <;> tauto
omit M in
theorem readyOf_split (c : Program) (f : Form) :
    Build.readyOf c f = max (most ((starWires f).map fun w => (node c.plan w).ready.val)) (readyOf c f) := by
  rw [Build.readyOf, reads, List.map_append, most_append, max_comm]; rfl
theorem shape_eq (W : Words64) (h : Firm c n) {f : Form} (hf : Exists c f) :
    Program.shape c f = ok (((head c f).ring, (head c f).count, word (Build.readyOf c f)), need c (Shaped c f ∧ Starred c f)) := by
  have hl := Forms.wires_length hf.2.2
  have e0 : (vec (wiresOf f)).val = wiresOf f := vec_val (by omega)
  have hr : WireRing (wire c (wiresOf f)[0]!).ring := (h.wire hf.first).1
  have hne : wiresOf f ≠ [] := List.length_pos_iff.1 hf.pos
  have e1 (p : Prop) {r : ℕ} (hr : r ≤ n) :=
    shape_loop1_eq (h.need p) _ hl hf.pos (fun w => hf.mem) (wire c (wiresOf f)[0]!).ring (wire c (wiresOf f)[0]!).count hr
  have e3 : Shaped c f ↔ ∀ w ∈ wiresOf f, (wire c w).ring = (wire c (wiresOf f)[0]!).ring ∧ (wire c w).count = (wire c (wiresOf f)[0]!).count ∧
      Here c w ∧ (wire c w).slot = (wire c (wiresOf f)[0]!).slot ∧ (wire c w).sealed = false := by
    simp only [Shaped, Forms.wires_map, List.forall_mem_map, hf.head, word_of_val]
    rfl
  have e4 : ∃ r ≤ n, (match f.star with
      | none => ok (need c (¬ Inner (wire c (wiresOf f)[0]!).ring), 0#usize)
      | some p => do
        let (x, s) := p
        let (ready1, self3) ← Program.starred (need c (¬ Inner (wire c (wiresOf f)[0]!).ring)) x s (wire c (wiresOf f)[0]!).ring
          (wire c (wiresOf f)[0]!).count
        ok (self3, ready1)) = ok (need c (Starred c f), word r) ∧
      Build.readyOf c f = max r (most ((wiresOf f).map fun w => (wire c w).ready.val)) := by
    have ro : Build.readyOf c f = max (most ((starWires f).map fun w => (node c.plan w).ready.val))
        (most ((wiresOf f).map fun w => (wire c w).ready.val)) := by
      rw [readyOf_split, readyOf, Forms.wires_map, List.map_map]; rfl
    refine ⟨_, le_trans (ro ▸ le_max_left ..) (reads_le h hf.2.1), ?_, ro⟩
    rw [Starred, hf.head, starWires]
    cases e : f.star with
    | none => simp [Build.Code.zero_word]
    | some a =>
      have hx : a.1.val < c.plan.nodes.val.length := hf.2.1 _ (Build.mem_reads' (by simp [starWires, e]))
      have hs : a.2.val < c.plan.nodes.val.length := hf.2.1 _ (Build.mem_reads' (by simp [starWires, e]))
      refine Forms.bind_eq (starred_eq W (h.need _) _ hx hs _ (h.wire hf.first).2.1) ?_
      simp only [unc, need_need, Build.need_plan, Build.Code.need_wire, Build.Code.need_here]
      simp [most_cons, wire]
  obtain ⟨r, hr0, e4, e5⟩ := e4
  unfold Program.shape
  rw [need_congr c (and_comm.trans (and_congr_right' e3)), e5]
  cases hlin : f.linear
  all_goals
    first | have e := Forms.all_some hlin hf.2.2 | have e := Forms.all_none hlin
    simp only [shape_loop0_eq _ hf.2.2, bind_tc_ok, e, Forms.empty_eq, e0, hne, if_false, unc,
      idx (vec (wiresOf f)) 0#usize (by rw [e0]; exact hf.pos), show (0#usize).val = 0 from rfl, nodeAt c _ hf.first,
      count_at c _ hf.first, checks_any hr, need_eq, decide_eq_true_eq]
    refine Forms.bind_eq e4 ?_
    simp only [unc, e1 _ hr0, bind_tc_ok, need_need, hf.head, Build.Code.need_wire, need_here]

/-- The slot that send takes: that of the left side of the dot, or of the first wire of the form. -/
def Placed (c : Program) (s : Step) (f : Form) (slot : Usize) : Prop := match s.dot with
  | none => Exists c f ∧ slot = (head c f).slot
  | some d => f.products.val = [] ∧ (∀ w ∈ f.linear, w.val < c.plan.nodes.val.length) ∧ d.left.wire.val < c.plan.nodes.val.length ∧
      slot = (wire c d.left.wire).slot
/-- A place in slot s that all send may travel in a bundle. -/
def SpansIn (o : Option firm.Firm) (run : Bool) (s : Usize) : Prop := ∀ F ∈ o, run = true ∨ 1 < F.span.val ∧ s.val < F.span.val
abbrev Spans (c : Program) (s : Usize) : Prop := SpansIn c.plan.firm c.plan.run s
/-- Packing is off for slot s if it lies past the slots of a bundle. -/
def narrowed (c : Program) (s : Usize) : Program := { c with packs := c.packs && decide (Spans c s) }
omit M in
theorem narrowed_of {s : Usize} (h : c.packs = true → Spans c s) : narrowed c s = c := by
  unfold narrowed
  cases e : c.packs
  · rw [Bool.false_and, ← e]
  · rw [decide_eq_true (h e), Bool.and_true, ← e]
omit M in
theorem spans_plain (h : c.plan.firm = none) (s : Usize) : Spans c s := by simp [SpansIn, h]
omit M in
theorem spans_eq (c : Program) (s : Usize) : firm.Program.spans c s = ok (decide (Spans c s)) := by
  unfold firm.Program.spans Spans SpansIn
  cases c.plan.firm with
  | none => simp
  | some F => cases c.plan.run <;> by_cases a : 1 < F.span.val <;> simp [a, UScalar.lt_equiv]
omit M in
theorem sent_congr {d : Program} (h1 : d.plan.terms = c.plan.terms) (h2 : d.plan.parties = c.plan.parties) (h3 : d.packs = c.packs)
    (h4 : d.follows = c.follows) (h5 : d.plan.firm = c.plan.firm) (h6 : d.plan.run = c.plan.run) (s : Step) (f : Form) (slot : Usize) :
    sent (narrowed d slot) s f slot = sent (narrowed c slot) s f slot := by
  unfold sent narrowed Spans
  dsimp only
  rw [h1, h2, h3, h4, h5, h6]
omit M in
theorem sent_whole {s : Step} (h : Whole s.ring) (f : Form) (slot : Usize) : sent (narrowed c slot) s f slot = sent c s f slot := by
  simp [sent, h]
theorem send_eq {f : Form} (p : Usize) (s : Step) (slot : Usize) (hl : Placed c s f slot)
    (hs : p.val < c.plan.steps.val.length) (es : c.plan.steps.val[p.val]! = s) (hr : FormRing s.ring)
    (hk : s.packed = none) (hm : ∀ a ∈ s.mask, a.val < c.plan.nodes.val.length) :
    Program.send c p f = ok (some slot, need { c with plan.steps := vec (c.plan.steps.val.set p.val (sent (narrowed c slot) s f slot)) }
      (Lies c (sent (narrowed c slot) s f slot) ∧ ∀ a ∈ s.mask, (wire c a).slot = slot)) := by
  have hlin : ∀ w ∈ f.linear, w.val < c.plan.nodes.val.length := fun w hw => by
    unfold Placed at hl
    split at hl
    · exact hl.1.mem (w := w) (List.mem_append_right _ (by simpa using hw))
    · exact hl.2.1 w hw
  unfold Program.send
  simp only [idx _ _ hs, idxMut _ _ hs, es, bind_tc_ok, slotOf_eq c hr.wire, Forms.empty_eq, unc, whole_eq hr, Forms.ringNe_eq, Forms.isOpen_eq,
    Forms.formClone_eq, hk, need_eq]
  refine Forms.bind_eq (a := (f.linear, f.linear.elim (slotOf c s.ring) fun w => (wire c w).slot)) ?_ ?_
  · cases e : f.linear with
    | none => rfl
    | some w => simp only [nodeAt c _ (hlin w e), bind_tc_ok]; rfl
  refine Forms.bind_eq (a := if s.dot = none then slot else f.linear.elim (slotOf c s.ring) fun w => (wire c w).slot) ?_ ?_
  · unfold Placed at hl
    split at hl <;> rename_i hd
    · obtain ⟨hl, rfl⟩ := hl
      by_cases e : f.products.val = []
      · obtain ⟨w, a, -, b⟩ := head_linear hl e
        simp [e, a, b, hd]
      · obtain ⟨a, b⟩ := head_product hl e
        simp only [e, decide_false, Bool.false_eq_true, if_false, idx f.products 0#usize (List.length_pos_iff.2 e), bind_tc_ok, unc,
          show (0#usize).val = 0 from rfl, nodeAt c _ a, b, hd, if_true]
    · simp [hl.1, hd]
  refine Forms.bind_eq (a := slot) ?_ ?_
  · unfold Placed at hl
    split at hl <;> rename_i hd
    · simp [hd]
    · simp only [hd, nodeAt c _ hl.2.2.1, bind_tc_ok, hl.2.2.2]
  refine Forms.bind_eq (a := decide (¬ Whole s.ring)) ?_ ?_
  · rcases hr with ((a | a | a | a) | a | a) | ⟨-, _, a, -⟩ <;> simp [a, Whole]
  refine Forms.bind_eq (a := decide (¬ Whole s.ring ∧ (s.ring ≠ .Residue ∨ s.kind = .Open ∨ c.follows))) ?_ ?_
  · by_cases a : Whole s.ring
    · simp [a]
    · by_cases b : s.kind = .Open <;> by_cases d : s.ring = .Residue <;> simp only [a, b, d] <;> simp [Whole, d]
  refine Forms.bind_eq (a := (c.packs, (sent c s f slot).packed)) ?_ ?_
  · simp only [sent, gt_iff_lt, UScalar.lt_equiv, show (1#usize).val = 1 from rfl, ← and_assoc (a := ¬ Whole s.ring)]
    have large : s.ring ≠ .Large := by rcases hr with ((a | a | a | a) | a | a) | ⟨-, _, a, -⟩ <;> simp [a]
    by_cases a : 1 < c.plan.terms.slots.val <;> by_cases b : ¬ Whole s.ring ∧ (s.ring ≠ .Residue ∨ s.kind = .Open ∨ c.follows) <;>
      by_cases d : s.senders = c.plan.parties.preparers <;> cases e : c.packs <;> first | (simp only [a, eq_false b, d]; simp) | (simp only [a, eq_true b, d]; simp [large])
  have e1 : (⟨s.round, s.kind, s.ring, s.count, s.senders, some ⟨f.products, f.linear, f.star⟩, s.mask, s.out, s.public, s.voids,
      (sent c s f slot).packed, s.read, slot, s.dot, s.inner, s.parts, s.also, s.unseen, s.part⟩ : Step) = sent c s f slot := rfl
  have l (x : Step) : (vec (c.plan.steps.val.set p.val x)).val = c.plan.steps.val.set p.val x := by
    rw [vec, dif_pos (by simp), alloc.vec.Vec.from_val]
  have get (x : Step) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Step) (vec (c.plan.steps.val.set p.val x)) p = ok x := by
    rw [idx _ _ (by rw [l]; simpa using hs), l]; simp [hs]
  simp only [unc, e1]
  refine Forms.bind_eq (a := decide (Spans c slot)) (spans_eq ..) (Forms.bind_eq (a := vec (c.plan.steps.val.set p.val (sent (narrowed c slot) s f slot))) ?_ ?_)
  · by_cases sp : Spans c slot
    · rw [if_pos (decide_eq_true sp), narrowed_of fun _ => sp]
    · rw [if_neg (fun x => sp (of_decide_eq_true x)), idxMut _ _ (by rw [l]; simpa using hs), l]
      simp [sent, narrowed, sp, hs]
  simp only [get, bind_tc_ok, show (sent (narrowed c slot) s f slot).ring = s.ring from rfl,
    show (sent (narrowed c slot) s f slot).mask = s.mask from rfl, whole_eq hr]
  have e2 : (sent (narrowed c slot) s f slot).slot = slot ∧ (sent (narrowed c slot) s f slot).ring = s.ring := ⟨rfl, rfl⟩
  cases hmask : s.mask with
  | none => exact congrArg (fun x => ok (_, x)) (need_congr _ (by simp [Lies, e2, or_assoc, UScalar.eq_equiv (y := 0#usize)]))
  | some a =>
    simp only [Build.need_plan, nodeAt c a (hm a hmask), bind_tc_ok, need_need]
    exact congrArg (fun x => ok (_, x)) (need_congr _ (by simp [Lies, e2, or_assoc, UScalar.eq_equiv (y := 0#usize)]))

/-- send on the place that was added last. -/
theorem send_last {f : Form} (S : alloc.vec.Vec Step) (s : Step) (es : c.plan.steps = snoc S s) (hS : S.val.length + 1 < 2 ^ 32) (slot : Usize)
    (hl : Placed c s f slot) (hr : FormRing s.ring) (hk : s.packed = none) (hm : ∀ a ∈ s.mask, a.val < c.plan.nodes.val.length) :
    Program.send c (word S.val.length) f = ok (some slot, need { c with plan.steps := snoc S (sent (narrowed c slot) s f slot) }
      (Lies c (sent (narrowed c slot) s f slot) ∧ ∀ a ∈ s.mask, (wire c a).slot = slot)) := by
  have w1 := word_val (show S.val.length < 2 ^ 32 by omega)
  rw [send_eq _ s slot hl (by rw [es, w1, snoc_val _ hS]; simp) (by rw [es, w1, snoc_val _ hS, getElem!_snoc]) hr hk hm, es, w1,
    snoc_val _ hS, Forms.set_last]
  rfl

end Refine.SeedEngine.Batch.Full.Code
