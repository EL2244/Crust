import Refine.SeedEngine.Proof.Program.Shape.Form
import Refine.SeedEngine.Proof.Plan.Consts
/-! # send, open and keep -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem Forms.ringNe_eq (a b : Ring) : core.cmp.PartialEq.ne.trait_default Ring.Insts.CoreCmpPartialEqRing a b = ok (!decide (a = b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, ringEq_eq]
theorem Forms.isOpen_eq (a : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq a .Open = ok (decide (a = .Open)) := by
  cases a <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, Kind.read_discriminant]
theorem Forms.formClone_eq (f : Form) : Form.Insts.CoreCloneClone.clone f = ok f := by
  obtain ⟨p, l, s⟩ := f
  unfold Form.Insts.CoreCloneClone.clone
  rw [vecClone_eq _ (fun _ => rfl)]
  cases l <;> cases s <;> simp [core.option.Option.Insts.CoreCloneClone.clone, show ∀ x, (BuiltinClone (Wire × Wire)).clone x = ok x from fun _ => rfl]
theorem Forms.whole_eq {ring : Ring} (h : RingOk ring) : program.Ring.whole ring = ok (decide (ring = .K ∨ ring = .F ∨ Inner ring)) := by
  rcases h with (rfl | rfl | rfl | rfl) | ⟨_, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl <;> simp [program.Ring.whole, Inner]
theorem Forms.multiplies_eq (f : Form) : Form.multiplies f = ok (decide (f.products.val ≠ [] ∨ f.star.isSome)) := by
  unfold Form.multiplies
  by_cases e : f.products.val = [] <;> simp [Forms.empty_eq, e]
/-- The slot that send reads from a form. -/
theorem head_linear {f : Form} (hf : Lies c f) (e : f.products.val = []) : ∃ w, f.linear = some w ∧ w.val < c.plan.nodes.val.length ∧
    head c f = wire c w := by
  have h1 := hf.head
  have h2 := hf.first
  have h3 := hf.pos
  cases hl : f.linear with
  | none => simp [wiresOf, pairs, e, hl] at h3
  | some w =>
    have : wiresOf f = [w] := by simp [wiresOf, pairs, e, hl]
    rw [this] at h1 h2
    exact ⟨w, rfl, h2, h1⟩
theorem head_product {f : Form} (hf : Lies c f) (e : f.products.val ≠ []) :
    (f.products.val[0]!).1.val < c.plan.nodes.val.length ∧ head c f = wire c (f.products.val[0]!).1 := by
  have h1 := hf.head
  have h2 := hf.first
  obtain ⟨x, l, e'⟩ := List.exists_cons_of_ne_nil e
  have : (wiresOf f)[0]! = (f.products.val[0]!).1 := by simp [wiresOf, pairs, e']
  rw [this] at h1 h2
  exact ⟨h2, h1⟩
/-- What send makes of a place. -/
def sent' (c : Program) (s : Step) (f : Form) : Step :=
  { s with form := some f, slot := (head c f).slot
           packed := if 1 < c.plan.terms.slots.val ∧ c.packs ∧ (s.ring = .Bit ∨ s.ring = .Residue ∧ s.kind = .Open ∨ Binary s.ring) ∧
             s.senders = c.plan.parties.preparers then some (head c f).slot else none }
theorem spans_plain (h : c.plan.firm = none) (slot : Usize) : firm.Program.spans c slot = ok true := by
  unfold firm.Program.spans; rw [h]
theorem send_eq (hf : c.follows = false) (hn : c.plan.firm = none) {f : Form} (hl : Lies c f) (p : Usize) (s : Step)
    (hs : p.val < c.plan.steps.val.length) (es : c.plan.steps.val[p.val]! = s) (hr : RingOk s.ring) (hd : s.dot = none)
    (hk : s.packed = none) (hm : ∀ a ∈ s.mask, a.val < c.plan.nodes.val.length) :
    Program.send c p f = ok (some (head c f).slot, need { c with plan.steps := vec (c.plan.steps.val.set p.val (sent' c s f)) }
      (((sent' c s f).packed.isSome ∨ (head c f).slot.val = 0) ∧ ∀ a ∈ s.mask, (wire c a).slot = (head c f).slot)) := by
  unfold Program.send
  simp only [idx _ _ hs, idxMut _ _ hs, es, bind_tc_ok, slotOf_eq hf hr, Forms.empty_eq, unc, hd, Forms.whole_eq hr, Forms.ringNe_eq, Forms.isOpen_eq, Forms.formClone_eq,
    hf, hk, need_eq]
  refine Forms.bind_eq (a := (f.linear, f.linear.elim (slotOf c s.ring) fun w => (wire c w).slot)) ?_ ?_
  · cases hlin : f.linear with
    | none => rfl
    | some w => simp only [nodeAt c _ (hl.mem (w := w) (List.mem_append_right _ (by simp [hlin]))), bind_tc_ok]; rfl
  refine Forms.bind_eq (a := (head c f).slot) ?_ ?_
  · by_cases e : f.products.val = []
    · obtain ⟨w, a, -, b⟩ := head_linear hl e
      simp [e, a, b]
    · obtain ⟨a, b⟩ := head_product hl e
      simp only [e, decide_false, Bool.false_eq_true, if_false, idx f.products 0#usize (List.length_pos_iff.2 e), bind_tc_ok, unc,
        show (0#usize).val = 0 from rfl, nodeAt c _ a, b]
  refine Forms.bind_eq (a := decide (s.ring = .Bit ∨ s.ring = .Residue ∨ Binary s.ring ∨ s.ring = .Large)) ?_ ?_
  · rcases hr with (a | a | a | a) | ⟨_, a | a, -⟩ | a | a | a | a <;> simp [a, Binary, Inner]
  refine Forms.bind_eq (a := decide ((s.ring = .Bit ∨ s.ring = .Residue ∧ s.kind = .Open ∨ Binary s.ring) ∨ s.ring = .Large)) ?_ ?_
  · rcases hr with (a | a | a | a) | ⟨_, a | a, -⟩ | a | a | a | a <;> by_cases b : s.kind = .Open <;> simp [a, b, Binary]
  refine Forms.bind_eq (a := (c.packs, (sent' c s f).packed)) ?_ ?_
  · by_cases large : s.ring = .Large
    · cases e : c.packs <;> simp [sent', large, Binary]
    by_cases a : 1 < c.plan.terms.slots.val <;> by_cases b : s.ring = .Bit ∨ s.ring = .Residue ∧ s.kind = .Open ∨ Binary s.ring <;>
      by_cases d : s.senders = c.plan.parties.preparers <;> cases e : c.packs <;> simp [sent', a, b, d, e, UScalar.lt_equiv, large]
  have e1 : (⟨s.round, s.kind, s.ring, s.count, s.senders, some ⟨f.products, f.linear, f.star⟩, s.mask, s.out, s.public, s.voids,
      (sent' c s f).packed, s.read, (head c f).slot, none, s.inner, s.parts, s.also, s.unseen, s.part⟩ : Step) = sent' c s f := by rw [← hd]; rfl
  have l : p.val < (vec (c.plan.steps.val.set p.val (sent' c s f))).val.length := by
    rw [← set_vec]; simpa using hs
  have e2 : (vec (c.plan.steps.val.set p.val (sent' c s f))).val[p.val]! = sent' c s f := by
    rw [← set_vec, getElem!_pos _ _ (by simpa using hs)]; simp
  simp only [unc, e1]
  rw [spans_plain (by exact hn), bind_tc_ok, if_pos rfl, bind_tc_ok, idx _ _ l, e2, bind_tc_ok, show (sent' c s f).ring = s.ring from rfl,
    Forms.whole_eq hr, bind_tc_ok, show (sent' c s f).mask = s.mask from rfl]
  cases hmask : s.mask with
  | none => exact congrArg (fun x => ok (_, x)) (need_congr _ (by simp [UScalar.eq_equiv (y := 0#usize)]))
  | some a =>
    simp only [need_plan, nodeAt c a (hm a hmask), bind_tc_ok, need_need]
    exact congrArg (fun x => ok (_, x)) (need_congr _ (by simp [UScalar.eq_equiv (y := 0#usize)]))

theorem Lies.grow {c' : Program} {f : Form} (hf : Lies c f) (l : List Node) (e : c'.plan.nodes.val = c.plan.nodes.val ++ l) :
    Lies c' f ∧ Build.head c' f = Build.head c f := by
  have h2 : Lies c' f := ⟨hf.1, fun w hw => by have := hf.2.1 w hw; rw [e, List.length_append]; omega, hf.2.2⟩
  refine ⟨h2, ?_⟩
  rw [h2.head, hf.head, wire, wire, node, node, e]
  exact getElem!_prefix (List.prefix_append ..) hf.first
theorem Forms.set_last {α : Type} (l : List α) (x y : α) : (l ++ [x]).set l.length y = l ++ [y] := by simp
theorem Forms.round_eq (h : Sound c n) {f : Form} (hf : Lies c f) (after : Usize) (hc : after.val + 4 < 2 ^ 32) :
    word (max (word (readyOf c f)).val after.val) + 1#usize = ok (word (max (readyOf c f) after.val + 1)) := by
  have := hf.ready_le h
  have := h.small
  rw [word_val (by omega), add_eq _ _ (by rw [word_val (by omega)]; simp; omega), word_val (by omega)]; rfl
theorem opened_eq (W : Words64) (h : Sound c n) {f : Form} (hf : Lies c f) (U : U32) (after : Usize) (rule : ℕ)
    (hc : after.val + 4 < 2 ^ 32) : Program.opened c f U after (ruled rule) = ok (opened f U after rule c) := by
  have hs := h.small
  have l1 : c.plan.steps.val.length + 1 < 2 ^ 32 := by have := h.steps_le; omega
  have l2 : c.plan.publics.val.length + 1 < 2 ^ 32 := by have := h.lengths.2.1; omega
  have l3 : c.plan.lines.val.length + 1 < 2 ^ 32 := by have := h.lines_le; omega
  have hr := (hf.headFacts h).1
  have w1 := word_val (show c.plan.steps.val.length < 2 ^ 32 by omega)
  unfold Program.opened
  simp only [shape_eq W h hf, bind_tc_ok, unc, Forms.multiplies_eq, fun p => panel_eq (c := need c p) h.terms, need_need, larger_eq,
    Forms.round_eq h hf after hc, fun p => step_eq' (c := need c p) l1 h.kind.2]
  refine Forms.bind_eq (shown_eq' (by exact l2) ..) ?_
  simp only [unc, addShown_steps, addStep_steps, addStep_fst, need_plan]
  refine Forms.bind_eq (idxMut _ _ (by rw [snoc_val _ l1, w1]; simp)) ?_
  simp only [unc, snoc_val _ l1, w1, getElem!_snoc, Forms.set_last]
  refine Forms.bind_eq (send_eq (by exact h.modes.1) (by exact h.kind.1) (f := f) (by exact hf) _ _ (by simp only []; rw [vec_val (by simpa using l1), w1]; simp)
    (by simp only []; rw [vec_val (by simpa using l1), w1, getElem!_snoc]) hr rfl rfl (by simp [bare])) ?_
  simp only [unc, plain_eq, bind_tc_ok, need_plan, addShown_lines, addStep_lines, push_eq _ _ l3]
  rw [vec_val (by simpa using l1), w1, Forms.set_last]
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
  show (need (addStep (bare (sends c .Open f U after).round .Open (head c f).ring (head c f).count U)
    (need c ((Shaped c f ∧ Starred c f) ∧ Panel c U (decide (f.products.val ≠ [] ∨ f.star.isSome) = true)))).2 (((sends c .Open f U after).packed.isSome ∨
      (head c f).slot.val = 0) ∧ ∀ a ∈ (none : Option Wire), (wire c a).slot = (head c f).slot)).refused = false ↔
    (told (sends c .Open f U after) (need c (Sendable c .Open f U after))).2.refused = false
  rw [Build.need_refused, addStep_refused, Build.need_refused, told_refused, Build.need_refused, Sendable, decide_eq_true_eq]
  simp only [Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, and_true]
  show _ ↔ _ ∧ 0 < (sends c .Open f U after).round.val ∧ 0 < (head c f).count.val ∧ U.val ≠ 0 ∧ Within U c.plan.parties.preparers
  show (_ ∧ 0 < (sends c .Open f U after).round.val ∧ 0 < (head c f).count.val ∧ U.val ≠ 0 ∧ Within U c.plan.parties.preparers) ∧ _ ↔ _
  tauto
theorem cost_lies {f : Form} {r : ℕ} (hx : Named c f) (hc : n + ((f.products.val.length + 2) * ((head c f).count.val + 1) + r) < 2 ^ 31) :
    Lies c f ∧ n + 2 * (head c f).count.val + r < 2 ^ 31 := by
  have h1 := Nat.le_mul_of_pos_right (f.products.val.length + 2) (show 0 < (head c f).count.val + 1 by omega)
  have h2 := Nat.mul_le_mul_right ((head c f).count.val + 1) (show 2 ≤ f.products.val.length + 2 by omega)
  exact ⟨⟨hx.1, fun w hw => (hx.2 w hw).1, by omega⟩, by omega⟩
theorem open_eq (W : Words64) {f U t} (h : Can c (.open f U t)) : Program.open c f U t = ok («open» f U t c) := by
  obtain ⟨n, hb, hx, hc⟩ := h
  simp only [Call.cost, Nat.add_assoc] at hc
  obtain ⟨hf, hc⟩ := cost_lies hx hc
  unfold Program.open
  simp only [Forms.ruled_eq rule_open_rows, bind_tc_ok, opened_eq W hb hf U t 1 (by omega), unc]
  rfl
theorem Forms.shr_zero (i : Usize) (h : i.val < 32) : (0#u32 >>> i : Result U32) = ok (bitAt 0#u32 i.val) := shr_eq _ _ h
theorem Forms.kept_rule : rule.KEPT_ROWS = ruled 0 := by unfold rule.KEPT_ROWS; rfl
theorem Forms.plan_ext {P Q : Plan} (h1 : P.terms = Q.terms) (h2 : P.parties = Q.parties) (h3 : P.nodes = Q.nodes) (h4 : P.steps = Q.steps)
    (h5 : P.publics = Q.publics) (h6 : P.lines = Q.lines) (h7 : P.regions = Q.regions) (h8 : P.ties = Q.ties) (h9 : P.numbers = Q.numbers)
    (h10 : P.factors = Q.factors) (h11 : P.factors_ready = Q.factors_ready) (h12 : P.own_wires = Q.own_wires) (h13 : P.link = Q.link)
    (h14 : P.weighed = Q.weighed) (h15 : P.folds = Q.folds) (h16 : P.run = Q.run) (h17 : P.checks = Q.checks) (h18 : P.rounds = Q.rounds)
    (h19 : P.covered = Q.covered := by rfl) (h20 : P.firm = Q.firm := by rfl) (h21 : P.seals = Q.seals := by rfl) : P = Q := by
  cases P; cases Q; simp_all
theorem Forms.grown_need (p : Prop) (u : Use) (y : Family) (ring : Ring) (count : Usize) : grown (need c p) u y ring count = grown c u y ring count := rfl
theorem Forms.drawnNode_need (p : Prop) (u : Use) (ring : Ring) (count : Usize) (b : Bool) :
    drawnNode (need c p) u .All ring count b = drawnNode c u .All ring count b := rfl
/-- send on the place that masked has just filled. -/
theorem send_masked (h : Sound c n) {f : Form} (hf : Lies c f) (s : Step) (hr : RingOk s.ring) (hd : s.dot = none) (hk : s.packed = none) :
    Program.send (masked s .All 0#u32 c).2 (word c.plan.steps.val.length) f = ok (some (head c f).slot,
      need { (masked s .All 0#u32 c).2 with plan.steps := snoc c.plan.steps (sent' c { s with
        mask := some (word c.plan.nodes.val.length), «public» := some (word c.plan.publics.val.length), out := some (outOf c s .All) } f) }
      (((sent' c s f).packed.isSome ∨ (head c f).slot.val = 0) ∧ slotOf c s.ring = (head c f).slot)) := by
  have hs := h.small
  have l0 : c.plan.nodes.val.length + 2 < 2 ^ 32 := by have := h.lengths.1; omega
  have l1 : c.plan.steps.val.length + 1 < 2 ^ 32 := by have := h.steps_le; omega
  have w0 := word_val (show c.plan.nodes.val.length < 2 ^ 32 by omega)
  have w1 := word_val (show c.plan.steps.val.length < 2 ^ 32 by omega)
  have en : (masked s .All 0#u32 c).2.plan.nodes.val = c.plan.nodes.val ++ [drawnNode c .Mask .All s.ring s.count false,
      ⟨s.ring, s.count, s.round, 0#u32, false, slotOf c s.ring, false, .Shown⟩] := by
    rw [masked_nodes, snoc_val _ (by rw [snoc_val _ (by omega)]; simp; omega), snoc_val _ (by omega)]
    simp
  obtain ⟨hf', eh⟩ := hf.grow _ en
  have es : (masked s .All 0#u32 c).2.plan.steps.val = c.plan.steps.val ++ [{ s with
      mask := some (word c.plan.nodes.val.length), «public» := some (word c.plan.publics.val.length), out := some (outOf c s .All) }] := by
    rw [masked_steps, snoc_val _ l1]
  have em : wire (masked s .All 0#u32 c).2 (word c.plan.nodes.val.length) = drawnNode c .Mask .All s.ring s.count false := by
    rw [wire, node, en, w0]; simp
  rw [send_eq (by exact h.modes.1) (by exact h.kind.1) hf' _ _ (by rw [es, w1]; simp) (by rw [es, w1, getElem!_snoc]) (by exact hr)
    (by exact hd) (by exact hk) (by rintro _ ⟨⟩; rw [en, w0]; simp), es, w1, Forms.set_last]
  simp only [sent', eh, Option.mem_def, Option.some.injEq, forall_eq', em, masked_terms, masked_parties, masked_packs]
  rfl

end Refine.SeedEngine.Batch.Build.Code
