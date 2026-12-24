import Refine.SeedEngine.Proof.Program.Shape.Keep
import Refine.SeedEngine.Proof.Program.Seconds
/-! # A kept place under the low bit of a source -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

/-- send on a last place whose mask stood before the last wire. -/
theorem send_under {d e : Program} (h : Sound d n) {f : Form} (hf : Lies d f) {x : Node} {s : Step} {mask : Usize}
    (hm : mask.val < d.plan.nodes.val.length) (en : e.plan.nodes = snoc d.plan.nodes x) (es : e.plan.steps = snoc d.plan.steps s)
    (e1 : e.follows = false) (e2 : e.packs = d.packs) (e3 : e.plan.terms = d.plan.terms) (e4 : e.plan.parties = d.plan.parties)
    (e5 : e.plan.firm = none) (hr : RingOk s.ring) (hd : s.dot = none) (hk : s.packed = none) (em : s.mask = some mask) :
    Program.send e (word d.plan.steps.val.length) f = ok (some (head d f).slot, need { e with plan.steps := snoc d.plan.steps (sent' d s f) }
      (((sent' d s f).packed.isSome ∨ (head d f).slot.val = 0) ∧ (wire d mask).slot = (head d f).slot)) := by
  have t1 : d.plan.steps.val.length + 1 < 2 ^ 32 := by have := (Sound.lens h).2.1; omega
  have en' : e.plan.nodes.val = d.plan.nodes.val ++ [x] := by rw [en, h.snoc_nodes]
  obtain ⟨hf', eh⟩ := hf.grow _ en'
  have ew : wire e mask = wire d mask := by rw [wire, node, en', getElem!_snoc_lt _ hm]; rfl
  rw [send_eq e1 e5 hf' _ s (by rw [es, h.word_steps, snoc_length _ _ t1]; omega) (by rw [es, h.word_steps, snoc_last _ _ t1]) hr hd hk
    (fun a ha => by rw [em] at ha; cases ha; rw [en']; simp; omega), es, h.word_steps, snoc_set _ _ _ t1]
  simp only [sent', eh, em, Option.mem_def, Option.some.injEq, forall_eq', ew, e2, e3, e4]
/-- The reply, the wire, the place and the line. -/
def tailOf (s : Step) (f : Form) (mask : Wire) (d : Program) : (Wire × Public) × Program :=
  let u := addShown s.ring s.count s.round false d
  let o := newNode s.ring s.count s.round 0#u32 .Shown u.2
  let p := addStep { s with mask := some mask, «public» := some u.1, out := some o.1, read := true } o.2
  ((o.1, u.1), addLine s.ring s.count f (some o.1) none (some s.slot) 0 p.2)
/-- The steps after the test of the source, where d is the program with the mask as its last wire. -/
theorem under_tail {d : Program} (h : Sound d n) {f : Form} (hf : Lies d f) (U : U32) (t mask : Usize) (hm : mask.val < d.plan.nodes.val.length)
    (hc : n + t.val + 9 < 2 ^ 32 - 2 ^ 20) : let s := sends d .Kept f U t
    (do let self4 ← Program.bits d mask (head d f).count
        let b1 ← Form.multiplies f
        let self5 ← Program.panel self4 U b1
        let i ← program.larger (word (readyOf d f)) t
        let round ← i + 1#usize
        let (a, self6) ← Program.step self5 round .Kept (head d f).ring (head d f).count U
        let (u, self7) ← Program.shown self6 (head d f).ring (head d f).count round false
        let (out, self8) ← Program.node self7 (head d f).ring (head d f).count round 0#u32 .Shown
        let (step, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Step) self8.plan.steps a
        let (slot, self9) ← Program.send { self8 with plan := { self8.plan with steps := back { step with
          mask := some mask, out := some out, «public» := some u, read := true } } } a f
        let l ← Line.plain ((head d f).ring, (head d f).count) f (some out, none) slot rule.KEPT_ROWS
        let v1 ← alloc.vec.Vec.push self9.plan.lines l
        ok ((out, u), { self9 with plan := { self9.plan with lines := v1 } })) =
      ok (tailOf s f mask (need d (((wire d mask).ring = .Bit ∧ (wire d mask).count = s.count) ∧
        Panel d U (f.products.val ≠ [] ∨ f.star.isSome) ∧ (s.packed.isSome ∨ s.slot.val = 0) ∧ (wire d mask).slot = s.slot))) := by
  intro s
  obtain ⟨l0, l1, l2, l3, -⟩ := Sound.lens h
  have hr := (hf.headFacts h).1
  have w1 := word_val (show d.plan.steps.val.length < 2 ^ 32 by omega)
  have t1 : d.plan.steps.val.length + 1 < 2 ^ 32 := by omega
  have n1 : d.plan.nodes.val.length + 1 < 2 ^ 32 := by omega
  simp only [bits_eq mask hm, bind_tc_ok, Forms.multiplies_eq, fun p => panel_eq (c := need d p) h.terms, need_need, larger_eq,
    Forms.round_eq h hf t (by omega), fun p => step_eq' (c := need d p) t1 h.kind.2, unc]
  refine Forms.bind_eq (shown_eq' (by show d.plan.publics.val.length + 1 < _; omega) ..) ?_
  refine Forms.bind_eq (node_eq' (by exact h.modes.1) hr (by exact n1) ..) ?_
  simp only [unc, newNode_eq, addNode_steps, addShown_steps, addStep_steps, addStep_fst, need_plan, idxMut_last _ _ t1, bind_tc_ok]
  refine Forms.bind_eq (send_under h hf (s := { bare s.round .Kept s.ring s.count U with
    mask := some mask, out := some (word d.plan.nodes.val.length), «public» := some (word d.plan.publics.val.length), read := true })
    hm (by exact rfl) (by exact rfl) (by exact h.modes.1) (by exact rfl) (by exact rfl) (by exact rfl) (by exact h.kind.1) hr rfl rfl rfl) ?_
  simp only [unc, plain_eq, bind_tc_ok, need_plan, addNode_lines, addShown_lines, addStep_lines, Forms.kept_rule,
    push_eq _ _ (show d.plan.lines.val.length + 1 < _ by omega)]
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
  simp only [s, tailOf, newNode_eq, addLine_refused, Build.need_refused, addStep_refused, addNode_refused, addShown_refused, sends, bare, sent', need_plan,
    decide_eq_true_eq, addNode_parties, addShown_parties, show ∀ p q, Panel (need d p) U q = Panel d U q from fun _ _ => rfl]
  tauto
theorem keepUnder_tail (c : Program) (f : Form) (U : U32) (t : Usize) (w : Wire) : keepUnder f U t w c =
    tailOf (sends c .Kept f U t) f (word c.plan.nodes.val.length) (low w (need c (Sendable c .Kept f U t ∧ (sends c .Kept f U t).ring = .Bit ∧
      (wire c w).count = (sends c .Kept f U t).count ∧ c.slot = (sends c .Kept f U t).slot ∧
      ∃ r i b, (wire c w).op = .Drawn r i ∧ (region c.plan r.val).unit = .Number b))).2 := by
  unfold keepUnder tailOf
  generalize sends c .Kept f U t = s
  rfl
theorem low_need (c : Program) (p : Prop) (w : Wire) : (low w (need c p)).2 = need (low w c).2 p := by
  refine ext'' rfl rfl rfl rfl rfl rfl ?_
  simp only [low, newNode_eq, Build.need_refused, addNode_refused, need_wire, need_here]
  tauto
theorem numbered_eq (h : Sound c n) {w : Usize} (hw : w.val < c.plan.nodes.val.length) : (match (wire c w).op with
    | .Drawn region _ => do
      let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Region) c.plan.regions region
      match r.unit with
      | .Word => ok false | .String => ok false | .Number _ => ok true | .Up => ok false | .Prime => ok false | .Down => ok false
      | .Small => ok false | .Short => ok false | .Large => ok false
    | .Second _ _ => ok false | .Low _ => ok false | .Sum _ _ => ok false | .Given => ok false | .OfSet _ => ok false | .Shown => ok false
    | .Xor _ _ => ok false | .Not _ => ok false | .And _ _ => ok false | .Flip _ _ => ok false | .Concat _ => ok false
    | .Pick _ _ => ok false | .Zero => ok false) =
    ok (decide (∃ r i b, (wire c w).op = .Drawn r i ∧ (region c.plan r.val).unit = .Number b)) := by
  have o := (h.wire hw).2.2.2.2
  change OpIn c (wire c w).op at o
  generalize (wire c w).op = op at *
  cases op <;> try (simp; done)
  simp only [idx _ _ o, bind_tc_ok, Op.Drawn.injEq, and_assoc, exists_and_left, exists_eq_left', region]
  split <;> rename_i e <;> simp only [e] <;> simp
/-- What the steps after low read of the program with the mask. -/
theorem low_facts (h : Sound c n) {f : Form} (hf : Lies c f) (U : U32) (t : Usize) {w : Usize} (hw : w.val < c.plan.nodes.val.length) :
    let d := (low w c).2
    Lies d f ∧ head d f = head c f ∧ readyOf d f = readyOf c f ∧ sends d .Kept f U t = sends c .Kept f U t ∧ wire d w = wire c w ∧
    wire d (word c.plan.nodes.val.length) = ⟨.Bit, (wire c w).count, (wire c w).ready, 0#u32, false, c.slot, false, .Low w⟩ ∧
    (∀ q, Panel d U q = Panel c U q) ∧ d.plan.regions = c.plan.regions ∧ d.plan.nodes.val.length = c.plan.nodes.val.length + 1 := by
  intro d
  have nd : d.plan.nodes.val =
    c.plan.nodes.val ++ [⟨.Bit, (wire c w).count, (wire c w).ready, 0#u32, false, slotOf c .Bit, false, .Low w⟩] := h.snoc_nodes _
  have pre {v : ℕ} (hv : v < c.plan.nodes.val.length) : node d.plan v = node c.plan v := by rw [node, nd, getElem!_snoc_lt _ hv]; rfl
  have rd : readyOf d f = readyOf c f := congrArg most (List.map_congr_left fun v hv => by rw [pre (hf.2.1 v hv)])
  have hd := hf.grow _ nd
  exact ⟨hd.1, hd.2, rd, by simp only [sends, rd, hd.2]; rfl, pre hw, (wire_last h rfl).trans (by rw [slotOf_bit]; rfl), fun _ => rfl, rfl,
    by simp [nd]⟩
theorem keepUnder_eq (W : Words64) {f U t w} (h : Can c (.keepUnder f U t w)) : Program.keep_under c f U t w = ok (keepUnder f U t w c) := by
  obtain ⟨n, hb, ⟨hx, hw⟩, hc⟩ := h
  simp only [Call.cost, Nat.add_assoc] at hc
  obtain ⟨hf, hc⟩ := cost_lies hx hc
  have h := hb
  have hw := hw.1
  have sd : Sound (low w c).2 (n + 1) := h.low (by omega) hw le_rfl
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := low_facts h hf U t hw
  unfold Program.keep_under
  rw [keepUnder_tail, shape_eq W h hf, bind_tc_ok, unc, low_eq (h.need _) hw, bind_tc_ok, unc, unc, unc, low_need, low_need,
    show (low w (need c (Shaped c f ∧ Starred c f))).1 = word c.plan.nodes.val.length from rfl]
  generalize (low w c).2 = d at *
  have key (q : Prop) := under_tail (sd.need q) (f := f) x1 U t (word c.plan.nodes.val.length) (by rw [need_plan, x9, h.word_nodes]; simp) (by omega)
  simp only [show ∀ q, head (need d q) f = head c f from fun _ => x2, show ∀ q, readyOf (need d q) f = readyOf c f from fun _ => x3,
    show ∀ q, sends (need d q) .Kept f U t = sends c .Kept f U t from fun _ => x4, need_wire, x6, need_need,
    show ∀ p q, Panel (need d p) U q = Panel c U q from fun _ => x7] at key
  rw [nodeAt _ w (by rw [need_plan]; omega), bind_tc_ok, need_wire, x5, need_plan, x8]
  refine Forms.bind_eq (numbered_eq h hw) ?_
  rw [ringEq_eq, bind_tc_ok]
  have : (sends c .Kept f U t).ring = (head c f).ring ∧ (sends c .Kept f U t).slot = (head c f).slot := ⟨rfl, rfl⟩
  split <;> rw [need_eq, bind_tc_ok, need_need] <;> refine (key _).trans (congrArg ok (congrArg _ (need_congr _ ?_))) <;>
    simp only [Sendable, this.1, this.2, decide_eq_true_eq, true_and, Bool.false_eq_true] at * <;> tauto

end Refine.SeedEngine.Batch.Build.Code
