import Refine.SeedEngine.Proof.Full.Calls
import Refine.SeedEngine.Proof.Full.Runs.Early
import Refine.SeedEngineFirm.Proof.Builder.Starts
/-! # The calls that add places to firm programs -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set ruled vec snoc Makes most card need wire head told bare one addNode addShown addStep addLine Panel Starred Binary upto
  word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq last_eq len_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq need_eq need_true need_need
  need_congr ext' ext'' nodeAt idxMut_last mem_at Forms.bind_eq)
open Full (Mode Firm FormRing WireRing room lone)
variable {c d : Program} {n m : ℕ}

open Full.Code (Exists narrowed placeOf)
open Build.Code (count_at shown_eq' bits_eq panel_eq plain_eq)

theorem spanned_eq (e : c.plan.firm.isSome) {α : Type} (s : Usize) (x : Makes α) : spanned s x c = Full.Code.spanned s x c := by
  obtain ⟨F, e⟩ := Option.isSome_iff_exists.1 e
  have : Spans c s ↔ Full.Code.Spans c s := by simp [Spans, Full.Code.SpansIn, span, e]
  unfold spanned Full.Code.spanned narrowed
  rw [decide_eq_decide.2 this]
theorem starred_eq (e : c.plan.firm.isSome) {α : Type} (f : Form) (U : U32) (after : Usize) (x : Usize → Makes α) :
    starred f U after x c = Full.Code.starred f U after x c := spanned_eq (c := need c _) e ..
theorem low_need (c : Program) (p : Prop) (w : Wire) : (Build.low w (need c p)).2 = need (Build.low w c).2 p := by
  refine ext'' rfl rfl rfl rfl rfl rfl ?_
  simp only [Build.low, Build.newNode_eq, Build.need_refused, Build.addNode_refused, Build.Code.need_wire, Build.Code.need_here]
  tauto
/-- The wire, the place with its reply, and the line of a place under the mask a. -/
def underAs (s : Step) (f : Form) (a : Wire) (d : Program) : (Wire × Public) × Program :=
  let o := addNode ⟨s.ring, s.count, s.round, 0#u32, false, d.slot, false, .Shown⟩ d
  let p := told { s with mask := some a, out := some o.1, read := true } o.2
  ((o.1, p.1.2), addLine s.ring s.count f (some o.1) none (some s.slot) 0 p.2)
theorem under_order (d : Program) (s : Step) (x : Node) (a o : Wire) :
    ({ (addNode x (addShown s.ring s.count s.round false (addStep s d).2).2).2 with plan.steps := snoc d.plan.steps { s with
      mask := some a, out := some o, «public» := some (word d.plan.publics.val.length), read := true } } : Program) =
    (told { s with mask := some a, out := some o, read := true } (addNode x d).2).2 := by
  refine ext'' rfl rfl rfl rfl rfl rfl ?_
  simp only [Build.addNode_refused, Build.addShown_refused, Build.addStep_refused, Build.told_refused, Build.addNode_parties]
  tauto

variable [M : Mode]
theorem firm_some (h : Firm c n) (hm : M.firm = true) : c.plan.firm.isSome := h.mode.trans hm
theorem firm_follows (h : Firm c n) (hm : M.firm = true) : c.follows = true :=
  let ⟨F, e⟩ := Option.isSome_iff_exists.1 (firm_some h hm); (h.extra F e).modes.1
theorem slotOf_eq (h : Firm c n) (hm : M.firm = true) (ring : Ring) : Full.slotOf c ring = c.slot := by simp [Full.slotOf, firm_follows h hm]
theorem open_eq (W : Words64) (hm : M.firm = true) (h : Firm c n) {f : Form} (hf : Exists c f) (hr : FormRing (head c f).ring) (U : U32)
    (t : Usize) (hc : t.val + 1 < 2 ^ 32) : Program.open c f U t = ok («open» f U t c) := by
  unfold Program.open
  simp only [Build.Code.Forms.ruled_eq rule_open_rows, bind_tc_ok, Full.Code.opened_any W h hf hr U t 1 hc, unc, «open»,
    starred_eq (firm_some h hm)]
  rfl
theorem send_under (h : Firm d n) {f : Form} (hf : Exists d f) (s : Step) (x : Node) (hr : FormRing s.ring) (hk : s.packed = none)
    (hd : s.dot = none) {a : Wire} (ha : a.val < d.plan.nodes.val.length) (em : s.mask = some a) :
    Program.send (told s (addNode x d).2).2 (word d.plan.steps.val.length) f = ok (some (head d f).slot,
      need (told (Full.sent (narrowed d (head d f).slot) s f (head d f).slot) (addNode x d).2).2
        (Full.Lies d (Full.sent (narrowed d (head d f).slot) s f (head d f).slot) ∧ (wire d a).slot = (head d f).slot)) := by
  obtain ⟨l0, l1, -⟩ := h.lens
  have en : (told s (addNode x d).2).2.plan.nodes.val = d.plan.nodes.val ++ [x] := snoc_val (v := d.plan.nodes) x (by omega)
  obtain ⟨hf', eh⟩ := Build.Code.Lies.grow hf _ en
  have ew : wire (told s (addNode x d).2).2 a = wire d a := by rw [wire, node, en, Build.getElem!_snoc_lt _ ha]; rfl
  rw [Full.Code.send_last d.plan.steps _ (Build.told_steps (addNode x d).2 s) (by omega) (head d f).slot
    (by unfold Full.Code.Placed; rw [show _ = none from hd]; exact ⟨hf', congrArg Node.slot eh.symm⟩) (by exact hr) (by exact hk)
    (fun b hb => by rw [show _ = some a from em] at hb; cases hb; rw [en]; simp; omega),
    Full.Code.sent_congr (c := d) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  generalize narrowed d _ = e
  refine congrArg (fun y => ok (_, y)) (ext'' rfl rfl rfl rfl rfl rfl ?_)
  simp only [Build.need_refused, em, Option.mem_def, Option.some.injEq, forall_eq', ew]
  rfl
/-- The steps after the test of the source, where d is the program with the mask a. -/
theorem under_tail (hm : M.firm = true) (h : Firm d n) {f : Form} (hf : Exists d f) (hr : FormRing (head d f).ring) (U : U32) (t a : Usize)
    (ha : a.val < d.plan.nodes.val.length) (hc : t.val + 1 < 2 ^ 32) : let s := placeOf d .Kept f U t
    (do let self4 ← Program.bits d a (head d f).count
        let b1 ← Form.multiplies f
        let self5 ← Program.panel self4 U b1
        let i ← program.larger (word (Build.readyOf d f)) t
        let round ← i + 1#usize
        let (p, self6) ← Program.step self5 round .Kept (head d f).ring (head d f).count U
        let (u, self7) ← Program.shown self6 (head d f).ring (head d f).count round false
        let (out, self8) ← Program.node self7 (head d f).ring (head d f).count round 0#u32 .Shown
        let (step, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Step) self8.plan.steps p
        let (slot, self9) ← Program.send { self8 with plan := { self8.plan with steps := back { step with
          mask := some a, out := some out, «public» := some u, read := true } } } p f
        let l ← Line.plain ((head d f).ring, (head d f).count) f (some out, none) slot rule.KEPT_ROWS
        let v1 ← alloc.vec.Vec.push self9.plan.lines l
        ok ((out, u), { self9 with plan := { self9.plan with lines := v1 } })) =
      ok (underAs s f a (need d (((wire d a).ring = .Bit ∧ (wire d a).count = s.count) ∧
        Panel d U (f.products.val ≠ [] ∨ f.star.isSome) ∧ Full.Lies d s ∧ (wire d a).slot = s.slot))) := by
  intro s
  have hs := h.small
  obtain ⟨l0, l1, l2, l3, -⟩ := h.lens
  have t1 : d.plan.steps.val.length + 1 < 2 ^ 32 := by omega
  have hy := Full.Code.reads_le h hf.2.1
  simp only [bits_eq a ha, bind_tc_ok, Build.Code.Forms.multiplies_eq, fun p => panel_eq (c := need d p) h.terms, need_need, larger_eq,
    Full.Code.round_eq (show Build.readyOf d f + 1 < _ by omega) t hc, fun p => Full.Code.step_eq' (c := need d p) t1 h.forced, unc]
  refine Forms.bind_eq (shown_eq' (by show d.plan.publics.val.length + 1 < _; omega) ..) ?_
  refine Forms.bind_eq (Full.Code.node_eq hr.wire (by show d.plan.nodes.val.length + 1 < _; omega) ..) ?_
  rw [show ∀ e : Program, e.follows = true → ∀ r, Full.slotOf e r = e.slot from fun e y r => by simp [Full.slotOf, y]]
  swap
  · exact (firm_follows h hm :)
  simp only [unc, Build.addNode_steps, Build.addStep_steps, Build.addStep_fst, Build.need_plan, idxMut_last _ _ t1, bind_tc_ok]
  generalize hq : (((wire d a).ring = .Bit ∧ (wire d a).count = (head d f).count) ∧ Panel (need d _) U _) = q
  refine Forms.bind_eq ((congrArg (Program.send · _ f) (under_order (need d q) (bare s.round .Kept s.ring s.count U)
    ⟨s.ring, s.count, s.round, 0#u32, false, d.slot, false, .Shown⟩ a (word d.plan.nodes.val.length))).trans
    (send_under (h.need q) (f := f) hf _ _ hr rfl rfl ha rfl)) ?_
  have e1 : Full.sent (narrowed (need d q) (head (need d q) f).slot) { bare s.round .Kept s.ring s.count U with
      mask := some a, out := some (word d.plan.nodes.val.length), read := true } f (head (need d q) f).slot =
    { s with mask := some a, out := some (word d.plan.nodes.val.length), read := true } := rfl
  have e2 : (head d f).ring = s.ring ∧ (head d f).count = s.count ∧ (head (need d q) f).slot = s.slot := ⟨rfl, rfl, rfl⟩
  simp only [unc, plain_eq, bind_tc_ok, Build.need_plan, Build.told_lines, Build.addNode_lines, Build.Code.Forms.kept_rule,
    push_eq _ _ (show d.plan.lines.val.length + 1 < _ by omega), e1, underAs]
  simp only [e2] at hq ⊢
  clear_value s
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
  simp only [Build.addLine_refused, Build.need_refused, Build.told_refused, Build.addNode_refused, ← hq, decide_eq_true_eq]
  show (((_ ∧ _ ∧ Panel d U _) ∧ _) ∧ _) ∧ Full.Lies d s ∧ (wire d a).slot = s.slot ↔ _
  tauto
theorem numbered_eq (h : Firm c n) {w : Usize} (hw : w.val < c.plan.nodes.val.length) : (match (wire c w).op with
    | .Drawn region _ => do
      let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Region) c.plan.regions region
      match r.unit with
      | .Word => ok false | .String => ok false | .Number _ => ok true | .Up => ok false | .Prime => ok false | .Down => ok false
      | .Small => ok false | .Short => ok false | .Large => ok false
    | .Second _ _ => ok false | .Low _ => ok false | .Sum _ _ => ok false | .Given => ok false | .OfSet _ => ok false | .Shown => ok false
    | .Xor _ _ => ok false | .Not _ => ok false | .And _ _ => ok false | .Flip _ _ => ok false | .Concat _ => ok false
    | .Pick _ _ => ok false | .Zero => ok false) =
    ok (decide (∃ r i b, (wire c w).op = .Drawn r i ∧ (region c.plan r.val).unit = .Number b)) := by
  have o : ∀ a b, (wire c w).op = .Drawn a b → a.val < c.plan.regions.val.length := fun a b e => ((h.wire hw).2.2.2.2.1 a b (.inr e)).2
  generalize (wire c w).op = op at *
  cases op <;> try (simp; done)
  simp only [idx _ _ (o _ _ rfl), bind_tc_ok, Op.Drawn.injEq, and_assoc, exists_and_left, exists_eq_left', region]
  split <;> rename_i e <;> simp only [e] <;> simp
theorem keepUnder_eq (W : Words64) (hm : M.firm = true) (h : Firm c n) {f : Form} (hf : Exists c f) (hr : FormRing (head c f).ring) (U : U32)
    (t w : Usize) (hw : w.val < c.plan.nodes.val.length) (hc : t.val + 1 < 2 ^ 32 ∧ n < 2 ^ 31) :
    Program.keep_under c f U t w = ok (keepUnder f U t w c) := by
  have l0 := h.lens.1
  have y := h.wire hw
  have sd : Firm (Build.low w c).2 (n + 1) := (h.need _).addNode (by omega) le_rfl
    ⟨Full.Served.wire (.inl (.inl rfl)), y.2.1.trans (by omega), y.2.2.1.trans (by omega), by simpa using h.slot, nofun, fun a e => by
      cases e; exact ⟨hm, hw⟩⟩
  have nd : (Build.low w c).2.plan.nodes.val =
    c.plan.nodes.val ++ [⟨.Bit, (wire c w).count, (wire c w).ready, 0#u32, false, Build.slotOf c .Bit, false, .Low w⟩] :=
    snoc_val (v := c.plan.nodes) _ (by omega)
  have pre {v : ℕ} (hv : v < c.plan.nodes.val.length) : node (Build.low w c).2.plan v = node c.plan v := by
    rw [node, nd, Build.getElem!_snoc_lt _ hv]; rfl
  have x3 : Build.readyOf (Build.low w c).2 f = Build.readyOf c f := congrArg most (List.map_congr_left fun v hv => by rw [pre (hf.2.1 v hv)])
  obtain ⟨x1, x2⟩ := Build.Code.Lies.grow hf _ nd
  have x4 : placeOf (Build.low w c).2 .Kept f U t = placeOf c .Kept f U t := by simp only [placeOf, x2, x3]; rfl
  have x5 : wire (Build.low w c).2 w = wire c w := pre hw
  have w0 : (word c.plan.nodes.val.length).val = c.plan.nodes.val.length := word_val (by omega)
  have x6 : wire (Build.low w c).2 (word c.plan.nodes.val.length) =
      ⟨.Bit, (wire c w).count, (wire c w).ready, 0#u32, false, c.slot, false, .Low w⟩ := by
    rw [wire, node, nd, w0, Build.getElem!_snoc, Build.slotOf_bit]
  have e0 : keepUnder f U t w c = underAs (placeOf c .Kept f U t) f (word c.plan.nodes.val.length) (need (Build.low w c).2
      ((Starred c f ∧ (f.star.isSome → Panel c U True)) ∧ Full.Shaped c f ∧ Panel c U (f.products.val ≠ []) ∧ Full.Lies c (placeOf c .Kept f U t) ∧
        (placeOf c .Kept f U t).ring = .Bit ∧ c.slot = (placeOf c .Kept f U t).slot ∧ (wire c w).count = (placeOf c .Kept f U t).count ∧
        ∃ r i b, (wire c w).op = .Drawn r i ∧ (region c.plan r.val).unit = .Number b)) := by
    rw [keepUnder, starred_eq (firm_some h hm), ← low_need, ← need_need]
    unfold Full.Code.starred Full.Code.spanned underAs
    dsimp only
    rw [Full.Code.sends_starred h hf .Kept U (by omega)]
    generalize placeOf c .Kept f U t = s
    rfl
  unfold Program.keep_under
  rw [e0, Full.Code.shape_eq W h hf, bind_tc_ok, unc, Full.Code.low_eq (h.need _) hw, bind_tc_ok, unc, unc, unc, low_need,
    show (Build.low w (need c (Full.Shaped c f ∧ Starred c f))).1 = word c.plan.nodes.val.length from rfl]
  have x7 : ∀ q, Panel (Build.low w c).2 U q = Panel c U q := fun _ => rfl
  have x8 : (Build.low w c).2.plan.regions = c.plan.regions := rfl
  have x9 : ∀ s, Full.Lies (Build.low w c).2 s = Full.Lies c s := fun _ => rfl
  have lt : (word c.plan.nodes.val.length).val < (Build.low w c).2.plan.nodes.val.length := by rw [nd, w0]; simp
  generalize (Build.low w c).2 = d at *
  have key (q : Prop) := under_tail hm (sd.need q) (f := f) x1 (x2 ▸ hr) U t (word c.plan.nodes.val.length) lt hc.1
  simp only [show ∀ q, head (need d q) f = head c f from fun _ => x2, show ∀ q, Build.readyOf (need d q) f = Build.readyOf c f from fun _ => x3,
    show ∀ q, placeOf (need d q) .Kept f U t = placeOf c .Kept f U t from fun _ => x4, Build.Code.need_wire, x6, need_need,
    show ∀ p q, Panel (need d p) U q = Panel c U q from fun _ => x7, show ∀ p s, Full.Lies (need d p) s = Full.Lies c s from fun _ => x9] at key
  rw [nodeAt _ w (by rw [Build.need_plan]; omega), bind_tc_ok, Build.Code.need_wire, x5, Build.need_plan, x8]
  refine Forms.bind_eq (numbered_eq h hw) ?_
  rw [ringEq_eq, bind_tc_ok]
  have : (placeOf c .Kept f U t).ring = (head c f).ring := rfl
  split <;> rw [need_eq, bind_tc_ok, need_need] <;> refine (key _).trans (congrArg ok (congrArg _ (need_congr _ ?_))) <;>
    simp only [this, decide_eq_true_eq, true_and, Bool.false_eq_true, Full.Code.panel_star] at * <;> tauto
theorem late_eq (W : Words64) (hm : M.firm = true) (h : Firm c n) (e after : Usize) (he : e.val < c.growth.ahead.val.length)
    (hc : n + Full.dotCost c c.growth.ahead.val[e.val]!.inner + after.val < 2 ^ 31) :
    runs.Program.late c e after = ok (late e after c) := by
  rw [Full.Code.late_any W h e after he hc, firm_some h hm, late, keepDot,
    spanned_eq (by exact (firm_some h hm :))]
  rfl
theorem tag_eq (hm : M.firm = true) (h : Firm c n) (r : U64) : runs.Program.tag c r = ok (tag r c) := by
  obtain ⟨F, e⟩ := Option.isSome_iff_exists.1 (firm_some h hm)
  rw [Full.Code.tag_any h, tag, onFirm, tallies, show (Full.tag r c).plan.firm = c.plan.firm from rfl, e]
  rfl
theorem sourceIn_eq (W : Words64) (hm : M.firm = true) (h : Firm c n) (y : Family) {ring : Ring} (hr : WireRing ring) (k : Usize) (V : U32)
    (hc : n + room ring k.val < 2 ^ 32 ∧ k.val < 2 ^ 32) : firm.Program.source_in c y ring k V = ok (sourceIn y ring k V c) := by
  have s1 : c.plan.terms.slots.val < 32 := by have := h.slots_le; omega
  have e (p : Prop) (hp : p → LaneRing ring) (U : U32) := Full.Code.drawnIn_eq W (h.need p) .Source y hr k U hc fun x => .inr (by
    rcases hp ((Build.need_refused ..).1 x).2 with a | a | a <;> simp [a, Binary])
  unfold firm.Program.source_in sourceIn
  rw [Build.Code.shr_eq _ _ s1, bind_tc_ok]
  refine Forms.bind_eq (a := decide (V.val < 2 ^ c.plan.terms.slots.val ∧ ¬ V.val.testBit c.slot.val)) ?_ ?_
  · simp only [Full.Code.slotOf_eq c hr, slotOf_eq h hm, bind_tc_ok, Build.Code.shr_eq _ _ h.slot, lift, Build.Code.bitAt_zero,
      Build.Code.bit_zero_iff]
    split <;> simp [*]
  dsimp only
  by_cases f : V.val < 2 ^ c.plan.terms.slots.val ∧ ¬ V.val.testBit c.slot.val
  · rw [if_pos (decide_eq_true f), if_pos f, Plans.is_firm_eq, bind_tc_ok, if_pos (firm_some h hm), ← e _ And.right]
    cases ring <;> simp only [need_eq, bind_tc_ok] <;> exact congrArg (Program.drawn_in · _ _ _ _ _) (need_congr _ (by simp [f, LaneRing]))
  · rw [if_neg (by simpa using f), if_neg f, ← e _ And.right, need_eq, bind_tc_ok]
    exact congrArg (Program.drawn_in · _ _ _ _ _) (need_congr _ (iff_of_false nofun fun x => f x.1))
theorem tieSum_eq (hm : M.firm = true) (h : Firm c n) {a p μ : Usize} (ha : a.val < c.plan.nodes.val.length) (hp : p.val < c.plan.steps.val.length)
    (hμ : μ.val < c.plan.nodes.val.length) : firm.Program.tie_sum c a p μ = ok (tieSum a p μ c) := by
  obtain ⟨F, e⟩ := Option.isSome_iff_exists.1 (firm_some h hm)
  have l := (h.extra F e).lengths.2.2.1
  have hs := h.small
  have sum (x : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq x .Sum = ok (decide (x = .Sum)) := by
    cases x <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, Kind.read_discriminant]
  unfold firm.Program.tie_sum tieSum
  simp only [idx _ p hp, nodeAt c a ha, nodeAt c μ hμ, bind_tc_ok]
  refine Forms.bind_eq (a := decide ((wire c a).op = .Given)) (by cases (wire c a).op <;> simp) ?_
  refine Forms.bind_eq (a := decide (∃ G i, (wire c μ).op = .Drawn G i)) (by cases (wire c μ).op <;> simp) ?_
  simp only [sum, ringEq_eq, need_eq, bind_tc_ok, fun q => Full.Code.tie_eq (h.need q) (w := a) ha, unc,
    fun q => Local.extra_eq (c := (Build.tie a (need c q)).2) e, push_eq F.summed _ (by omega)]
  rw [need_congr c (q := (step c.plan p.val).kind = .Sum ∧ (wire c a).op = .Given ∧ (∃ G i, (wire c μ).op = .Drawn G i) ∧
    (wire c μ).ring = .Residue ∧ (wire c a).count = (step c.plan p.val).count ∧ (wire c μ).count = (step c.plan p.val).count ∧
    (wire c μ).slot.val = 0 ∧ (step c.plan p.val).round.val ≤ (wire c a).ready.val) (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, ge_iff_le, UScalar.le_equiv, UScalar.eq_equiv (x := (wire c μ).slot)]; rfl)]
  exact congrArg (fun x => ok (_, x)) (Local.onFirm_congr (F := F) (by exact e) rfl)
theorem bare_eq (W : Words64) (hm : M.firm = true) (h : Firm c n) {w : Usize} (hw : w.val < c.plan.nodes.val.length)
    (hr : FormRing (wire c w).ring) (U : U32) (t : Usize) (hc : t.val + 1 < 2 ^ 32) : firm.Program.bare c w U t = ok (bareOpen w U t c) := by
  obtain ⟨F, e⟩ := Option.isSome_iff_exists.1 (firm_some h hm)
  have l := (h.extra F e).lengths.2.1
  have hs := h.small
  have fw : formWires (lone (some w)) = [w.val] := by simp [formWires, lone]
  have key (p : Prop) (hp : p ↔ c.plan.run ∧ (wire c w).ring = .Residue) : (do
      let f ← Form.impl.linear w
      let i ← rule.OPEN_ROWS
      let ((place, u), self2) ← Program.opened { need c p with packs := false } f U t i
      let (f1, back) ← firm.Program.extra { self2 with packs := c.packs }
      let v ← alloc.vec.Vec.push f1.bare place
      ok (u, back { f1 with bare := v })) = ok (bareOpen w U t c) := by
    have h' : Firm { need c p with packs := false } n := { h.need p with extra := fun F e => { h.extra F e with } }
    have o := Full.Code.opened_eq W h' (f := lone (some w)) ⟨by simp [fw], by rw [Build.reads_none rfl, fw]; simpa using hw, by simp [lone]⟩
      (by rw [head, fw]; exact hr) rfl (.inr nofun) U t 1 hc
    rw [Full.Code.loneForm_eq, bind_tc_ok, Build.Code.Forms.ruled_eq rule_open_rows, bind_tc_ok, o, bareOpen, ← propext hp]
    have e' : (Full.opened (lone (some w)) U t 1 { need c p with packs := false }).2.plan.firm = some F := e
    generalize Full.opened (lone (some w)) U t 1 { need c p with packs := false } = a at e'
    simp only [bind_tc_ok, unc, Local.extra_eq (c := { a.2 with packs := c.packs }) e', push_eq F.bare _ (by omega)]
    exact congrArg (fun x => ok (_, x)) (Local.onFirm_congr (F := F) (by exact e') rfl)
  unfold firm.Program.bare
  split
  · simp only [nodeAt c w hw, ringEq_eq, need_eq, bind_tc_ok]
    exact key _ (by simp [*])
  · simp only [need_eq, bind_tc_ok]
    exact key _ (by simp [*])

end Refine.SeedEngineFirm.Builder.Code
