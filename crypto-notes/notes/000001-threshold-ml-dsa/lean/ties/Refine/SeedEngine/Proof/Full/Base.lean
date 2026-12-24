import Refine.SeedEngine.Proof.Full.Inv
import Refine.SeedEngine.Proof.Program.Drawn
/-! # The small calls of the builder in all modes -/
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

/-- A loop on a range whose state before turn k is f k. -/
theorem range_eq {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (f : ℕ → σ) (out : β) (a b : Usize) (s : σ)
    (hab : a.val ≤ b.val) (h0 : s = f a.val)
    (hs : ∀ (i : Usize) it it', a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      body (it, f i.val) = ok (.cont (it', f (i.val + 1))))
    (hd : ∀ it it', nextOf it = ok (none, it') → body (it, f b.val) = ok (.done out)) : loop body (⟨a, b⟩, s) = ok out := by
  refine eq_ok (index_loop body (fun k x => a.val ≤ k ∧ x = f k) _ a b s hab ⟨le_rfl, h0⟩ ?_ ?_)
  · rintro i it it' _ hi e ⟨h, rfl⟩
    exact of_eq (hs i it it' h hi e) ⟨_, rfl, by omega, rfl⟩
  · rintro it it' _ e ⟨-, rfl⟩
    exact of_eq (hd it it' e) ⟨_, rfl, rfl⟩
theorem members_eq (U : U32) : program.members U = ok (vec ((listed U.val).map word)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (members_spec U)
  rw [e]
  refine congrArg ok (Build.vec_eq ?_)
  rw [← h]; simp [nats, List.map_map, Function.comp_def]
theorem listed_le (U : ℕ) : (listed U).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
@[simp] theorem need_slotOf (c : Program) (p : Prop) (r : Ring) : slotOf (need c p) r = slotOf c r := rfl
@[simp] theorem need_here (c : Program) (p : Prop) (w : Wire) : Here (need c p) w ↔ Here c w := Iff.rfl
@[simp] theorem slotOf_bit (c : Program) : slotOf c .Bit = c.slot := by simp [slotOf]
@[simp] theorem slotOf_short (c : Program) : slotOf c .Short = c.slot := by simp [slotOf]
@[simp] theorem slotOf_k (c : Program) : slotOf c .K = c.slot := by simp [slotOf]
variable [M : Mode]
theorem wide_ok {ring : Ring} (hr : WireRing ring) : Served ring ∨ Build.RingOk ring ∧ ∃ k, ring = .Z k ∨ ring = .L k := by
  rcases hr with (hr | ⟨-, k, e, a⟩) | ⟨-, k, e, a⟩
  exacts [.inl hr, .inr ⟨.inr (.inl ⟨k, .inl e, a⟩), k, .inl e⟩, .inr ⟨.inr (.inl ⟨k, .inr e, a⟩), k, .inr e⟩]
theorem slotOf_eq (c : Program) {ring : Ring} (hr : WireRing ring) : Program.slot_of c ring = ok (slotOf c ring) := by
  unfold Program.slot_of slotOf
  rcases wide_ok hr with ((rfl | rfl | rfl | rfl) | rfl | rfl) | ⟨-, k, rfl | rfl⟩ <;> cases c.follows <;> simp
theorem served_eq {ring : Ring} (hr : WireRing ring) : program.served ring = ok true := by
  rcases wide_ok hr with hr | ⟨hr, -⟩
  · unfold program.served; rcases hr with (rfl | rfl | rfl | rfl) | rfl | rfl <;> simp
  · exact Build.Code.served_eq hr
theorem checks_eq {ring : Ring} (hr : FormRing ring) : program.checks ring = ok false := by
  unfold program.checks; rcases hr with ((rfl | rfl | rfl | rfl) | rfl | rfl) | ⟨-, k, rfl, -⟩ <;> simp
theorem whole_eq {ring : Ring} (hr : FormRing ring) : program.Ring.whole ring = ok (decide (Whole ring)) := by
  unfold program.Ring.whole Whole; rcases hr with ((rfl | rfl | rfl | rfl) | rfl | rfl) | ⟨-, k, rfl, -⟩ <;> simp
theorem node_eq {ring : Ring} (hr : WireRing ring) (hl : c.plan.nodes.val.length + 1 < 2 ^ 32) (count ready : Usize) (known : U32) (op : Op) :
    Program.node c ring count ready known op = ok (addNode ⟨ring, count, ready, known, false, slotOf c ring, false, op⟩ c) := by
  unfold Program.node
  simp only [served_eq hr, need_eq, bind_tc_ok, slotOf_eq (need c _) hr, Build.need_plan, push_eq _ _ hl, last_eq _ _ hl, need_slotOf]
  refine congrArg ok (Prod.ext rfl (ext' rfl rfl rfl rfl rfl rfl ?_))
  simp [addNode]
theorem here_eq (w : Usize) (hw : w.val < c.plan.nodes.val.length) (hr : WireRing (wire c w).ring) :
    Program.here c w = ok (need c (Here c w)) := by
  unfold Program.here
  simp only [nodeAt c w hw, bind_tc_ok, slotOf_eq c hr, need_eq]
  exact congrArg ok (need_congr _ (by simp [Here]))
theorem pieces_eq (W : Words64) {ring : Ring} (hr : WireRing ring) (count : Usize) (h : count.val < 2 ^ 32) :
    program.pieces ring count = ok (unitOf ring, word (room ring count.val)) := by
  rcases wide_ok hr with (hr | rfl | rfl) | ⟨hr, k, e⟩
  rotate_right
  · rw [Build.Code.pieces_eq W hr count h]
    rcases e with rfl | rfl <;> simp [unitOf, room]
  · rw [Build.Code.pieces_eq W (.inl hr) count h]
    rcases hr with rfl | rfl | rfl | rfl <;> simp [unitOf, room, Build.unitOf]
  · unfold program.pieces; simp [unitOf, room, Build.room]
  · unfold program.pieces; simp only []; rw [mul_wide W _ _ (by simp; omega)]; simp [unitOf, room]
theorem _root_.Refine.SeedEngine.Batch.Full.Firm.lens (h : Firm c n) : c.plan.nodes.val.length + 99 < 2 ^ 32 ∧
    c.plan.steps.val.length + 99 < 2 ^ 32 ∧ c.plan.publics.val.length + 99 < 2 ^ 32 ∧ c.plan.lines.val.length + 99 < 2 ^ 32 ∧
    c.plan.regions.val.length + 99 < 2 ^ 32 ∧ c.plan.ties.val.length + 99 < 2 ^ 32 ∧ c.plan.numbers.val.length + 99 < 2 ^ 32 ∧
    c.plan.factors.val.length + 99 < 2 ^ 32 ∧ c.plan.folds.val.length + 99 < 2 ^ 32 ∧ c.plan.checks.val.length + 99 < 2 ^ 32 ∧
    c.growth.ahead.val.length + 99 < 2 ^ 32 := by
  have := h.small; have := h.lengths; have := h.steps_le; have := h.lines_le; have := h.regions_le; have := h.numbers_le; omega
omit M in
theorem step_eq' (hl : c.plan.steps.val.length + 1 < 2 ^ 32) (hs : ∀ S ∈ c.plan.seals, S.forced.val.length ≤ c.plan.steps.val.length)
    (round : Usize) (kind : Kind) (ring : Ring) (count : Usize) (U : U32) :
    Program.step c round kind ring count U = ok (addStep (bare round kind ring count U) c) := by
  have e (d : Program) (e : d.plan = c.plan) : sealed.Program.enrol d = ok { d with plan.seals := Build.enrolled d.plan } := by
    unfold sealed.Program.enrol Build.enrolled
    cases x : d.plan.seals with
    | none => exact congrArg ok (by rw [Option.map_none, ← x])
    | some S =>
      have := hs S (e ▸ x)
      cases o : S.on
      · simp only [o, Option.map_some, Bool.false_eq_true, if_false]; rw [← x]
      · simp [o, push_eq S.forced _ (by omega), len_eq]
  unfold Program.step
  simp only [need_eq, bind_tc_ok, lift, e (need c _) rfl, Build.need_plan, push_eq _ _ hl, last_eq _ _ hl, new_eq]
  refine congrArg ok (Prod.ext rfl (ext' rfl rfl rfl rfl rfl rfl ?_))
  simp [addStep, bare, Build.Code.within_iff, and_assoc, UScalar.eq_equiv (x := U)]
theorem apart_eq (W : Words64) (h : Firm c n) (u : Use) {ring : Ring} (hr : WireRing ring) (count slot : Usize) (copy : Option Usize)
    (hc : count.val < 2 ^ 32) : Program.apart c u ring count slot copy = ok (apart u ring count slot copy c) := by
  obtain ⟨l1, -, -, -, l5, -⟩ := h.lens
  unfold Program.apart
  simp only [pieces_eq W hr count hc, bind_tc_ok, unc, push_eq _ _ (show c.plan.regions.val.length + 1 < _ by omega),
    last_eq _ _ (show c.plan.regions.val.length + 1 < _ by omega)]
  rw [node_eq hr (by simp only; omega)]
  simp only [bind_tc_ok, unc, addNode, Build.need_plan, idxMut_last _ _ (show c.plan.nodes.val.length + 1 < _ by omega)]
  exact congrArg ok (Prod.ext rfl (ext' rfl rfl rfl rfl rfl rfl Iff.rfl))
theorem given_eq (h : Firm c n) {ring : Ring} (hr : FormRing ring) (count ready : Usize) (known : U32) :
    Program.given c ring count ready known = ok (given ring count ready known c) := by
  obtain ⟨l1, -⟩ := h.lens
  unfold Program.given
  simp only [ringEq_eq, checks_eq hr, need_eq, bind_tc_ok]
  rw [node_eq hr.wire (by simp only [Build.need_plan]; omega), given,
    need_congr c (q := known.val = 0 ∨ ring = .Bit) (by simp [UScalar.eq_equiv (x := known)])]
  rfl
/-- A place, its reply, and the name of the reply in the place. -/
theorem told_code (h : Firm c n) (round : Usize) (kind : Kind) (ring : Ring) (count : Usize) (U : U32) {β : Type}
    (k : Usize → Usize → Program → Result β) :
    (do let (a, c1) ← Program.step c round kind ring count U
        let (u, c2) ← Program.shown c1 ring count round false
        let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Step) c2.plan.steps a
        k a u { c2 with plan := { c2.plan with steps := back { s with «public» := some u } } }) =
      let r := told (bare round kind ring count U) c; k r.1.1 r.1.2 r.2 := by
  obtain ⟨-, l2, l3, -⟩ := h.lens
  rw [step_eq' (by omega) h.forced, bind_tc_ok]
  simp only [unc]
  rw [shown_eq' (by simp only [Build.addStep_publics]; omega), bind_tc_ok]
  simp only [unc, Build.addShown_steps, Build.addStep_steps, Build.addStep_fst,
    idxMut_last _ _ (show c.plan.steps.val.length + 1 < _ by omega), bind_tc_ok]
  rfl

end Refine.SeedEngine.Batch.Full.Code
