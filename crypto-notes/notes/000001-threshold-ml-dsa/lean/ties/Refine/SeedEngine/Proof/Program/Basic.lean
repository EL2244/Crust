import Refine.SeedEngine.Proof.Program.Kit
import Rust.SeedEngineProgram.Funs
/-! # The small calls of the builder -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem need_eq (c : Program) (b : Bool) : Program.need c b = ok (need c (b = true)) := by
  unfold Program.need need; simp
theorem slotOf_eq (hf : c.follows = false) {ring : Ring} (hr : RingOk ring) : Program.slot_of c ring = ok (slotOf c ring) := by
  unfold Program.slot_of slotOf
  rcases hr with (rfl | rfl | rfl | rfl) | ⟨n, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl <;> simp [hf]
theorem served_eq {ring : Ring} (hr : RingOk ring) : program.served ring = ok true := by
  unfold program.served
  rcases hr with (rfl | rfl | rfl | rfl) | ⟨n, rfl | rfl, a, b⟩ | rfl | rfl | rfl | rfl <;> try (simp; done)
  obtain ⟨k, e⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1, by omega⟩
  have : ¬ 42#usize ≤ n := by simp only [UScalar.le_equiv]; simp; omega
  simp only [e, if_neg this]; simp
theorem checks_eq {ring : Ring} (hr : RingOk ring) : program.checks ring = ok (decide (Inner ring)) := by
  unfold program.checks; rcases hr with (rfl | rfl | rfl | rfl) | ⟨n, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl <;> simp [Inner]
theorem binary_eq (ring : Ring) : program.binary ring = ok (decide (Binary ring)) := by
  unfold program.binary; cases ring <;> simp [Binary]
theorem nodeAt (c : Program) (w : Usize) (hw : w.val < c.plan.nodes.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Node) c.plan.nodes w = ok (wire c w) := idx _ _ hw
theorem count_at (c : Program) (w : Usize) (hw : w.val < c.plan.nodes.val.length) : Program.count c w = ok (wire c w).count := by
  unfold Program.count; rw [nodeAt c w hw, bind_tc_ok]
theorem ready_at (c : Program) (w : Usize) (hw : w.val < c.plan.nodes.val.length) : Program.ready c w = ok (wire c w).ready := by
  unfold Program.ready Plan.ready; rw [nodeAt c w hw, bind_tc_ok]
theorem readyPublic_at (c : Program) (p : Usize) (hp : p.val < c.plan.publics.val.length) :
    Program.ready_public c p = ok (shown c.plan p.val).ready := by
  unfold Program.ready_public Plan.ready_public; rw [idx _ _ hp, bind_tc_ok]; rfl
theorem node_eq' (hf : c.follows = false) {ring : Ring} (hr : RingOk ring) (hl : c.plan.nodes.val.length + 1 < 2 ^ 32)
    (count ready : Usize) (known : U32) (op : Op) : Program.node c ring count ready known op = ok (newNode ring count ready known op c) := by
  unfold Program.node
  simp only [served_eq hr, need_eq, bind_tc_ok, slotOf_eq (c := need c _) hf hr, need_plan, push_eq _ _ hl, last_eq _ _ hl, need_slotOf]
  refine congrArg ok (Prod.ext rfl (ext' rfl rfl rfl rfl rfl rfl ?_))
  simp [newNode, addNode]
theorem here_eq (hf : c.follows = false) (w : Usize) (hw : w.val < c.plan.nodes.val.length) (hr : RingOk (wire c w).ring) :
    Program.here c w = ok (need c (Here c w)) := by
  unfold Program.here
  simp only [nodeAt c w hw, bind_tc_ok, slotOf_eq hf hr, need_eq]
  exact congrArg ok (need_congr _ (by simp [Here]))
theorem shown_eq' (hl : c.plan.publics.val.length + 1 < 2 ^ 32) (ring : Ring) (count ready : Usize) (b : Bool) :
    Program.shown c ring count ready b = ok (addShown ring count ready b c) := by
  unfold Program.shown
  simp only [bind_tc_ok, push_eq _ _ hl, last_eq _ _ hl]; rfl
theorem enrol_eq (hl : c.plan.steps.val.length + 1 < 2 ^ 32) (hs : Noted c.plan) :
    sealed.Program.enrol c = ok { c with plan.seals := enrolled c.plan } := by
  unfold sealed.Program.enrol enrolled
  split <;> rename_i e
  · rw [e, Option.map_none, ← e]
  · have := hs _ e
    rw [e, Option.map_some]
    split
    · dsimp only
      rw [len_eq, push_eq _ _ (by omega), bind_tc_ok]
    · rw [← e]
theorem step_eq' (hl : c.plan.steps.val.length + 1 < 2 ^ 32) (hs : Noted c.plan) (round : Usize) (kind : Kind) (ring : Ring) (count : Usize)
    (U : U32) : Program.step c round kind ring count U = ok (addStep (bare round kind ring count U) c) := by
  unfold Program.step
  simp only [need_eq, bind_tc_ok, lift, fun p => enrol_eq (c := need c p) hl hs, need_plan, push_eq _ _ hl, last_eq _ _ hl, new_eq]
  refine congrArg ok (Prod.ext rfl (ext' rfl rfl rfl rfl rfl rfl ?_))
  simp [addStep, bare, within_iff, and_assoc, UScalar.eq_equiv (x := U)]
theorem bits_eq (w : Usize) (hw : w.val < c.plan.nodes.val.length) (count : Usize) :
    Program.bits c w count = ok (need c ((wire c w).ring = .Bit ∧ (wire c w).count = count)) := by
  unfold Program.bits
  simp only [nodeAt c w hw, bind_tc_ok, ringEq_eq, need_eq]
  exact congrArg ok (need_congr _ (by simp))
theorem valid_eq (W : Words64) {t : keys.Terms} (ht : Valid t) : keys.Terms.valid t = ok true :=
  eq_ok (spec_mono (valid_spec W t) fun _ h => h.2 ht)
theorem holders_eq (W : Words64) (ht : Valid c.plan.terms) : Program.holders c = ok (holders c) := by
  unfold Program.holders
  have hn : c.plan.terms.n.val ≤ 31 := ht.2.2.1
  have h2 : 2 ^ c.plan.terms.n.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 : 0 < 2 ^ c.plan.terms.n.val := Nat.two_pow_pos _
  simp only [valid_eq W ht, bind_tc_ok, if_true]
  refine eq_ok ?_
  step as ⟨x, hx⟩
  have e : x.val = 2 ^ c.plan.terms.n.val := by rw [hx, Nat.one_shiftLeft, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt h2
  step as ⟨y, hy⟩
  exact set_eq (by omega)
theorem ceil_eq (a b : Usize) (h : 0 < b.val) : core.num.Usize.div_ceil a b = ok (word ((a.val + b.val - 1) / b.val)) := by
  refine eq_ok ?_
  step as ⟨y, hy⟩
  exact word_eq hy
theorem numberBytes_eq (n : Usize) :
    program.number_bytes n = ok (word (if n.val ≤ 16 then 2 else if n.val ≤ 32 then 4 else 8)) := by
  unfold program.number_bytes
  simp only [UScalar.le_equiv, show (16#usize).val = 16 from rfl, show (32#usize).val = 32 from rfl]
  split_ifs <;> exact congrArg ok (word_eq rfl)
theorem pieces_eq (W : Words64) {ring : Ring} (hr : RingOk ring) (count : Usize) (h : count.val < 2 ^ 32) :
    program.pieces ring count = ok (unitOf ring, word (room ring count.val)) := by
  unfold program.pieces
  rcases hr with (rfl | rfl | rfl | rfl) | ⟨n, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl
  · simp [ceil_eq, unitOf, room]
  · simp [unitOf, room]
  · simp only []; rw [mul_wide W _ _ (by simp; omega)]; simp [unitOf, room]
  · simp only []; rw [mul_wide W _ _ (by simp; omega)]; simp [unitOf, room]
  · simp [unitOf, room, numberBytes_eq]
  · simp only [numberBytes_eq, bind_tc_ok]; rw [mul_wide W _ _ (by simp; omega)]; simp [unitOf, room]
  · simp [unitOf, room]
  · simp only []; rw [mul_wide W _ _ (by simp; omega)]; simp [unitOf, room]
  · simp [unitOf, room]
  · simp only []; rw [mul_wide W _ _ (by simp; omega)]; simp [unitOf, room]
theorem cast_f {t : keys.Terms} (ht : Valid t) : (UScalar.cast .U32 t.f).val = t.f.val := by
  have := ht.2.1; have := ht.2.2.1
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
theorem mul32 (a b : U32) (h : a.val * b.val < 2 ^ 32) : a * b = ok (set (a.val * b.val)) := by
  refine eq_ok ?_
  step as ⟨y, hy⟩
  exact set_eq hy
theorem panel_eq (ht : Valid c.plan.terms) (U : U32) (b : Bool) : Program.panel c U b = ok (need c (Panel c U (b = true))) := by
  unfold Program.panel
  have := ht.2.1; have := ht.2.2.1
  have e := cast_f ht
  simp only [lift, bind_tc_ok, count_eq, need_eq]
  cases b
  · exact congrArg ok (need_congr _ (by simp [Panel, card_val, e]))
  · rw [if_pos rfl, mul32 _ _ (by simp [e]; omega), bind_tc_ok]
    exact congrArg ok (need_congr _ (by simp [Panel, card_val, e, set_val (n := 2 * c.plan.terms.f.val) (by omega)]))
theorem card_word (U : U32) : (word (card U)).val = card U := word_val (by have := card_le U; omega)
theorem knows_eq (W : Words64) (ht : Valid c.plan.terms) (family : Family) :
    Program.knows c family = ok (knows c family, need c (Admits c family)) := by
  unfold Program.knows
  rw [holders_eq W ht, bind_tc_ok]
  cases family with
  | All => exact congrArg ok (Prod.ext rfl (need_true c trivial).symm)
  | Known j V =>
    have hj : (word (j.val % 32)).val < 32 := by rw [mod32_val]; omega
    simp only [lift, bind_tc_ok, count_eq, cast_card, mod32, shr_eq _ _ hj, need_eq, shl_eq, need_need, mod32_val]
    refine congrArg ok (Prod.ext rfl (need_congr _ ?_))
    simp only [Bool.and_eq_true, decide_eq_true_eq, bit_one_iff, bit_zero_iff, within_iff, Admits, UScalar.lt_equiv, UScalar.le_equiv, card_word]
    constructor
    · rintro ⟨⟨⟨a, b⟩, d, e⟩, f⟩
      have a : j.val < 32 := a
      rw [Nat.mod_eq_of_lt a] at b f
      exact ⟨a, b, d, e, f⟩
    · rintro ⟨a, b, d, e, f⟩
      rw [Nat.mod_eq_of_lt a]
      exact ⟨⟨⟨a, b⟩, d, e⟩, f⟩
  | One U =>
    simp only [lift, bind_tc_ok, count_eq, cast_card, need_eq]
    refine congrArg ok (Prod.ext rfl (need_congr _ ?_))
    simp only [Bool.and_eq_true, decide_eq_true_eq, within_iff, Admits, UScalar.eq_equiv (x := word _), card_word]
theorem plain_eq (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : U64) :
    Line.plain (ring, count) f (w, u) slot rule = ok ⟨ring, count, f, w, u, slot, rule, none, vec [], 0#usize⟩ := by
  unfold Line.plain; simp only [new_eq, unc]
theorem Sound.lens (h : Sound c n) : c.plan.nodes.val.length + 9 < 2 ^ 32 ∧ c.plan.steps.val.length + 9 < 2 ^ 32 ∧
    c.plan.publics.val.length + 9 < 2 ^ 32 ∧ c.plan.lines.val.length + 9 < 2 ^ 32 ∧ c.plan.regions.val.length + 9 < 2 ^ 32 ∧
    c.plan.ties.val.length + 9 < 2 ^ 32 ∧ c.plan.numbers.val.length + 9 < 2 ^ 32 ∧ c.plan.factors.val.length + 9 < 2 ^ 32 := by
  have := h.small; have := h.lengths; have := h.steps_le; have := h.lines_le; have := h.regions_le; have := h.numbers_le; omega
/-- The last item of a vector, read and written back. -/
theorem idxMut_last {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (x : T) (h : v.val.length + 1 < 2 ^ 32) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) (snoc v x) (word v.val.length) = ok (x, snoc v) := by
  have e : (word v.val.length).val = v.val.length := word_val (by omega)
  rw [idxMut _ _ (by rw [e, snoc_val x h]; simp), e, snoc_val x h]
  simp only [getElem!_snoc]
  congr 2; funext y; simp [snoc]
theorem idx_last {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (x : T) (h : v.val.length + 1 < 2 ^ 32) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) (snoc v x) (word v.val.length) = ok x := by
  have e : (word v.val.length).val = v.val.length := word_val (by omega)
  rw [idx _ _ (by rw [e, snoc_val x h]; simp), e, snoc_val x h, getElem!_snoc]
theorem apart_eq (W : Words64) (h : Sound c n) (u : Use) {ring : Ring} (hr : RingOk ring) (count slot : Usize) (copy : Option Usize)
    (hc : count.val < 2 ^ 32) : Program.apart c u ring count slot copy = ok (apart u ring count slot copy c) := by
  obtain ⟨l1, -, -, -, l5, -⟩ := Sound.lens h
  unfold Program.apart
  simp only [pieces_eq W hr count hc, bind_tc_ok, unc, push_eq _ _ (show c.plan.regions.val.length + 1 < _ by omega),
    last_eq _ _ (show c.plan.regions.val.length + 1 < _ by omega)]
  rw [node_eq' (by exact h.modes.1) hr (by simp only; omega)]
  simp only [bind_tc_ok, unc, newNode, addNode, need_plan, idxMut_last _ _ (show c.plan.nodes.val.length + 1 < _ by omega), h.modes.2.1]
  exact congrArg ok (Prod.ext rfl (ext' rfl rfl rfl rfl h.modes.2.1.symm rfl Iff.rfl))
theorem given_eq (h : Sound c n) {ring : Ring} (hr : RingOk ring) (count ready : Usize) (known : U32) :
    Program.given c ring count ready known = ok (given ring count ready known c) := by
  obtain ⟨l1, -⟩ := Sound.lens h
  unfold Program.given
  simp only [ringEq_eq, checks_eq hr, need_eq, bind_tc_ok]
  rw [node_eq' (by exact h.modes.1) hr (by simp only [need_plan]; omega), given, 
    need_congr c (q := (known.val = 0 ∨ ring = .Bit) ∧ ¬ Inner ring) (by simp [UScalar.eq_equiv (x := known)])]
/-- A place, its reply, and the name of the reply in the place. -/
theorem told_code (h : Sound c n) (round : Usize) (kind : Kind) (ring : Ring) (count : Usize) (U : U32) {β : Type}
    (k : Usize → Usize → Program → Result β) :
    (do let (a, c1) ← Program.step c round kind ring count U
        let (u, c2) ← Program.shown c1 ring count round false
        let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Step) c2.plan.steps a
        k a u { c2 with plan := { c2.plan with steps := back { s with «public» := some u } } }) =
      let r := told (bare round kind ring count U) c; k r.1.1 r.1.2 r.2 := by
  obtain ⟨-, l2, l3, -⟩ := Sound.lens h
  rw [step_eq' (by omega) h.kind.2, bind_tc_ok]
  simp only [unc]
  rw [shown_eq' (by simp only [addStep_publics]; omega), bind_tc_ok]
  simp only [unc, addShown_steps, addStep_steps, addStep_fst, idxMut_last _ _ (show c.plan.steps.val.length + 1 < _ by omega), bind_tc_ok]
  rfl
theorem noted_eq (h : Sound c n) (j : Usize) (hj : j.val < 32) (ring : Ring) (count round : Usize) :
    Program.noted c j ring count round = ok (told (bare round (.Note j) ring count (one j)) c) := by
  unfold Program.noted
  simp only [need_eq, bind_tc_ok, mod32, shl_eq]
  rw [need_true c (by simpa using hj)]
  exact told_code h round _ ring count _ fun a u c => ok ((a, u), c)

end Refine.SeedEngine.Batch.Build.Code
