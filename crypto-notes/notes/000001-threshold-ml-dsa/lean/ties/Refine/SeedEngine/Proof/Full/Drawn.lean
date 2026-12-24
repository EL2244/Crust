import Refine.SeedEngine.Proof.Full.MaskLoop
/-! # Drawn wires and masks, also in further slots -/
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
open Build (word_val vec_val snoc_val vec_eq word_eq Binary)
open Build.Code (one_idx mod32 shl_eq shr_eq mod32_val bit_one_iff)

theorem listed_zero : listed (0#u32).val = [] := by simp [listed]
theorem slots_zero (c : Program) (ring : Ring) : slotsOf c ring 0#u32 = [slotOf c ring] := by rw [slotsOf, listed_zero]; rfl
theorem drawnIn_fst (c : Program) (u family ring count also sealed) : (drawnIn u family ring count also sealed c).1 =
    (List.range' c.plan.nodes.val.length ((listed also.val).length + 1)).map word := by simp [drawnIn_def, addNodes, slots_length]
theorem admits_step (c : Program) (s : Step) (family : Family) : Build.Admits (addStep s c).2 family ↔ Build.Admits c family := by
  cases family <;> rfl
theorem head_idx (a k : ℕ) (h : k ≤ 32) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Wire)
    (vec ((List.range' a (k + 1)).map word)) 0#usize = ok (word a) := by
  have e : (vec ((List.range' a (k + 1)).map word)).val = _ := vec_val (by simp; omega)
  rw [idx _ _ (by rw [e]; simp), e]; simp [List.range'_succ]
theorem maskedIn_fst (c : Program) (s : Step) (family known) (h : c.plan.nodes.val.length + 1 < 2 ^ 32) :
    (maskedIn s family known 0#u32 c).1 = [word (c.plan.nodes.val.length + 1)] := by
  simp only [maskedIn, addNodes, slots_zero, addShown, drawnIn_def, List.map_singleton, List.length_singleton, List.range'_one, Build.need_plan]
  rw [vec_val (by simpa using h)]; simp
variable [M : Mode]
theorem drawnIn_eq (W : Words64) (h : Firm c n) (u : Use) (family : Family) {ring : Ring} (hr : WireRing ring) (count : Usize) (also : U32)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) (hz : c.refused = false → family = .All ∨ ¬ Binary ring) :
    Program.drawn_in c u family ring count also =
      ok (vec (drawnIn u family ring count also false c).1, (drawnIn u family ring count also false c).2) :=
  (lite h).drawnIn W u family hr count also hc hz
theorem Lite.drawn (W : Words64) (h : Lite c n) (u : Use) (family : Family) {ring : Ring} (hr : WireRing ring) (count : Usize)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) (hz : c.refused = false → family = .All ∨ ¬ Binary ring) :
    Program.drawn c u family ring count = ok (drawn u family ring count false c) := by
  unfold Program.drawn
  simp only [h.drawnIn W u family hr count _ hc hz, bind_tc_ok, uncurry_apply_pair, drawnIn_fst, listed_zero, List.length_nil, Nat.zero_add,
    List.range'_one, List.map_singleton, one_idx]
  rfl
theorem drawn_eq (W : Words64) (h : Firm c n) (u : Use) (family : Family) {ring : Ring} (hr : WireRing ring) (count : Usize)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) (hz : c.refused = false → family = .All ∨ ¬ Binary ring) :
    Program.drawn c u family ring count = ok (drawn u family ring count false c) := (lite h).drawn W u family hr count hc hz
theorem source_any (W : Words64) (h : Firm c n) (family : Family) {ring : Ring} (hr : FormRing ring) (count : Usize)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) :
    Program.source c family ring count = ok (source family ring count (need c (family = .All ∨ ¬ Binary ring))) := by
  have e := drawn_eq W (h.need (family = .All ∨ ¬ Binary ring)) .Source family hr.wire count hc fun x => ((Build.need_refused ..).1 x).2
  unfold Program.source
  simp only [checks_eq hr, need_eq, bind_tc_ok]
  rw [need_true c (by simp)]
  unfold Program.drawn at e ⊢
  rw [drawnIn_need W c _ _ hr.wire _ _ hc.2]
  exact e
theorem source_eq (W : Words64) (h : Firm c n) (family : Family) {ring : Ring} (hr : Served ring) (count : Usize)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) : Program.source c family ring count = ok (source family ring count c) := by
  rw [source_any W h family hr.form count hc, need_true c (.inr (by rintro ⟨k, rfl⟩; simp [Served, PlainRing] at hr))]
/-- masked_in on the place that was added last. -/
theorem maskedIn_eq (W : Words64) (h : Firm c n) (round : Usize) (kind : Kind) {ring : Ring} (hr : WireRing ring) (count : Usize) (U : U32)
    (family : Family) (known also : U32) (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32)
    (hz : c.refused = false → family = .All ∨ ¬ Binary ring) :
    Program.masked_in (addStep (bare round kind ring count U) c).2 (word c.plan.steps.val.length) family known also =
      ok (vec (maskedIn (bare round kind ring count U) family known also c).1, (maskedIn (bare round kind ring count U) family known also c).2) := by
  obtain ⟨l1, l2, l3, -⟩ := h.lens
  have h5 := listed_le also.val
  have get (s : Step) := idx_last c.plan.steps s (by omega)
  have put (s : Step) := idxMut_last c.plan.steps s (by omega)
  set k := (listed also.val).length with hk
  set a := drawnIn .Mask family ring count also false (addStep (bare round kind ring count U) c).2 with ha
  have a1 : a.1 = (List.range' c.plan.nodes.val.length (k + 1)).map word := drawnIn_fst ..
  obtain ⟨x, a2, x1⟩ : ∃ x : ℕ → Node, a.2.plan.nodes.val = c.plan.nodes.val ++ (List.range (k + 1)).map x ∧
      ∀ i, (x i).slot = (slotsOf c ring also)[i]! := by
    exact ⟨_, by rw [ha, drawnIn_def, mapIdx_range, slots_length]; exact vec_val (by simp; omega), fun i => rfl⟩
  have a3 : a.2.plan.steps = snoc c.plan.steps (bare round kind ring count U) := rfl
  have a4 : a.2.plan.publics = c.plan.publics := rfl
  have loop := outs_eq (addShown ring count round false { a.2 with plan.steps := snoc c.plan.steps { bare round kind ring count U with
      mask := some (word c.plan.nodes.val.length), «public» := some (word c.plan.publics.val.length) } }).2 hr c.plan.steps _ rfl rfl a.1
    (fun i => (slotsOf c ring also)[i]!) (by rw [a1]; simp; omega) (by show a.2.plan.nodes.val.length + 40 < _; rw [a2]; simp; omega) (by omega)
    (fun i hi => by
      have hi : i < k + 1 := by simpa [a1] using hi
      have e : a.1[i]!.val = c.plan.nodes.val.length + i := by rw [a1]; simp [hi, word_val (n := c.plan.nodes.val.length + i) (by omega)]
      show _ < a.2.plan.nodes.val.length ∧ (a.2.plan.nodes.val[a.1[i]!.val]!).slot = _
      rw [e, a2]
      exact ⟨by simp; omega, by simp [hi, x1]⟩) known count round
  unfold Program.masked_in
  simp only [Build.addStep_steps, get, bind_tc_ok]
  rw [show (bare round kind ring count U).ring = ring from rfl, show (bare round kind ring count U).count = count from rfl,
    show (bare round kind ring count U).round = round from rfl, ((lite h).step _).drawnIn W .Mask family hr count also hc
      (fun x => hz ((Build.addStep_refused ..).1 x).1), ← ha]
  simp only [bind_tc_ok, uncurry_apply_pair, a3, put]
  rw [show alloc.vec.Vec.index _ (vec a.1) 0#usize = _ from a1 ▸ head_idx _ _ h5, bind_tc_ok, shown_eq' (by show a.2.plan.publics.val.length + 1 < _; rw [a4]; omega)]
  simp only [bind_tc_ok, addShown, uncurry_apply_pair, put, new_eq]
  refine Eq.trans (congrArg (· >>= _) loop) ?_
  have len : a.1.length = k + 1 := by rw [a1]; simp
  simp only [bind_tc_ok, flat, outs, uncurry_apply_pair, len, head_idx _ _ h5, Build.need_plan, put]
  have b1 : (drawnIn .Mask family ring count also false c).1 = a.1 := rfl
  have b2 : (drawnIn .Mask family ring count also false c).2.plan.nodes = a.2.plan.nodes := rfl
  have sl : (slotsOf c ring also).map (fun k => (⟨ring, count, round, known, false, k, false, .Shown⟩ : Node)) =
      (List.range (k + 1)).map fun i => ⟨ring, count, round, known, false, (slotsOf c ring also)[i]!, false, .Shown⟩ :=
    List.ext_getElem (by simp [slots_length, hk]) fun i h1 h2 => by simp [show i < (slotsOf c ring also).length by simpa using h1]
  have o1 : (maskedIn (bare round kind ring count U) family known also c).1 = (List.range' a.2.plan.nodes.val.length (k + 1)).map word := by
    show List.map word (List.range' _ (List.length (List.map _ _))) = _
    rw [List.length_map, slots_length]; rfl
  refine congrArg ok (Prod.ext (congrArg vec o1.symm) (ext'' ?_ rfl rfl rfl rfl rfl ?_))
  · have hd : a.1.head? = some (word c.plan.nodes.val.length) := by rw [a1]; simp [List.range'_succ]
    have hd' : ((List.range' a.2.plan.nodes.val.length (k + 1)).map word).head? = some (word a.2.plan.nodes.val.length) := by
      simp [List.range'_succ]
    show _ = { a.2.plan with
      seals := (maskedIn (bare round kind ring count U) family known also c).2.plan.seals
      nodes := vec (a.2.plan.nodes.val ++ (slotsOf c ring also).map fun k => (⟨ring, count, round, known, false, k, false, .Shown⟩ : Node))
      publics := snoc c.plan.publics ⟨ring, count, round, false⟩
      steps := snoc c.plan.steps { bare round kind ring count U with
        mask := a.1.head?, «public» := some (word c.plan.publics.val.length)
        out := (maskedIn (bare round kind ring count U) family known also c).1.head?
        also := vec (a.1.zip (maskedIn (bare round kind ring count U) family known also c).1).tail } }
    have se : (maskedIn (bare round kind ring count U) family known also c).2.plan.seals = a.2.plan.seals := by
      show Build.enrolled _ = Build.enrolled _
      unfold Build.enrolled; rfl
    rw [se, o1, hd, hd', sl]
    rfl
  · simp only [maskedIn, ha, drawnIn_def, addNodes, addShown, Build.need_refused, Build.addStep_refused, admits_step, bare, Build.need_plan]
    tauto
theorem masked_eq (W : Words64) (h : Firm c n) (round : Usize) (kind : Kind) {ring : Ring} (hr : WireRing ring) (count : Usize) (U : U32)
    (family : Family) (known : U32) (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32)
    (hz : c.refused = false → family = .All ∨ ¬ Binary ring) :
    Program.masked (addStep (bare round kind ring count U) c).2 (word c.plan.steps.val.length) family known =
      ok (masked (bare round kind ring count U) family known c) := by
  unfold Program.masked
  simp only [maskedIn_eq W h round kind hr count U family known _ hc hz, bind_tc_ok, uncurry_apply_pair,
    maskedIn_fst c _ family known (by have := h.lens; omega), one_idx]
  rfl
theorem listed_eq (W : Words64) (h : Firm c n) (j : Usize) {ring : Ring} (hr : WireRing ring) (count round : Usize)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) (hz : c.refused = false → ¬ Binary ring) : Program.listed c j ring count round = ok (entered j ring count round c) := by
  have := h.lens
  unfold Program.listed
  simp only [mod32, shl_eq, bind_tc_ok]
  rw [step_eq' (by omega) h.forced, bind_tc_ok]
  exact masked_eq W h round _ hr count _ _ _ hc fun x => .inr (hz x)
theorem input_eq (W : Words64) (h : Firm c n) (j : Usize) {ring : Ring} (hr : WireRing ring) (count round : Usize)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) : Program.input c j ring count round = ok (input j ring count round c) := by
  unfold Program.input
  simp only [ringEq_eq, need_eq, bind_tc_ok]
  rw [need_congr c (q := ring = .Bit ∨ ring = .Residue) (by simp)]
  exact listed_eq W (h.need _) j hr count round hc fun x => by rintro ⟨k, rfl⟩; simp at x
theorem loose_eq (W : Words64) (h : Firm c n) {ring : Ring} (hr : WireRing ring) (count v : Usize) (U : U32) (round : Usize)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) :
    Program.loose c ring count v U round = ok (loose ring count v U round c) := by
  obtain ⟨l1, l2, -⟩ := h.lens
  have put (s : Step) := idxMut_last c.plan.steps s (by omega)
  have mark (y : Node) := idxMut_last c.plan.nodes y (by omega)
  unfold Program.loose
  simp only [lift, ringEq_eq, mod32, bind_tc_ok, shr_eq _ (word (v.val % 32)) (by rw [mod32_val]; omega), need_eq, mod32_val]
  rw [panel_eq (by exact h.terms), bind_tc_ok, need_need, need_need, need_congr c (q := (ring = .K ∨ ring = .F) ∧ v.val ∈ allTargets c.plan ∧
      Panel c U True ∧ c.slot.val = 0) ?_, step_eq' (by show c.plan.steps.val.length + 1 < _; omega) (by exact h.forced), bind_tc_ok]
  · unfold loose
    generalize ((ring = .K ∨ ring = .F) ∧ v.val ∈ allTargets c.plan ∧ Panel c U True ∧ c.slot.val = 0) = p
    rw [← Prod.mk.eta (p := addStep _ _), uncurry_apply_pair, (((lite h).need p).step _).drawn W .Mask .All hr count hc (fun _ => .inl rfl),
      bind_tc_ok, ← Prod.mk.eta (p := drawn _ _ _ _ _ _), uncurry_apply_pair]
    simp only [drawn, drawnIn_def, addNodes, slots_zero, List.mapIdx_cons, List.mapIdx_nil, Build.addStep_fst, Build.addStep_nodes,
      Build.addStep_steps, Build.need_plan]
    rw [show ∀ y, vec (c.plan.nodes.val ++ [y]) = snoc c.plan.nodes y from fun _ => rfl]
    simp only [put, mark, bind_tc_ok, uncurry_apply_pair]
    refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
    simp only [Build.need_refused, Build.addStep_refused, Build.Admits, bare, Build.need_plan]
    tauto
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bit_one_iff, allTargets, mem_listed, preparers, UScalar.val_or,
      Build.need_slot, UScalar.eq_equiv (x := c.slot), UScalar.lt_equiv]
    have e : v.val < 32 → v.val % 32 = v.val := Nat.mod_eq_of_lt
    constructor
    · rintro ⟨⟨⟨a, b⟩, d⟩, g, i⟩; exact ⟨a, ⟨b, by rwa [e b] at d⟩, g, i⟩
    · rintro ⟨a, ⟨b, d⟩, g, i⟩; exact ⟨⟨⟨a, b⟩, by rwa [e b]⟩, g, i⟩

end Refine.SeedEngine.Batch.Full.Code
