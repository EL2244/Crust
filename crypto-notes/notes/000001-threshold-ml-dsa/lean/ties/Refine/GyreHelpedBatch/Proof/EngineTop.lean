import Refine.GyreHelpedBatch.Proof.EngineStart
import Refine.GyreHelpedBatch.Proof.EngineEnd
/-! # One round, the making of a helper, and the claims -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

theorem step_passed (s : engine.Step) : engine.Step.Insts.CoreCmpPartialEqStep.eq s .Passed = ok (decide (s = .Passed)) := by
  cases s <;> simp [engine.Step.Insts.CoreCmpPartialEqStep.eq, read_discriminant, engine.Step.read_discriminant]
theorem step_failed (s : engine.Step) : engine.Step.Insts.CoreCmpPartialEqStep.eq s .Failed = ok (decide (s = .Failed)) := by
  cases s <;> simp [engine.Step.Insts.CoreCmpPartialEqStep.eq, read_discriminant, engine.Step.read_discriminant]
theorem step_live (s : engine.Step) :
    core.cmp.PartialEq.ne.trait_default engine.Step.Insts.CoreCmpPartialEqStep s .Failed = ok (decide (s ≠ .Failed)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, step_failed]
theorem shape_ne (a b : Array Usize 3#usize) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqUsize a b = ok (decide (a.val ≠ b.val)) := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize a.to_slice b.to_slice
    fun x y => by simp)
  have e' : r = decide (a.val = b.val) := by rw [Bool.eq_iff_iff, h, Slice.eq_iff]; simp
  have : core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a b = ok (decide (a.val = b.val)) := by
    rw [← e', ← e]
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  simp [core.array.equality.PartialEqArray.ne, this]
/-- What a round of a helper that has not ended gives. -/
def asked (O : Oracles) {g : Geometry} {α : Type} (w : Part g α) (y : Helper g) (b : Bytes) : Except Abort (Bytes × Helper g) :=
  match y.stage with
  | .start => if b = w.task then .ok (1 :: w.nonce O, { y with stage := .nonces }) else .error .Rule
  | .nonces => if b.length ≠ 64 * g.M then .error .Malformed
      else if (b.drop (64 * w.me)).take 64 ≠ w.nonce O then .error .Rule else
        let rid := ofFn (O.digest (label "batch") [w.kid, w.task, b])
        Helper.speak O w { y with stage := .running, rid := rid, dg := rid }
  | _ => out O w y b
variable [Wide] [X : Streams] {O : Oracles} (hX : Draws X O) {g : Geometry} {α P : Type} {w : Part g α} {I : shows.Program P}
  {Y : P → α → Prop} {x : engine.Helper P} {y : Helper g} {geo : pack.Geometry}
theorem round_eq (h1 : y.stage ≠ .passed) (h2 : y.stage ≠ .failed) (b : Bytes) : y.round O w b = match asked O w y b with
    | .ok p => (.ok p.1, p.2)
    | .error e => (.error e, { y with stage := .failed }) := by
  unfold Helper.round asked out
  cases e : y.stage <;> first | rfl | exact absurd e h1 | exact absurd e h2
theorem Inv.facts (h : Inv O w I Y x y) : Keeps w x ∧ match x.step with
    | .Start => y.stage = .start
    | .Deal => y.stage = .nonces
    | .Passed => y.stage = .passed ∧ Named y x ∧ ∃ a, Y x.program a ∧ y.node O w = .pass a
    | .Failed => y.stage = .failed
    | _ => y.stage = .running ∧ Named y x := by
  unfold Inv at h
  cases e : x.step <;> rw [e] at h <;> simp only [] at h ⊢
  · exact ⟨h.1.core.keeps, by rw [h.2]; rfl⟩
  · exact ⟨h.1.core.keeps, by rw [h.2]⟩
  · exact ⟨h.1.core.keeps, h.2.2.1, h.2.1⟩
  · obtain ⟨_, _, _, _, _, _, _, h, -⟩ := h; exact ⟨h.core.keeps, h.stage, h.named⟩
  · obtain ⟨_, _, _, _, h, -⟩ := h; exact ⟨h.core.keeps, h.stage, h.named⟩
  · obtain ⟨_, _, _, _, _, h, -⟩ := h; exact ⟨h.core.keeps, h.stage, h.named⟩
  · split_ifs at h
    · obtain ⟨_, _, _, _, _, h, -⟩ := h; exact ⟨h.core.keeps, h.stage, h.named⟩
    · obtain ⟨_, _, _, _, _, _, _, h, -⟩ := h; exact ⟨h.core.keeps, h.stage, h.named⟩
  · obtain ⟨_, _, _, _, _, _, h, -⟩ := h; exact ⟨h.core.keeps, h.stage, h.named⟩
  · obtain ⟨_, _, _, _, _, _, _, h, -⟩ := h; exact ⟨h.core.keeps, h.stage, h.named⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, h, -⟩ := h; exact ⟨h.core.keeps, h.stage, h.named⟩
  · exact ⟨h.1.keeps, h.2.2.1, h.2.1⟩
  · exact ⟨h.1.keeps, h.2.2.1, h.2.1⟩
  · exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
  · exact h
theorem Inv.ends (h : Inv O w I Y x y) : (x.step = .Passed ↔ y.stage = .passed) ∧ (x.step = .Failed ↔ y.stage = .failed) := by
  have := h.facts.2
  cases e : x.step <;> rw [e] at this <;> simp_all
theorem Inv.tells (h : Inv O w I Y x y) : Tells O w y I Y x where
  kid := (WP.spec_ok _).2 h.facts.1.1
  shape := (WP.spec_ok _).2 h.facts.1.2
  step := (WP.spec_ok _).2 h.ends
  names := fun s => by
    have := h.facts.2
    have n : Named y x := by cases e : x.step <;> rw [e] at this <;> simp_all
    exact ⟨(WP.spec_ok _).2 n.rid, (WP.spec_ok _).2 n.dg⟩
  program := by
    unfold engine.Helper.impl.program
    rw [step_passed, bind_tc_ok]
    split
    · have e : x.step = .Passed := of_decide_eq_true ‹_›
      have := h.facts.2
      rw [e] at this
      obtain ⟨s, -, a, h1, h2⟩ := this
      exact (WP.spec_ok _).2 ⟨s, rfl, a, h2, h1⟩
    · exact (WP.spec_ok _).2 fun s => ‹¬ _› (by simpa using h.ends.1.2 s)

include hX
theorem dispatch_spec (hR : Reads) (hD : Deals) (hC : Checks) (hg : IsGeometry geo g) (h : Inv O w I Y x y) (h1 : x.step ≠ .Passed)
    (h2 : x.step ≠ .Failed) (b : Slice U8) (hb : Small b.val) :
    x.dispatch I geo b ⦃ r x' => Agrees O w I Y x' r (asked O w y (bytes b.val)) ⦄ := by
  obtain ⟨⟨-, sh⟩, st⟩ := h.facts
  obtain ⟨g1, g2, g3, -⟩ := hg.sizes
  have e : (Array.make 3#usize [geo.m, geo.h, geo.k]).val = x.shape.val := by
    have : nats (Array.make 3#usize [geo.m, geo.h, geo.k]).val = nats x.shape.val := by rw [sh, made, ← g1, ← g2, ← g3]; rfl
    exact List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) this
  have u8 (f : U8) : (UScalar.cast .Usize f).val = f.val := by simp
  unfold engine.Helper.dispatch asked
  rw [step_live, bind_tc_ok, if_pos (by simpa using h2), shape_ne, bind_tc_ok, if_neg (by simp [e])]
  cases hs : x.step <;> rw [hs] at st <;> simp only [] at st ⊢
  · rw [st]; exact start_spec hs h b
  · rw [st]; exact deal_step_spec hX hD hg hs h b hb
  · rw [st.1]; exact first_spec hX hD hC hg hs h b hb
  · rw [st.1]; exact run_spec hX hD hC hg hs h b hb
  · rw [st.1]; exact echo_spec hX hD hC hg hs h b hb
  · rw [st.1]; exact dealt_spec hX hC hg hs h b hb
  · rw [st.1]
    rename_i f
    split
    · exact first_coin_spec hX hR hC hg hs rfl h b hb
    · rename_i ne
      have := u8 f
      have f0 : f.val ≠ 0 := fun e => ne (UScalar.eq_of_val_eq e)
      simp only [Std.lift, bind_tc_ok]
      step as ⟨i, hi⟩
      exact fold_coin_spec hX hR hC hg hs f0 h b hb i (by omega)
  · rw [st.1, Std.lift, bind_tc_ok]; exact folded_spec hX hg hs h b hb _ (u8 _)
  · rw [st.1, Std.lift, bind_tc_ok]; exact fold_echo_spec hX hC hs h b hb _ (u8 _)
  · rw [st.1]; exact sealed_spec hX hg.valid.bounds.1 hs h b hb
  · rw [st.1]; exact last_opening_spec hX hR hg hs h b hb
  · rw [st.1]; exact last_echo_spec hX hs h b hb
  · exact absurd hs h1
  · exact absurd hs h2

theorem round_spec (hR : Reads) (hD : Deals) (hC : Checks) (hg : IsGeometry geo g) (h : Inv O w I Y x y) (b : Slice U8) (hb : Small b.val) :
    x.round I geo b ⦃ r x' => Gives Sent r (y.round O w (bytes b.val)).1 ∧ Inv O w I Y x' (y.round O w (bytes b.val)).2 ⦄ := by
  have failed {x' x'' : engine.Helper P} {y' : Helper g} (k : Keeps w x') (s : y'.stage = .failed) (e : x''.step = .Failed ∧ x''.kid = x'.kid ∧
      x''.shape = x'.shape) : Inv O w I Y x'' y' := by
    rw [Inv, e.1]; exact ⟨⟨e.2.1 ▸ k.1, e.2.2 ▸ k.2⟩, s⟩
  unfold engine.Helper.round
  rw [step_passed, bind_tc_ok]
  by_cases h1 : x.step = .Passed
  · rw [if_pos (by simpa using h1), Helper.round, h.ends.1.1 h1, WP.spec_ok]; exact ⟨rfl, h⟩
  rw [if_neg (by simpa using h1)]
  by_cases h2 : x.step = .Failed
  · have e : x.dispatch I geo b = ok (.Err .Step, x) := by
      unfold engine.Helper.dispatch; rw [step_live, bind_tc_ok, if_neg (by simp [h2]), h2]
    rw [e, Helper.round, h.ends.2.1 h2]
    simp only [bind_tc_ok, uncurry, core.result.Result.is_err, if_true, step_passed, step_failed]
    rw [if_neg (by simp), if_pos (by simp)]
    step with forget_spec I { x with step := .Failed } as ⟨x3, e1, e2, e3, _⟩
    exact ⟨rfl, failed h.facts.1 (h.ends.2.1 h2) ⟨e1, e2, e3⟩⟩
  rw [round_eq (fun e => h1 (h.ends.1.2 e)) (fun e => h2 (h.ends.2.2 e))]
  refine WP.spec_bind (dispatch_spec hX hR hD hC hg h h1 h2 b hb) ?_
  rintro ⟨r, x'⟩ hr
  cases e : asked O w y (bytes b.val) with
  | error a =>
    rw [e] at hr
    obtain ⟨rfl, k⟩ := hr
    simp only [bind_tc_ok, uncurry, core.result.Result.is_err, if_true, step_passed, step_failed]
    rw [if_neg (by simp), if_pos (by simp)]
    step with forget_spec I { x' with step := .Failed } as ⟨x3, e1, e2, e3, _⟩
    exact ⟨rfl, failed k rfl ⟨e1, e2, e3⟩⟩
  | ok p =>
    rw [e] at hr
    obtain ⟨v, rfl, hv, hi, nf⟩ := hr
    simp only [bind_tc_ok, uncurry, core.result.Result.is_err, Bool.false_eq_true, if_false, step_passed, step_failed]
    split
    · have ps : x'.step = .Passed := of_decide_eq_true ‹_›
      step with forget_spec I x' as ⟨x3, e1, e2, e3, e4, e5, e6⟩
      refine ⟨hv, ?_⟩
      rw [Inv, ps] at hi
      obtain ⟨k, n, rest⟩ := hi
      rw [Inv, e1, ps]
      exact ⟨⟨e2 ▸ k.1, e3 ▸ k.2⟩, ⟨e4 ▸ n.rid, e5 ▸ n.dg⟩, e6 ▸ rest⟩
    · rw [if_neg (by simpa using nf), WP.spec_ok]; exact ⟨hv, hi⟩

/-- The making of a helper, on any geometry whose row for the helper exists if the number fits. -/
theorem new_fields (geo : pack.Geometry) (id : Usize) (keys) (kid : Array U8 64#usize) (task seed : Array U8 32#usize) (p : P)
    (hrow : id.val < geo.m.val ∧ keys.val.length = geo.m.val → id.val < geo.to_points.val.length) :
    engine.Helper.new I geo id keys kid task seed p ⦃ x => x.id = id ∧ x.m = geo.m ∧ x.shape.val = [geo.m, geo.h, geo.k] ∧ x.keys = keys ∧
      x.kid = kid ∧ x.task = task ∧ x.program = p ∧ check.Log.Insts.CoreDefaultDefault.default = ok x.log ∧ Coins x.chunk.val [0, 0] ∧
      if id.val < geo.m.val ∧ keys.val.length = geo.m.val then x.step = .Start ∧ x.view.row = geo.to_points.val[id.val]! ∧
        bytes x.nonce.val = ofFn (O.digest (label "nonce") [bytes keys.val[id.val]!.val, le 4 (UScalar.cast .U32 id).val, bytes seed.val, bytes task.val])
      else x.step = .Failed ⦄ := by
  have ch : Coins (Array.repeat 2#usize (extension.Ext.ZERO 16#usize)).val [0, 0] := .cons coin_zero (.cons coin_zero .nil)
  have lg : ∃ l, check.Log.Insts.CoreDefaultDefault.default = ok l := ⟨_, by
    simp [check.Log.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]; rfl⟩
  obtain ⟨l, el⟩ := lg
  have fit : (if id < geo.m then ok (decide (keys.len = geo.m)) else ok false : Result Bool) =
      ok (decide (id.val < geo.m.val ∧ keys.val.length = geo.m.val)) := by
    split
    · congr 1; rw [decide_eq_decide]; scalar_tac
    · congr 1; symm; rw [decide_eq_false_iff_not]; scalar_tac
  unfold engine.Helper.new hash.digest
  simp only [fit, bind_tc_ok, decide_eq_true_eq, shows.View.of, Std.lift, own_default, shows.Fresh.of, el,
    wipe_array (inst := zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (d := 0#u8) fun _ => rfl]
  split
  · have := hrow ‹_›
    step as ⟨row, hr⟩
    simp only [vec_clone32, bind_tc_ok]
    step as ⟨own, ho⟩
    refine WP.spec_bind (hX.digest _ _ ⟨by simp [GyreHelped.Small, Array.make], by simp [GyreHelped.Small, Array.make]⟩) fun n hn => ?_
    refine (WP.spec_ok _).2 ⟨rfl, rfl, made _ _ (by simp), rfl, rfl, rfl, rfl, rfl, ch, rfl, by rw [hr, getElem!_pos], ?_⟩
    rw [hn, ← u32_to_le, getElem!_pos keys.val _ (by omega), ← ho]
    simp only [made, parts, List.map_cons, List.map_nil, to_slice_val]
    congr 2
  · simp only [bind_tc_ok]
    refine WP.spec_bind (hX.digest _ _ ⟨by simp [GyreHelped.Small, Array.make], by simp [GyreHelped.Small, Array.make]⟩) fun n hn => ?_
    exact (WP.spec_ok _).2 ⟨rfl, rfl, made _ _ (by simp), rfl, rfl, rfl, rfl, rfl, ch, rfl⟩

omit hX [Wide] X in
theorem follows_of (hP : Packs) (hD : Deals) (hC : Checks) : Follows := by
  intro _ X O hX geo g hg P α I Y w p hp id keys kid task seed hid hk e1 e2 e3
  refine ⟨Inv O w I Y, ?_, fun x y h => ⟨h.tells, round_spec hX (hP ‹_›).2.1 hD hC hg h⟩⟩
  obtain ⟨g1, g2, g3, -⟩ := hg.sizes
  have me := w.me.2
  have m2 := hg.valid.bounds.2.2.2.1
  have lp : geo.to_points.val.length = g.M := by simpa using hg.toPoints.length
  refine WP.spec_mono (new_fields hX geo id keys kid task seed p fun _ => by omega) ?_
  rintro x ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, h⟩
  rw [if_pos ⟨by omega, by simpa [g1] using congrArg List.length hk⟩] at h
  obtain ⟨s, row, nonce⟩ := h
  rw [Inv, s]
  refine ⟨⟨⟨hg.valid, f1 ▸ hid, f2 ▸ g1, by rw [f3, ← g1, ← g2, ← g3]; rfl, f4 ▸ hk, f5 ▸ e1, f6 ▸ e2, ?_, ?_⟩, ?_, f9, f7 ▸ hp⟩, rfl⟩
  · rw [nonce, hid, (strings_get hk w.me).2, e3, e2, UScalar.cast_val_eq, hid, Nat.mod_eq_of_lt (by simp; omega)]; rfl
  · rw [IsView, row, hid]; exact hg.toPoints.ofFn_get w.me
  · have := (hC ‹_›).2.1.1
    rwa [f8, WP.spec_ok] at this

omit hX [Wide] X in
theorem shaped_holds : Shaped := by
  intro _ X O hX P I geo
  refine ⟨fun x b ne => ?_, fun id keys kid task seed p no => ?_⟩
  · unfold engine.Helper.round
    rw [step_passed, bind_tc_ok]
    by_cases h1 : x.step = .Passed
    · rw [if_pos (by simpa using h1), WP.spec_ok]; simp [h1]
    rw [if_neg (by simpa using h1)]
    have e : x.dispatch I geo b = ok (.Err (if x.step = .Failed then .Step else .Rule), x) := by
      unfold engine.Helper.dispatch
      rw [step_live, bind_tc_ok]
      by_cases h2 : x.step = .Failed
      · rw [if_neg (by simp [h2]), if_pos h2, h2]
      · rw [if_pos (by simpa using h2), shape_ne, bind_tc_ok, if_pos (by rw [made]; simpa using ne.symm), if_neg h2]
    rw [e]
    simp only [bind_tc_ok, uncurry, core.result.Result.is_err, if_true, step_passed, step_failed]
    rw [if_neg (by simp), if_pos (by simp)]
    step with forget_spec I { x with step := .Failed } as ⟨x3, e1, _⟩
    simp [e1, h1]
  · refine WP.spec_mono (new_fields hX geo id keys kid task seed p fun h => absurd h no) fun x h => ?_
    have := h.2.2.2.2.2.2.2.2.2
    rwa [if_neg no] at this
end Refine.GyreHelpedBatch
