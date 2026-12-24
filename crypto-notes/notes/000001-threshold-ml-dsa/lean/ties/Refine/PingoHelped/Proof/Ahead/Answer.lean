import Refine.PingoHelped.Proof.Ahead.Respond
import Refine.Pingo.Proof.Steps.Commit.Loops
/-! # Helpers ahead: Answer -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open Refine.Pingo.An
variable {Γ : Family}

theorem wrap_val {T : Type} (s : Slice T) : (alloc.vec.Vec.deref ⟨s⟩).val = s.val := by rw [deref_val, vec_mk_val]
theorem named_own (l : String) (h : l ∈ ["pingo/helped-key-p", "pingo/helped-key-l", "pingo/helped-pad-p", "pingo/helped-pad-l"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem set_own {R : Type} [AddMonoid R] (n j : ℕ) (g : ℕ → R) (x : R) :
    ((range n).map g).set j (g j + x) = (range n).map fun i => g i + if i = j then x else 0 := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  rw [List.getElem_set]
  split
  · subst i; simp
  · rename_i ne; simp [Ne.symm ne]
theorem own_p {v : alloc.vec.Vec field.Fe} {n} {g : ℕ → F} (h : Holds v.val ((range n).map g)) (j : Usize) {y x} (hy : Is y (g j.val + x)) :
    Holds (v.set j y).slice.val ((range n).map fun i => g i + if i = j.val then x else 0) := by
  show Holds (v.set j y).val _
  rw [← set_own n _, alloc.vec.Vec.set_val_eq]
  exact ⟨fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h.1 x) (· ▸ hy.1), by rw [List.map_set, h.2, hy.2]⟩
theorem own_l {τ : Tower} {v : alloc.vec.Vec binary.Big} {n} {g : ℕ → τ.E} (h : HoldsL τ v.val ((range n).map g)) (j : Usize) {y x}
    (hy : bigVal τ y = g j.val + x) : HoldsL τ (v.set j y).slice.val ((range n).map fun i => g i + if i = j.val then x else 0) := by
  show List.map _ (v.set j y).val = _
  rw [← set_own n _, alloc.vec.Vec.set_val_eq, List.map_set, h, hy]

variable [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live) {p s} (h : Stands key H O live p s)
include c h
theorem answer_step (x : Slice U8) : Runs (blocks.Pool.answer p x) (Holder.blocking (fun r _ => r) H.answer (bytes x.val) s) (Gave (Stands key H O live)) := by
  unfold blocks.Pool.answer
  rw [Cm.arc, bind_tc_ok, h.1]
  obtain ⟨ready, e⟩ | e : (∃ a, p.stage = .Ready a) ∨ ∀ a, p.stage ≠ .Ready a := by cases p.stage <;> simp
  swap
  · have := unready h e (fun r _ => r) H.answer (bytes x.val)
    cases e' : p.stage <;> first | exact this | exact (e _ e').elim
  obtain ⟨y, rfl, hs⟩ := h.ready e
  rw [e]
  refine block_frame h.1 h.2.1 hs x _ _ (fun a q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q r s hb l es ls hu hr hused
  have hq : bytes q.pool.pid.val = y.x.pid := hr.2.1.1
  have ht : bytes q.tr.val = y.tr := hr.2.2.1
  have lq : q.pool.blocks.val.length = H.Z.series * H.Z.blocks := hr.lengths.1
  have sg : H.K.j.val < Γ.row.active := hr.1
  obtain ⟨-, -, -, z4, -, z6, -⟩ := h.2.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize y.x.blocks[b.val]! = v at hu ⊢
  cases u <;> cases v <;> first | exact hu.elim | exact Runs.ok rfl | skip
  rename_i o view ct nonce
  obtain ⟨rfl, rfl, hn, ho⟩ := hu
  have hw := c.c.words; have mx := hw.max; have f := c.c.facts; have pl := c.place; have rg := c.rigged h.2.1
  simp only [Holder.answer, run_bind, run_get, Option.bind_eq_bind, Option.bind_some]
  refine (field_reads l).bind (fun e r1 ε s1 _ he l1 q1 => ?_) fun e r' _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind]
  refine (take_reads l1 32#usize).bind (fun w r2 _ s2 _ ⟨hw1, lw⟩ l2 q2 => ?_) fun e r' _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst hw1
  replace lw : w.val.length = 32 := by simpa using lw
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_done]
  refine Runs.step (spec_mono (decode_spec H.τ w lw.ge) fun other hot => ?_)
  rw [List.take_of_length_le (by simp [lw])] at hot
  refine Runs.step (spec_mono (done_spec l2) ?_)
  rintro _ rfl
  split_ifs with hs0
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst hs0
  have sl : s.length = 64 := by
    have a := take_length q2
    rw [element', run_bind, run_take] at q1
    split at q1
    · simp only [Option.bind_eq_bind, Option.bind_some, run_orElse] at q1
      rcases g : getF (s.take 32) with _ | v <;> rw [g] at q1 <;> cases q1
      rw [run_take] at q2
      split at q2 <;> simp at q2
      simp at *; omega
    · cases q1
  simp only [branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, run_bind, run_orElse, parts_eq', lift, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  refine Runs.step ?_; step as ⟨t, ht1⟩
  have et : bytes t.val = s := by rw [es, ht1]; simp [bytes, List.map_drop]
  refine Runs.step ?_; step with last_view_spec hw o.vw t (by rw [← sl, ← et]; simp) as ⟨vw, hv⟩
  rw [et] at hv
  have hp := c.c.isKey.pairs.1
  have lp : key.pairs.val.length = Γ.row.T := by simpa using congrArg List.length hp
  refine Runs.step ?_; step as ⟨seed, hsd⟩
  have es' : bytes seed.val = H.K.pair H.K.j := by
    have := congrArg (·[H.K.j.val]!) hp
    simp only [getElem!_pos (key.pairs.val.map (bytes ·.val)) H.K.j.val (by simp [lp]), ofFn_bang, List.getElem_map] at this
    rw [hsd]; simpa only [pl] using this
  refine Runs.step (spec_mono c.c.party_spec fun i hi => ?_)
  replace hi : i.val = H.party := hi
  have i25 : i.val < 25 := hi ▸ c.c.isKey.group.party_lt _
  refine Runs.step ?_; step as ⟨al, hal⟩
  have flow (l : String) : seeded l (bytes seed.val) al.val (bytes vw.to_slice.val) = H.K.ofPair l (lastView (bytes o.vw.val) s) H.K.j := by
    rw [es', to_slice_val, hv, Refine.Pingo.Signer.ofPair, Finset.pair_eq_singleton, word, Finset.sum_singleton, hal, Nat.shiftLeft_eq, Nat.one_mul, hi,
      Nat.mod_eq_of_lt (by rw [← hi]; exact (Nat.pow_lt_pow_right (by norm_num) i25).trans (by simp [U64.size, U64.numBits]))]
    rfl
  refine Runs.step (spec_mono (one_spec (named_own "pingo/helped-key-p" (by simp)) seed al vw.to_slice) fun s2 h2 => ?_)
  refine Runs.step (spec_mono (field_spec s2 h2) ?_)
  rintro ⟨xi, _⟩ ⟨hxi, -⟩
  refine Runs.step (spec_mono (one_spec (named_own "pingo/helped-key-l" (by simp)) seed al vw.to_slice) fun s4 h4 => ?_)
  refine Runs.step (spec_mono (big_spec H.τ h4) ?_)
  rintro ⟨xl, _⟩ ⟨hxl, -⟩
  rw [flow] at hxi hxl
  refine Runs.step (spec_mono (toward_spec c h.2.1 sg o.own ho he other) ?_)
  rintro ⟨prime, twin⟩ ⟨h1, h2⟩
  have l1 : prime.val.val.length = Γ.row.active := by simpa using h1.length
  have l2 : twin.val.val.length = Γ.row.active := by simpa using congrArg List.length h2
  simp only [uncurry_apply_pair]
  refine Runs.step ?_; step as ⟨f0, g0⟩
  refine Runs.step ?_; step with add_is (holds_bang h1 (by omega) g0) hxi as ⟨f2, g2⟩
  refine Runs.step ?_; step as ⟨pr, _, hb1⟩
  obtain ⟨_, back⟩ := pr
  obtain rfl : back = _ := hb1
  simp only [uncurry_apply_pair]
  refine Runs.step ?_; step as ⟨b2, g3⟩
  refine Runs.step ?_; step with plus_spec H.τ as ⟨b4, g4⟩
  refine Runs.step ?_; step as ⟨pr, _, hb2⟩
  obtain ⟨_, back1⟩ := pr
  obtain rfl : back1 = _ := hb2
  simp only [uncurry_apply_pair]
  rw [pl, show ((range Γ.row.active).map _)[H.K.j.val]! = _ from by rw [getElem!_pos _ _ (by simpa using sg), List.getElem_map, List.getElem_range]] at g2
  rw [holdsL_at h2 (by omega) g3, hxl, pl, List.getD_eq_getElem _ _ (by simpa using sg), List.getElem_map, List.getElem_range] at g4
  have k1 := own_p h1 key.place (pl.symm ▸ g2)
  have k2 := own_l h2 key.place (pl.symm ▸ g4)
  rw [pl] at k1 k2
  rw [hot] at k2
  refine Runs.step (spec_mono (staged_spec vw 1#u8) fun v4 e4 => ?_)
  refine Runs.step (spec_mono (pad_spec rg (t := blocks.PAD) (by unfold blocks.PAD; exact named_own "pingo/helped-pad-p" (by simp)) p.z.signers (by omega) _ _ k1)
    fun s7 e7 => ?_)
  refine Runs.step (spec_mono (staged_spec vw 1#u8) fun v7 e5 => ?_)
  refine Runs.step (spec_mono (pad_big_spec rg (t := blocks.TWIN) (by unfold blocks.TWIN; exact named_own "pingo/helped-pad-l" (by simp)) p.z.signers (by omega) _ _ k2)
    fun s10 e10 => ?_)
  rw [deref_val, e4, hv, z6, show byte 1#u8 = 1 from rfl] at e7
  rw [deref_val, e5, hv, z6, show byte 1#u8 = 1 from rfl] at e10
  have n7 : s7.val.length = Γ.row.active := by simpa [padded] using e7.length
  have n10 : s10.val.length = Γ.row.active := by simpa [paddedL] using congrArg List.length e10
  refine Runs.step ?_; step as ⟨i1, _⟩
  have resp : names.RESPONSE ⦃ i => i.val = 3680 ⦄ := by unfold names.RESPONSE; step*
  refine Runs.step ?_; step with resp as ⟨i2, _⟩
  refine Runs.step ?_; step as ⟨i3, _⟩
  refine Runs.step (spec_mono (write_spec hw _ ((wrap_val s7).symm ▸ e7) (by rw [← e7.length]; omega)) fun v12 e12 => ?_)
  have n12 : v12.val.length = 32 * Γ.row.active := by
    rw [← bytes_length, e12, Nm.flat_length putF 32 (fun _ => le_length ..), ← e7.length, n7]
  refine Runs.step ?_
  step with extend_spec (alloc.vec.Vec.with_capacity U8 i3) v12.deref (by simp [alloc.vec.Vec.with_capacity]) as ⟨o1, eo1⟩
  have eo1 : o1.val = v12.val := by simpa [alloc.vec.Vec.with_capacity] using eo1
  refine Runs.step (spec_mono (write_big_spec hw H.τ _ ((wrap_val s10).symm ▸ e10) o1 (by rw [← e10]; simp [eo1]; omega)) fun o2 eo2 => ?_)
  have n2 : o2.val.length = 64 * Γ.row.active := by
    rw [← bytes_length, eo2, List.length_append, Nm.flat_length H.τ.put 32 (fun _ => le_length ..), bytes_length, eo1, n12, ← e10, List.length_map, n10]; omega
  refine Runs.step (spec_mono (turn_zero c) fun r4 h4 => ?_)
  have tn := c.c.isKey.turns.2 0 (by rw [c.active.2.2.2]; omega)
  rcases hp4 : H.K.part 0 with _ | part <;> rw [hp4] at h4 <;> rcases r4 with tu | e4 <;> first | exact h4.elim | skip
  · cases h4
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [show key.turns.val[0]! = some tu by rw [List.getElem!_eq_getElem?_getD, show key.turns.val[0]? = _ from h4]; rfl, show H.key.part 0 = _ from hp4] at tn
  simp only [branch_ok, bind_tc_ok, Option.elim_some]
  refine Runs.some ?_
  step with plain_response_spec o.hash tu.share.deref o.nonce.val.deref (u := part.1) (y := nonce) (by rw [deref_val]; exact ⟨tn.1, tn.2.1, tn.2.2.1⟩) (by rw [deref_val]; exact hn) as ⟨z1, a1⟩
  step with add_masks_spec rg pl f.2.1 vw z1.val.slice a1 as ⟨z2, a2⟩
  refine spec_bind c.c.party_spec fun i4 hi4 => ?_
  step with lock_spec hw H.τ vw i4 hxi xl as ⟨s18, a3⟩
  obtain ⟨⟨_, z3⟩, e3, a4⟩ := spec_imp_exists (shift_five z2 a2 a3 true)
  replace a4 : Five z3.val _ := a4
  rw [if_pos rfl, hxl, hv, show i4.val = H.party from hi4, add_right_comm] at a4
  simp only [e3, bind_tc_ok, uncurry_apply_pair]
  step with add_response_spec hw (alloc.vec.Vec.deref ⟨z3⟩) ((wrap_val z3).symm ▸ a4) o2 (by simp only [alloc.vec.Vec.length]; omega) as ⟨o3, eo3⟩
  refine ⟨o3, .Used, q.pool.blocks, rfl, ?_, ?_, trivial⟩
  · rw [eo3, eo2, eo1, e12]
    rfl
  · rw [← (List.getElem?_eq_some_iff.1 hused).2, List.set_getElem_self]

end Refine.PingoHelped.Ahead
