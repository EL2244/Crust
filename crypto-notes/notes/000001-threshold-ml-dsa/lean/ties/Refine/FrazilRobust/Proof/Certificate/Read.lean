import Refine.FrazilRobust.Proof.Certificate.Preface
import Refine.SeedEngine.Proof.Wide
/-! The reader of a preface. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Shelf (push_eq)
open frazil_robust.story (Story)
open frazil_robust.letter (Reader)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open Common (Bytes)

theorem number_two (b : Bytes) (i : ℕ) (h : i + 1 < b.length) : number ((b.drop i).take 2) = (b.getD i 0).val + 256 * (b.getD (i + 1) 0).val := by
  rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, number_cons, number_byte, List.getD_eq_getElem _ _ (show i < _ by omega)]
theorem position_spec (b : Slice U8) (h : b.val.length = 130) : certificate.position b ⦃ d n =>
    (bytes d.val, ident n) = ((bytes b.val).take 64, ((bytes b.val).drop 64).take 64, number (((bytes b.val).drop 128).take 2)) ⦄ := by
  have := usize_big
  obtain ⟨x0, e0, k0, l0⟩ := cast_byte b 128#usize (by simp [h])
  obtain ⟨x1, e1, k1, l1⟩ := cast_byte b 129#usize (by simp [h])
  simp only [certificate.position, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair, e0, e1]
  step as ⟨s, hs, ls⟩
  have ls : s.val.length = 64 := by simpa using ls
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ s (by simp [Slice.length, ls])) fun s' hs' => ?_
  step as ⟨u, hu, lu⟩
  have lu : u.val.length = 64 := by simpa using lu
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ u (by simp [Slice.length, lu])) fun u' hu' => ?_
  subst hs' hu'
  step as ⟨t, ht⟩
  step as ⟨n, hn⟩
  rw [ident, number_two _ _ (by simp [h]), Array.from_slice_val _ _ (by simpa using ls), Array.from_slice_val _ _ (by simpa using lu), hs, hu, hn, ht, k0, k1]
  simp [List.slice, bytes_take, bytes_drop]
theorem positions_spec (W : Words64) (b : Slice U8) (m : ℕ) (h : b.val.length = 130 * m) (hm : m < 256) : certificate.positions b ⦃ r =>
    r.val.map (fun a => (bytes a.1.val, ident a.2)) = (chunks 130 m (bytes b.val)).map fun x => (x.take 64, (x.drop 64).take 64, number ((x.drop 128).take 2)) ⦄ := by
  have := size_max W
  unfold certificate.positions certificate.positions_loop
  step as ⟨n, hn⟩
  have hn : n.val = m := by rw [hn, Slice.len_val, Slice.length, h]; simp
  refine index_loop _ (fun k (r : alloc.vec.Vec (Digest × Name)) => r.val.map (fun a => (bytes a.1.val, ident a.2)) =
    (chunks 130 k (bytes b.val)).map fun x => (x.take 64, (x.drop 64).take 64, number ((x.drop 128).take 2))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e hr
    simp only [certificate.positions_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨c, hc⟩
    step as ⟨z, hz, lz⟩
    have ez : bytes z.val = ((bytes b.val).drop (130 * i.val)).take 130 := by
      rw [hz, List.slice, bytes_take, bytes_drop, ha, show c.val - 130 * i.val = 130 by omega]
    refine spec_bind (position_spec z (by simp only [Slice.length] at lz; omega)) fun p hp => ?_
    obtain ⟨w, ew, hw⟩ := push_eq r p (by have := congrArg List.length hr; simp [chunks] at this; omega)
    simp only [ew, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hw, List.map_append, hr, chunks, chunks, List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      List.map_singleton, ← ez]
    exact congrArg (_ ++ [·]) hp
  · intro it it' r e hr
    simpa [certificate.positions_loop.body, e, hn] using hr

variable [Ext]
theorem take_step (W : Words64) (s : Story) (b : Slice U8) (r : Reader) (w : Usize) (h : r.val < b.val.length) (hw : w.val < 256) (hs : s.steps.val.length ≤ 32)
    (n : ℕ) : certificate.take_step s b r w ⦃ x s' r' => match x with
      | .Ok c => c.val < 256 ∧ r.val < r'.val ∧ r'.val ≤ b.val.length ∧ s'.steps.val.length = s.steps.val.length + 1 ∧
        stridesIn (n + 1) w.val (tale s) ((bytes b.val).drop r.val) = stridesIn n c.val (tale s') ((bytes b.val).drop r'.val)
      | .Err _ => stridesIn (n + 1) w.val (tale s) ((bytes b.val).drop r.val) = none ⦄ := by
  have := size_max W
  obtain ⟨c, r1, e1, h1, k1⟩ := number_ok W r b 1#usize h (by simp)
  replace k1 : r1.val = r.val + 1 := k1
  rw [List.drop_eq_getElem_cons (by simpa using h), stridesIn, ← k1]
  replace h1 : ((bytes b.val)[r.val]'(by simpa using h)).val = c.val := by
    rw [h1, show (1#usize).val = 1 from rfl, number_byte, List.getD_eq_getElem _ _ (by simpa using h)]
  have lc : c.val < 256 := h1 ▸ Fin.isLt _
  simp only [certificate.take_step, e1, bind_tc_ok, uncurry_apply_pair, branch_ok, h1, List.length_drop, bytes_length]
  step as ⟨i, hi⟩
  by_cases c1 : r1.val + i.val ≤ b.val.length
  swap
  · simp only [take_err r1 b i (by omega), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok, uncurry'_pair]
    exact if_neg (by omega)
  obtain ⟨u, r2, e2, h2, k2⟩ := take_ok r1 b i c1
  simp only [e2, bind_tc_ok, uncurry_apply_pair, branch_ok, alloc.vec.Vec.is_empty]
  refine spec_bind (Pₘ := fun x => x.val = if (tale s).steps = [] then 64 else (w.val * 49 + 7) / 8) ?_ fun len hl => ?_
  · by_cases z : s.steps.val = []
    · simp [z, steps_eq]
    · simpa [z, steps_eq] using SeedEngine.Proof.Wide.bytes_spec W w 49#usize (by omega) (by simp)
  rw [← hl]
  refine spec_bind (story_d s) fun d hd => ?_
  by_cases c2 : r2.val + len.val ≤ b.val.length
  swap
  · simp only [take_err r2 b len (by omega), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok, uncurry'_pair]
    exact if_neg (by omega)
  obtain ⟨v, r3, e3, h3, k3⟩ := take_ok r2 b len c2
  simp only [e3, bind_tc_ok, uncurry_apply_pair, branch_ok]
  refine spec_bind (Proof.step_spec ..) fun a ha => ?_
  obtain ⟨q, eq, hq⟩ := push_eq s.steps ⟨a, c, w⟩ (by omega)
  simp only [eq, bind_tc_ok, spec_ok, uncurry'_pair]
  refine ⟨lc, by omega, by omega, by simp [hq], ?_⟩
  rw [if_pos (by omega), List.drop_drop, List.drop_drop, k3, k2, hi, Nat.add_assoc, tale_eq { s with steps := q }, hq, List.map_append, List.map_singleton, strideOf, ha, hd, h2, h3,
    k2, hi, bytes_take, bytes_take, bytes_drop, bytes_drop]
  rfl
theorem preface_steps (W : Words64) (s : Story) (b : Slice U8) (r : Reader) (h : r.val ≤ b.val.length) (hs : s.steps.val = []) :
    certificate.take_steps s b r ⦃ g s' r' =>
      stridesIn 33 0 (tale s) ((bytes b.val).drop r.val) = if g = true ∧ r'.val = b.val.length then some (tale s') else none ⦄ := by
  have := size_max W
  have := Proof.MOST_POSITIONS_val
  unfold certificate.take_steps certificate.take_steps_loop
  refine loop.spec_decr_nat (fun x => if x.2.2.2 = true then b.val.length + 1 - x.2.1.val else 0) (fun x => if x.2.2.2 = true then
    x.2.1.val ≤ b.val.length ∧ x.1.steps.val.length ≤ 33 ∧ x.2.2.1.val < 256 ∧ stridesIn 33 0 (tale s) ((bytes b.val).drop r.val) =
      stridesIn (33 - x.1.steps.val.length) x.2.2.1.val (tale x.1) ((bytes b.val).drop x.2.1.val)
    else stridesIn 33 0 (tale s) ((bytes b.val).drop r.val) = none) _ _ _ ?_ (by simp [hs, h])
  rintro ⟨s1, r1, w, good⟩ hI
  cases good
  · simpa [certificate.take_steps_loop.body] using hI
  obtain ⟨h1, h2, h3, h4⟩ := hI
  dsimp only at h1 h2 h3 h4
  simp only [certificate.take_steps_loop.body, if_true]
  split <;> rename_i c1
  swap
  · have e : r1.val = b.val.length := by scalar_tac
    rw [e, List.drop_of_length_le (i := b.val.length) (by simp), stridesIn.eq_1] at h4
    simp [h4, e]
  have c1 : r1.val < b.val.length := by scalar_tac
  step as ⟨i, hi⟩
  split <;> rename_i c2
  swap
  · rw [show 33 - s1.steps.val.length = 0 by scalar_tac, List.drop_eq_getElem_cons (i := r1.val) (by simpa using c1)] at h4
    simp [h4, c1.ne, stridesIn]
  refine spec_bind (take_step W s1 b r1 w c1 h3 (by scalar_tac) (32 - s1.steps.val.length)) ?_
  rw [show 33 - s1.steps.val.length = 32 - s1.steps.val.length + 1 by scalar_tac] at h4
  rintro ⟨x | x, s2, r2⟩ hx
  · obtain ⟨k1, k2, k3, k4, k5⟩ := hx
    refine (spec_ok _).2 ⟨⟨k3, by dsimp only; scalar_tac, k1, ?_⟩, by simp; omega⟩
    rw [h4, k5, k4]; congr 1; omega
  · exact (spec_ok _).2 ⟨h4.trans hx, by simp; omega⟩
omit [frazil_robust.Ext] in
theorem stridesIn_le : ∀ {n w y b z}, stridesIn n w y b = some z → w < 256 →
    z.masked + z.released + z.steps.length ≤ y.masked + y.released + y.steps.length + 513 * n
  | _, _, _, [], _, h, _ => by rw [stridesIn] at h; cases h; omega
  | 0, _, _, _ :: _, _, h, _ => by simp [stridesIn] at h
  | n + 1, w, y, c :: b, z, h, hw => by
    rw [stridesIn] at h
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    have := stridesIn_le h c.isLt
    have := c.isLt
    simp only [Tale.masked, Tale.released, Tale.maskedIn, Tale.releasedIn, List.take_length] at *
    simp only [List.map_append, List.sum_append, List.length_append, List.map_singleton, List.sum_singleton, List.length_singleton] at *
    omega

set_option maxHeartbeats 800000 in
theorem prefaced_spec (W : Words64) (g : Group) (b : Slice U8) : certificate.prefaced g b ⦃ r =>
    Matches (fun a y => (tale a.1, a.2.1.val, a.2.2.1.val, bytes a.2.2.2.val) = y) r (orElse .Malformed (prefaced g (bytes b.val))) ⦄ := by
  have := size_max W
  have bad : b.val.length < 201 + 130 * ((bytes b.val).getD 200 0).val → Matches (α := Story × Usize × Usize × Digest)
      (fun a y => (tale a.1, a.2.1.val, a.2.2.1.val, bytes a.2.2.2.val) = y) (.Err .Malformed) (orElse .Malformed (prefaced g (bytes b.val))) :=
    fun h => by rw [prefaced, if_neg (by simp only [bytes_length]; omega)]; rfl
  unfold certificate.prefaced
  simp only [Story.new, bind_tc_ok]
  by_cases c : 0 + 1 ≤ b.val.length
  swap; · simp only [number_err 0#usize b 1#usize (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x1, r1, e1, h1, k1⟩ := number_ok W 0#usize b 1#usize c (by simp)
  simp only [e1, bind_tc_ok, uncurry_apply_pair, branch_ok]
  replace k1 : r1.val = 1 := k1
  by_cases c : r1.val + 1 ≤ b.val.length
  swap; · simp only [number_err r1 b 1#usize (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x2, r2, e2, h2, k2⟩ := number_ok W r1 b 1#usize c (by simp)
  simp only [e2, bind_tc_ok, uncurry_apply_pair, branch_ok]
  replace k2 : r2.val = 2 := by simp at k2; omega
  by_cases c : r2.val + 64 ≤ b.val.length
  swap; · simp only [digest_err r2 b (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x3, r3, e3, h3, k3⟩ := digest_ok r2 b c
  simp only [e3, bind_tc_ok, uncurry_apply_pair, branch_ok]
  replace k3 : r3.val = 66 := by omega
  by_cases c : r3.val + 4 ≤ b.val.length
  swap; · simp only [number_err r3 b 4#usize (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x4, r4, e4, h4, k4⟩ := number_ok W r3 b 4#usize c (by simp)
  simp only [e4, bind_tc_ok, uncurry_apply_pair, branch_ok, lift]
  replace k4 : r4.val = 70 := by simp at k4; omega
  by_cases c : r4.val + 64 ≤ b.val.length
  swap; · simp only [digest_err r4 b (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x5, r5, e5, h5, k5⟩ := digest_ok r4 b c
  simp only [e5, bind_tc_ok, uncurry_apply_pair, branch_ok]
  replace k5 : r5.val = 134 := by omega
  by_cases c : r5.val + 64 ≤ b.val.length
  swap; · simp only [digest_err r5 b (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x6, r6, e6, h6, k6⟩ := digest_ok r5 b c
  simp only [e6, bind_tc_ok, uncurry_apply_pair, branch_ok]
  replace k6 : r6.val = 198 := by omega
  by_cases c : r6.val + 2 ≤ b.val.length
  swap; · simp only [number_err r6 b 2#usize (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x7, r7, e7, h7, k7⟩ := number_ok W r6 b 2#usize c (by simp)
  simp only [e7, bind_tc_ok, uncurry_apply_pair, branch_ok]
  replace k7 : r7.val = 200 := by simp at k7; omega
  by_cases c : r7.val + 1 ≤ b.val.length
  swap; · simp only [number_err r7 b 1#usize (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x8, r8, e8, h8, k8⟩ := number_ok W r7 b 1#usize c (by simp)
  simp only [e8, bind_tc_ok, uncurry_apply_pair, branch_ok]
  replace k8 : r8.val = 201 := by simp at k8; omega
  simp only [UScalar.ofNatCore_val_eq, number_byte, k1, k2, k3, k4, k5, k6, k7] at h1 h2 h3 h4 h5 h6 h7 h8
  have hS : (UScalar.cast .U32 x4).val = x4.val := by rw [UScalar.cast_val_eq, h4]; exact Nat.mod_eq_of_lt (number_part 4 _)
  have l8 : x8.val < 256 := h8 ▸ Fin.isLt _
  step as ⟨i, hi⟩
  by_cases c : r8.val + i.val ≤ b.val.length
  swap; · simp only [take_err r8 b i (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x9, r9, e9, h9, k9⟩ := take_ok r8 b i c
  simp only [e9, bind_tc_ok, uncurry_apply_pair, branch_ok]
  refine spec_bind (positions_spec W x9 x8.val (by simp [h9]; omega) l8) fun ps hps => ?_
  have lp : ps.val.length = x8.val := by simpa [chunks] using congrArg List.length hps
  refine spec_bind (Proof.list_spec g _ x5 _ ps.deref W (by simp; omega)) fun a ha => spec_bind (preface_steps W _ b r9 (by omega) rfl) ?_
  rintro ⟨good, s, r10⟩ hs
  have el : (chunks 130 x8.val (bytes x9.val)).map (fun x => (x.take 64, (x.drop 64).take 64, number ((x.drop 128).take 2))) =
      (List.range x8.val).map fun i => (((bytes b.val).drop (201 + 130 * i)).take 64, ((bytes b.val).drop (265 + 130 * i)).take 64,
        number (((bytes b.val).drop (329 + 130 * i)).take 2)) := by
    rw [chunks, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have : j < x8.val := List.mem_range.1 hj
    simp only [Function.comp, h9, bytes_take, bytes_drop, part_take _ (130 * j) 130 i.val (by omega), part_take _ 64 64 130 (by omega),
      part_take _ 128 2 130 (by omega), List.take_take, List.drop_drop, k8]
    rw [show 201 + 130 * j + 64 = 265 + 130 * j by omega, show 201 + 130 * j + 128 = 329 + 130 * j by omega]
    rfl
  rw [deref_val, hps, el, hS, h4, h5, ident] at ha
  simp only [uncurry'_pair, tale_eq, ha, k9, k8, hi, h6, h7, bytes_take, bytes_drop] at hs
  have ep : prefaced g (bytes b.val) = if x1.val ≤ 1 ∧ good = true ∧ r10.val = b.val.length then some (tale s, x1.val, x2.val, bytes x3.val) else none := by
    simp only [prefaced, ← h1, ← h2, ← h8, bytes_length, show 201 + 130 * x8.val ≤ b.val.length by omega, true_and]
    erw [hs]
    by_cases c1 : x1.val ≤ 1 <;> by_cases c2 : good = true ∧ r10.val = b.val.length <;>
      simp only [c1, c2, if_true, if_false, and_self, true_and, false_and, Option.map_some, Option.map_none, h3, bytes_take, bytes_drop]
    rfl
  rw [ep]
  simp only [uncurry_apply_pair, end_eq]
  cases good
  · simp [Matches, orElse]
  by_cases c2 : r10.val = b.val.length
  · by_cases c1 : x1.val ≤ 1
    · simp [c1, c2, Matches, orElse, show ¬ 1 < x1.val by omega]
    · simp [c1, c2, Matches, orElse, show 1 < x1.val by omega]
  · simp [c2, Matches, orElse]

end Refine.FrazilRobust.Proof
