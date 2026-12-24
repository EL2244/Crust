import Refine.Ogive.Proof.Bytes.Wipe
import Refine.Mldsa.Proof.VerifyBase
/-! # The decoder of a List request -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Poly SignedPoly AllRed)
open Rime.Tie (vz In)
variable [X : ogive.Ext] {φ : Fns}

/-- The ranges of a request that decodes. -/
structure Asked.Fits (a : Asked) : Prop where
  (set : a.set < 2 ^ 16) (approvers : a.approvers < 2 ^ 16) (slots : a.slots < 256) (ctx : a.ctx.length < 256)
  (places : 1 ≤ a.attempts.length ∧ a.attempts.length ≤ 64)
omit X in
theorem readList_fits {b : Bytes} {a : Asked} (h : readList b = .ok a) : a.Fits ∧ a.msg.length ≤ b.length := by
  unfold readList at h
  by_cases c : 22 ≤ b.length
  swap
  · rw [need_neg c] at h; cases h
  rw [need_pos c, step_ok] at h
  dsimp only at h
  generalize hp : (1 ≤ _ ∧ _ ≤ 64 ∧ _ ∧ _) = p at h
  by_cases c' : p
  swap
  · rw [need_neg c'] at h; cases h
  rw [need_pos c', step_ok, step_pure] at h
  obtain rfl := Except.ok.inj h
  subst hp
  refine ⟨⟨num_lt b 16 2, num_lt b 18 2, num_lt b 20 1, ?_, by simpa using ⟨c'.1, c'.2.1⟩⟩, by simp⟩
  exact lt_of_le_of_lt (List.length_take_le ..) (num_lt b _ 1)
namespace Lists
theorem put_names_spec (b : Slice U8) (a n : Usize) (out : alloc.vec.Vec (Array U8 16#usize)) (h : a.val + 16 * n.val ≤ b.length)
    (hn : n.val < 256) (ho : out.val.length ≤ 1) : list.put_names b a n out ⦃ r =>
      r.val.map (bytes ·.val) = out.val.map (bytes ·.val) ++ upTo n.val fun m => part (bytes b.val) (a.val + 16 * m) 16 ⦄ := by
  have big := b.property; have := usize_big
  simp only [Slice.length] at h
  unfold list.put_names list.put_names_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec (Array U8 16#usize)) =>
    r.val.map (bytes ·.val) = out.val.map (bytes ·.val) ++ upTo k fun m => part (bytes b.val) (a.val + 16 * m) 16) _ _ _ _ (by simp)
    (by simp [upTo]) ?_ ?_
  · intro k it it' v hk e hv
    have lv : v.val.length ≤ 1 + k.val := by have := congrArg List.length hv; simp at this; omega
    simp only [list.put_names_loop.body, e, bind_tc_ok, lift, Array.to_slice_mut]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨s1, hs1, hs1'⟩
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ s1 (by simp [hs1']; omega)) fun s2 hs2 => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, List.map_append, hv, upTo_succ, List.append_assoc, List.map_singleton,
      Array.from_slice_val _ _ (by rw [hs2]; simp only [Slice.length] at hs1'; rw [hs1']; simp; omega), hs2, hs1, slice_part, bytes_part]
    congr 4 <;> omega
  · intro it it' v e hv
    simp only [list.put_names_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem entries_spec (b : Slice U8) (pools : Slice (Array U8 16#usize)) (a n : Usize) (h : a.val + 3 * n.val ≤ b.length) (hn : n.val ≤ 64) :
    list.read_attempts_loop ⟨0#usize, n⟩ b pools (alloc.vec.Vec.new _) a true ⦃ v fine =>
      (fine = true ↔ ∀ k < n.val, num (bytes b.val) (a.val + 3 * k) 1 < pools.val.length) ∧
      (fine = true → v.val.map (fun y => (bytes y.1.val, y.2.val)) = upTo n.val fun k =>
        ((pools.val.map (bytes ·.val))[num (bytes b.val) (a.val + 3 * k) 1]!, num (bytes b.val) (a.val + 1 + 3 * k) 2)) ⦄ := by
  have big := b.property; have := usize_big
  simp only [Slice.length] at h
  unfold list.read_attempts_loop
  refine index_loop _ (fun m (r : alloc.vec.Vec (Array U8 16#usize × U16) × Bool) => r.1.val.length ≤ m ∧
      (r.2 = true ↔ ∀ k < m, num (bytes b.val) (a.val + 3 * k) 1 < pools.val.length) ∧
      (r.2 = true → r.1.val.map (fun y => (bytes y.1.val, y.2.val)) = upTo m fun k =>
        ((pools.val.map (bytes ·.val))[num (bytes b.val) (a.val + 3 * k) 1]!, num (bytes b.val) (a.val + 1 + 3 * k) 2))) _ _ _ _ (by simp)
    (by simp [upTo]) ?_ ?_
  · rintro k it it' ⟨v, fine⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [list.read_attempts_loop.body, e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    refine spec_bind (Refine.Mldsa.Verifier.slice_read b i1 (by omega)) fun u hu => ?_
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    refine spec_bind (Refine.Mldsa.Verifier.slice_read b i5 (by omega)) fun u1 hu1 => ?_
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    refine spec_bind (Refine.Mldsa.Verifier.slice_read b i9 (by omega)) fun u2 hu2 => ?_
    have e1 : (core.convert.num.FromUsizeU8.from u).val = num (bytes b.val) (a.val + 3 * k.val) 1 := by
      rw [num_one _ (by omega), ← show i1.val = a.val + 3 * k.val by omega, ← hu]; simp
    have e2 : (core.num.U16.from_le_bytes (Array.make 2#usize [u1, u2])).val = num (bytes b.val) (a.val + 1 + 3 * k.val) 2 := by
      rw [u16_from_le, num_two _ (by omega), hu1, hu2, show i5.val = a.val + 1 + 3 * k.val by omega,
        show i9.val = a.val + 1 + 3 * k.val + 1 by omega]; rfl
    split
    · rename_i c
      replace c : (core.convert.num.FromUsizeU8.from u).val < pools.val.length := by simpa using c
      step as ⟨p, hp⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, by rw [hw]; simpa using h1, ?_, fun f => ?_⟩
      · rw [h2, Nat.forall_lt_succ_right, ← e1]; exact (and_iff_left c).symm
      · rw [hw, List.map_append, h3 f, upTo_succ, List.map_singleton, e2, hp, ← e1]
        rw [getElem!_pos _ _ (by simpa using c), List.getElem_map]
    · rename_i c
      replace c : ¬ (core.convert.num.FromUsizeU8.from u).val < pools.val.length := by simpa using c
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, ⟨by simp, fun k' => (c (e1 ▸ k' _ (by omega))).elim⟩, by simp⟩
  · rintro it it' ⟨v, fine⟩ e hv
    simp only [list.read_attempts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv.2⟩
theorem read_attempts_spec {r : pack.Reader} {a : ℕ} (hr : At r a .Malformed) (b : Slice U8) (ha : a ≤ b.length)
    (pools : Slice (Array U8 16#usize)) : list.read_attempts r b pools ⦃ x r' => let L := num (bytes b.val) a 1
      if 1 ≤ L ∧ L ≤ 64 ∧ a + 1 + 3 * L ≤ b.length ∧ ∀ k < L, num (bytes b.val) (a + 1 + 3 * k) 1 < pools.val.length then
        ∃ v, x = .Ok v ∧ At r' (a + 1 + 3 * L) .Malformed ∧ v.val.map (fun y => (bytes y.1.val, y.2.val)) = upTo L fun k =>
          ((pools.val.map (bytes ·.val))[num (bytes b.val) (a + 1 + 3 * k) 1]!, num (bytes b.val) (a + 2 + 3 * k) 2)
      else x = .Err .Malformed ⦄ := by
  unfold list.read_attempts
  by_cases c : a + 1 ≤ b.length
  swap
  · rw [byte_err hr b ha c]
    simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_err, residual_err]
    exact (spec_ok _).2 (by simp only [uncurry'_pair]; rw [if_neg (by omega)]; trivial)
  refine spec_bind (byte_ok hr b c) ?_
  rintro ⟨_, r2⟩ ⟨⟨v, rfl, hv⟩, h2⟩
  simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_ok, lift]
  generalize hn : core.convert.num.FromUsizeU8.from v = n
  replace hn : n.val = num (bytes b.val) a 1 := by rw [← hn, ← hv]; simp
  have e64 : params.PLACES.val = 64 := by unfold params.PLACES; rfl
  rw [← hn]
  split
  · exact (spec_ok _).2 (by simp only [uncurry'_pair]; rw [if_neg (by scalar_tac)]; trivial)
  split
  · exact (spec_ok _).2 (by simp only [uncurry'_pair]; rw [if_neg (by scalar_tac)]; trivial)
  have n1 : 1 ≤ n.val ∧ n.val ≤ 64 := by scalar_tac
  step as ⟨i, hi⟩
  by_cases c3 : a + 1 + i.val ≤ b.length
  swap
  · rw [skip_err h2 b i c c3]
    simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_err, residual_err]
    exact (spec_ok _).2 (by simp only [uncurry'_pair]; rw [if_neg (by omega)]; trivial)
  refine spec_bind (skip_ok h2 b i c3) ?_
  rintro ⟨_, r4⟩ ⟨⟨w, rfl, hw⟩, h4⟩
  simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_ok]
  refine spec_bind (entries_spec b pools w n (by omega) n1.2) ?_
  rintro ⟨out, fine⟩ ⟨f1, f2⟩
  rw [hw] at f1 f2
  simp only [Std.uncurry_apply_pair] at f1 f2 ⊢
  split
  · rename_i f
    refine (spec_ok _).2 ?_
    simp only [uncurry'_pair]
    rw [if_pos ⟨n1.1, n1.2, by omega, f1.1 f⟩]
    exact ⟨_, rfl, hi ▸ h4, f2 f⟩
  · rename_i f
    exact (spec_ok _).2 (by simp only [uncurry'_pair]; rw [if_neg fun k => f (f1.2 k.2.2.2)]; trivial)
end Lists
theorem read_list_spec (b : Slice U8) : list.read_list b ⦃ r => Gave IsAsked r (readList (bytes b.val)) ⦄ := by
  have short (h : ¬ 22 ≤ b.length) : Gave IsAsked (.Err .Malformed) (readList (bytes b.val)) := by
    unfold readList; rw [need_neg (by simpa using h)]; rfl
  unfold list.read_list
  refine spec_bind (reader_new _) fun r h0 => ?_
  by_cases c : 0 + (16#usize).val ≤ b.length
  swap
  · rw [array_err h0 b _ (by simp) c]; simpa using short (by simp at c ⊢; omega)
  refine spec_bind (array_ok h0 b _ c) ?_
  rintro ⟨_, r2⟩ ⟨⟨pool, rfl, e1⟩, h2⟩
  replace h2 : At r2 16 .Malformed := h2
  replace c : 16 ≤ b.length := c
  simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_ok]
  by_cases c1 : 16 + 2 ≤ b.length
  swap
  · rw [word_err h2 b c c1]; simpa using short (by omega)
  refine spec_bind (word_ok h2 b c1) ?_
  rintro ⟨_, r4⟩ ⟨⟨set, rfl, e2⟩, h4⟩
  simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_ok]
  by_cases c2 : 16 + 2 + 2 ≤ b.length
  swap
  · rw [word_err h4 b c1 c2]; simpa using short (by omega)
  refine spec_bind (word_ok h4 b c2) ?_
  rintro ⟨_, r6⟩ ⟨⟨app, rfl, e3⟩, h6⟩
  simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_ok]
  by_cases c3 : 16 + 2 + 2 + 1 ≤ b.length
  swap
  · rw [byte_err h6 b c2 c3]; simpa using short (by omega)
  refine spec_bind (byte_ok h6 b c3) ?_
  rintro ⟨_, r8⟩ ⟨⟨sl, rfl, e4⟩, h8⟩
  simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_ok, lift]
  by_cases c4 : 16 + 2 + 2 + 1 + 1 ≤ b.length
  swap
  · rw [byte_err h8 b c3 c4]; simpa using short (by omega)
  refine spec_bind (byte_ok h8 b c4) ?_
  rintro ⟨_, r10⟩ ⟨⟨fu, rfl, e5⟩, h10⟩
  simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_ok]
  generalize hn : core.convert.num.FromUsizeU8.from fu = n
  replace hn : n.val = num (bytes b.val) 21 1 := by rw [← hn, ← e5]; simp
  have n256 : n.val < 256 := hn ▸ num_lt _ _ 1
  replace h10 : At r10 22 .Malformed := h10
  replace c4 : 22 ≤ b.length := c4
  have lb : (bytes b.val).length = b.length := by simp
  unfold readList
  rw [need_pos (by omega), step_ok, ← hn]
  dsimp only
  step as ⟨i, hi⟩
  by_cases c5 : 22 + i.val ≤ b.length
  swap
  · rw [skip_err h10 b i c4 c5, need_neg (by omega)]; simp [why]
  refine spec_bind (skip_ok h10 b i c5) ?_
  rintro ⟨_, r12⟩ ⟨⟨w, rfl, e6⟩, h12⟩
  simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_ok]
  refine spec_bind (Lists.put_names_spec b w n _ (by omega) n256 (by simp [alloc.slice.Slice.into_vec])) fun names e7 => ?_
  have e8 : names.deref.val.map (bytes ·.val) = (bytes b.val).take 16 :: upTo n.val fun m => part (bytes b.val) (22 + 16 * m) 16 := by
    rw [deref_val, e7, e6, ← bytes_take]; simp [alloc.slice.Slice.into_vec, e1, Fips204.part]
  have l8 := congrArg List.length e8
  rw [List.length_map] at l8
  refine spec_bind (Lists.read_attempts_spec h12 b c5 names.deref) ?_
  rintro ⟨x, r14⟩ h14
  simp only [uncurry'_pair, Std.uncurry_apply_pair] at h14 ⊢
  rw [e8, l8, hi] at h14
  split at h14
  swap
  · rename_i k
    subst h14
    rw [need_neg fun k' => k ⟨k'.1, k'.2.1, by omega, k'.2.2.2⟩]; simp [why]
  rename_i k
  obtain ⟨att, rfl, h14, e9⟩ := h14
  simp only [bind_tc_ok, branch_ok]
  generalize 22 + 16 * n.val + 1 + 3 * num (bytes b.val) (22 + 16 * n.val) 1 = e at *
  by_cases c6 : e + 1 ≤ b.length
  swap
  · rw [byte_err h14 b k.2.2.1 c6, need_neg (by omega)]; simp [why]
  refine spec_bind (byte_ok h14 b c6) ?_
  rintro ⟨_, r16⟩ ⟨⟨ln, rfl, e10⟩, h16⟩
  simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_ok]
  generalize hm : core.convert.num.FromUsizeU8.from ln = m
  replace hm : m.val = num (bytes b.val) e 1 := by rw [← hm, ← e10]; simp
  by_cases c7 : e + 1 + m.val ≤ b.length
  swap
  · rw [take_err h16 b m c6 c7, need_neg (by omega)]; simp [why]
  refine spec_bind (take_ok h16 b m c7) ?_
  rintro ⟨_, r18⟩ ⟨⟨ctx, rfl, e11⟩, h18⟩
  simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_ok]
  refine spec_bind (rest_ok h18 b c7) ?_
  rintro ⟨_, r20⟩ ⟨⟨msg, rfl, e12⟩, -⟩
  simp only [Std.uncurry_apply_pair, bind_tc_ok, branch_ok]
  rw [need_pos ⟨k.1, k.2.1, by omega, k.2.2.2⟩]
  refine (spec_ok _).2 ⟨e2, e3, ?_, ?_, ?_, ?_, e9⟩
  · rw [Same, e11, bytes_part, hm]
  · rw [Same, e12, bytes_drop, hm]
  · rw [e1, ← bytes_take]; rfl
  · simpa using e4
theorem asked_places_spec {x a} (h : IsAsked x a) : list.Asked.places x ⦃ n => n.val = a.attempts.length ⦄ := by
  unfold list.Asked.places
  rw [spec_ok, ← h.2.2.2.2.2.2]; simp
end Refine.Ogive
