import Refine.RimeEarned.Proof.Groups.Run.Packs
/-! # The record of a run, and sums modulo q -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn
theorem add_all_call (t y : Slice Poly) {X Y : ℕ → ℤ} (ht : Words 8 t.val fun p => X p % q) (hy : Words 8 y.val Y) (hq : ∀ p < 2048, Y p < q)
    (up : Bool) (s : ℤ) (hs : s = if up then 1 else -1) : groups.run.add_all t y up ⦃ r => Words 8 r.val fun p => (X p + s * Y p) % q ⦄ := by
  have ry := (red_iff hy).2 hq
  unfold groups.run.add_all groups.run.add_all_loop
  refine index_loop _ (fun k (r : Slice Poly × Bool) => r.2 = up ∧ r.1.val.length = 8 ∧ ∀ m < 8, ∀ c < 256, (((r.1.val[m]!).val[c]!).val : ℤ) =
    (if m < k then X (256 * m + c) + s * Y (256 * m + c) else X (256 * m + c)) % q) _ _ _ _ (by simp)
    ⟨rfl, ht.1, fun m hm c hc => by simpa using words_get ht hm hc⟩ ?_ ?_
  · rintro j it it' ⟨r, u⟩ hj e ⟨rfl, a1, a2⟩
    have hj : j.val < 8 := by simpa [ht.1] using hj
    dsimp only at a1 a2
    unfold groups.run.add_all_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs with z
    all_goals
      step as ⟨a, back, ha, hback⟩
      have ha : a = r.val[j.val]! := by rw [ha, getElem!_pos r.val _ (by omega)]
      refine spec_bind (slice_index y j (by rw [hy.1]; exact hj)) fun b hb => ?_
    · refine spec_bind (Mldsa.add_assign_spec a b (ha ▸ red_of (a2 _ hj)) (hb ▸ ry.2 _ hj)) fun w hw => (spec_ok _).2
        ⟨_, rfl, z.symm, by simp [hback, a1], ?_⟩
      rw [hback, Slice.set_val_eq]
      exact moved hj a1 hy a2 w hw.1 fun c hc => by rw [hw.2, ha, hb, hs, if_pos z]; simp
    · refine spec_bind (Mldsa.sub_assign_spec a b (ha ▸ red_of (a2 _ hj)) (hb ▸ ry.2 _ hj)) fun w hw => (spec_ok _).2
        ⟨_, rfl, by simpa using z, by simp [hback, a1], ?_⟩
      rw [hback, Slice.set_val_eq]
      exact moved hj a1 hy a2 w hw.1 fun c hc => by rw [hw.2, ha, hb, hs, if_neg z]; simp [sub_eq_add_neg]
  · rintro it it' ⟨r, u⟩ e ⟨-, a1, a2⟩
    unfold groups.run.add_all_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, words_of a1 fun m hm c hc => by rw [a2 m hm c hc, if_pos (by simpa [ht.1] using hm)]⟩
theorem add_opening_call (sid) (j : Usize) (hj : j.val < 64) (com op : Slice U8) (ho : 5888 ≤ op.val.length) (t : Slice Poly) {X : ℕ → ℤ}
    (ht : Words 8 t.val fun p => X p % q) : groups.public.add_opening sid j com op t ⦃ b r =>
      (b = true ↔ commitment (bytes sid.val) j.val (bytes op.val) = bytes com.val ∧ ∀ p < 2048, unpacked 23 (bytes op.val) p < q) ∧
      Words 8 r.val fun p => (X p + if b then unpacked 23 (bytes op.val) p else 0) % q ⦄ := by
  unfold groups.public.add_opening
  refine spec_bind (unpack_call op 0#usize _ (by simpa using ht.1) (by simpa using ho)) fun y hy =>
    spec_bind (commitment_call sid j hj op) fun a ha => ?_
  simp only [whole_index, bind_tc_ok, slice_eq]
  have hy : Words 8 y.val (unpacked 23 (bytes op.val)) := by simpa using hy
  refine spec_bind (Pₘ := fun f : Bool => f = true ↔ commitment (bytes sid.val) j.val (bytes op.val) = bytes com.val ∧
    ∀ p < 2048, unpacked 23 (bytes op.val) p < q) ?_ fun f hf => ?_
  · rw [← ha, bytes_inj]
    split_ifs with z
    · refine spec_mono (Mldsa.reduced_spec _ _ (by simp [ht.1, hy.1])) fun r hr => ?_
      rw [hr, show (Slice.len t).val = 8 by simpa using ht.1, deref_val, red_iff hy]
      simpa using fun _ => z
    · exact (spec_ok _).2 (by simp at z; simp [z])
  split_ifs with z
  swap
  · exact (spec_ok _).2 ⟨by simpa [z] using hf, by simpa using ht⟩
  have ry := (red_iff hy).2 (hf.1 z).2
  refine spec_bind (Pₘ := fun r : Slice Poly => Words 8 r.val fun p => (X p + 1 * unpacked 23 (bytes op.val) p) % q) ?_
    fun r hr => (spec_ok _).2 ⟨by simpa [z] using hf, by simpa using hr⟩
  unfold groups.public.add_opening_loop
  refine index_loop _ (fun k (r : Slice Poly) => r.val.length = 8 ∧ ∀ m < 8, ∀ c < 256, (((r.val[m]!).val[c]!).val : ℤ) =
    (if m < k then X (256 * m + c) + 1 * unpacked 23 (bytes op.val) (256 * m + c) else X (256 * m + c)) % q) _ _ _ _ (by simp)
    ⟨ht.1, fun m hm c hc => by simpa using words_get ht hm hc⟩ ?_ ?_
  · rintro k it it' r hk e ⟨a1, a2⟩
    have hk : k.val < 8 := by simpa [ht.1] using hk
    unfold groups.public.add_opening_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, back, ha, hback⟩
    have ha : a = r.val[k.val]! := by rw [ha, getElem!_pos r.val _ (by omega)]
    refine spec_bind (vec_index y k (by rw [hy.1]; exact hk)) fun b hb =>
      spec_bind (Mldsa.add_assign_spec a b (ha ▸ red_of (a2 _ hk)) (hb ▸ ry.2 _ hk)) fun w hw => (spec_ok _).2 ⟨_, rfl, by simp [hback, a1], ?_⟩
    rw [hback, Slice.set_val_eq]
    exact moved hk a1 hy a2 w hw.1 fun c hc => by rw [hw.2, ha, hb]; simp
  · rintro it it' r e ⟨a1, a2⟩
    unfold groups.public.add_opening_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, words_of a1 fun m hm c hc => by rw [a2 m hm c hc, if_pos (by simpa [ht.1] using hm)]⟩
variable {x : groups.describe.Description} {d : Description}
theorem record_call (h : IsDesc x d) (sid rho salt) (listed ops : Slice U8) (hl : listed.val.length = 64 * d.ρ.N) :
    groups.public.record x sid rho salt listed ops ⦃ (Gives (fun r y => Same r y ∧ y.length = 6176) ·
      (d.joined (bytes sid.val) (bytes rho.val) (bytes salt.val) (bytes listed.val) (bytes ops.val))) ⦄ := by
  have := @usize_big
  obtain ⟨nums, -, k8, -, -, -, -, -, nP⟩ := h.cls.three.nums
  have hN : d.ρ.N ≤ 25 := by omega
  have c4 : d.common 4 = 5920 := by simp [Description.common, k8]
  unfold groups.public.record Description.joined
  simp only [c4, nP, k8]
  refine spec_bind (opening_len_call h) fun len hlen => spec_bind (k2_spec h.cls.row) fun k hk => spec_bind (zero_rows k) fun t ht =>
    spec_bind (class_n h.cls) fun n hn => ?_
  rw [hk, k8] at ht
  step as ⟨i3, h3⟩
  rw [hlen, hn] at h3
  split_ifs with z
  · rw [need_neg (by rw [bytes_length, ← h3]; simpa [UScalar.eq_equiv] using z)]; exact (spec_ok _).2 rfl
  have lo : ops.val.length = 5920 * d.ρ.N := by rw [← h3]; simpa [UScalar.eq_equiv] using z
  rw [need_pos (by rw [bytes_length, lo]), ok_bind]
  refine spec_bind (class_n h.cls) fun n' hn' => ?_
  let op (j : ℕ) := part (bytes ops.val) (5920 * j) 5920
  let Fine (j : ℕ) := commitment (bytes sid.val) j (op j) = part (bytes listed.val) (64 * j) 64 ∧ ∀ p < 2048, unpacked 23 (op j) p < q
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec Poly × Bool => (y.2 = true ↔ ∀ j < d.ρ.N, Fine j) ∧
    (y.2 = true → Words 8 y.1.val fun p => (∑ j ∈ range d.ρ.N, unpacked 23 (op j) p) % q)) ?_ ?_
  · unfold groups.public.record_loop
    refine index_loop _ (fun k (y : alloc.vec.Vec Poly × Bool) => (y.2 = true ↔ ∀ j < k, Fine j) ∧ ∃ X : ℕ → ℤ,
      (Words 8 y.1.val fun p => X p % q) ∧ (y.2 = true → X = fun p => ∑ j ∈ range k, unpacked 23 (op j) p)) _ _ _ _ (by simp)
      ⟨by simp, 0, ⟨ht.1, fun p hp => by simpa using ht.2 p hp⟩, fun _ => by funext p; simp⟩ ?_ ?_
    · rintro j it it' ⟨v, f⟩ hj e ⟨a1, X, a2, a3⟩
      dsimp only at a1 a2 a3
      have hj : j.val < d.ρ.N := hn' ▸ hj
      have : 5920 * (j.val + 1) ≤ 5920 * d.ρ.N := Nat.mul_le_mul_left _ hj
      unfold groups.public.record_loop.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
      step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
      refine spec_bind (slice_range listed i i2 64 (by omega) (by omega)) fun s hs => ?_
      step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
      rw [hlen] at h3 h5
      refine spec_bind (slice_range ops i3 i5 5920 (by omega) (by omega)) fun s1 hs1 => ?_
      have e1 : bytes s1.val = op j.val := by rw [hs1, bytes_part, h3]
      have e0 : bytes s.val = part (bytes listed.val) (64 * j.val) 64 := by rw [hs, bytes_part, hi]
      refine spec_bind (add_opening_call sid j (by omega) s s1 (by rw [hs1, part_len (by omega)]; norm_num) _ a2) fun ⟨b, r⟩ ⟨b1, b2⟩ =>
        (spec_ok _).2 ⟨_, rfl, ?_, _, b2, fun z => ?_⟩
      · dsimp only; rw [Bool.and_eq_true, a1, b1, Nat.forall_lt_succ_right (n := j.val), e1, e0]
      · rw [Bool.and_eq_true] at z
        funext p; rw [a3 z.1, if_pos z.2, e1, sum_range_succ]
    · rintro it it' ⟨v, f⟩ e ⟨a1, X, a2, a3⟩
      unfold groups.public.record_loop.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hn' ▸ a1, fun z => by rw [a3 z, hn'] at a2; exact a2⟩
  rintro ⟨t1, fine⟩ ⟨f1, f2⟩
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  split_ifs with z
  swap
  · rw [need_neg fun c => z (f1.2 c)]; exact (spec_ok _).2 rfl
  rw [need_pos (f1.1 z), ok_bind]
  refine spec_bind (hk_spec _ "list" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 =>
    spec_bind (h1.with _) fun x2 h2 => spec_bind h2.digest fun lst hlst => ?_
  refine spec_bind (join_spec _ _ (by simp; omega)) fun v hv => spec_bind (join_spec _ _ (by simp [hv]; omega)) fun v1 hv1 =>
    spec_bind (join_spec _ _ (by simp [hv1, hv]; omega)) fun v2 hv2 => spec_bind (join_spec _ _ (by simp [hv2, hv1, hv]; omega)) fun o ho => ?_
  have lo : o.val.length = 288 := by simp [ho, hv2, hv1, hv]
  refine spec_bind (record_len_call h) fun i5 h5 => ?_
  step as ⟨o1, ho1⟩
  have e1 : o1.val = o.val ++ List.replicate 5888 0#u8 := by rw [ho1, h5]; simp [List.resize, lo, -List.reduceReplicate]
  have l1 : o1.val.length = 6176 := by rw [e1, List.length_append, lo, List.length_replicate]
  have w8 : Words 8 (alloc.vec.Vec.deref t1).val fun p => (∑ j ∈ range d.ρ.N, unpacked 23 (op j) p) % q := by rw [deref_val]; exact f2 z
  refine spec_bind (pack_call _ w8 (fun p _ => (Int.emod_lt_of_pos _ (by decide)).trans (by decide)) o1.slice groups.public.NAMES
    (by unfold groups.public.NAMES; exact l1.ge)) fun s hs => (spec_ok _).2 ?_
  have w := hs.1
  simp only [groups.public.NAMES, List.nil_append, List.cons_append, Array.val_to_slice] at w hlst
  have e : bytes s.val = d.did ++ bytes sid.val ++ first (Hk "list" [bytes sid.val, bytes listed.val]) 64 ++ bytes salt.val ++ bytes rho.val ++
      packed 23 8 fun p => (∑ j ∈ range d.ρ.N, unpacked 23 (op j) p) % q := by
    rw [w, packed_length _ _ _ (by norm_num)]
    show (bytes o1.val).take 288 ++ _ ++ (bytes o1.val).drop (288 + 32 * 23 * 8) = _
    rw [List.drop_of_length_le (by rw [bytes_length, l1]), e1, bytes_append, List.take_left' (by simpa using lo), List.append_nil, ← hlst, ← h.did]
    simp [ho, hv2, hv1, hv]
  exact ⟨e, by show List.length _ = _; rw [← e, bytes_length, hs.length]; exact l1⟩
end Rn
end Refine.RimeEarned.Groups
