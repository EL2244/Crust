import Refine.FrazilLarge.Statement.Keygen
import Refine.FrazilLarge.Proof.Facts
import Refine.LargeEngine.Proof.List
import Refine.LargeEngine.Proof.Layout
/-! The loops of the host, and the lengths of relayed lists. -/
noncomputable section
namespace Refine.FrazilLarge.Generation.Hosting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.keygen (Keygen Host)
open large_engine.keys (Keys Request)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes)
open FrazilLarge.Calls LargeEngine.Calls

theorem owned_at (m : Slice (alloc.vec.Vec U8)) {i : ℕ} (h : i < m.val.length) : (owned m.val)[i]'(by simpa [owned] using h) = bytes m.val[i].val := by
  simp [owned]
theorem owned_length (l : List (alloc.vec.Vec U8)) : (owned l).length = l.length := by simp [owned]
theorem xorAll_le (l : List Bytes) : (xorAll l).length ≤ 32 := by
  induction l using List.reverseRecOn with
  | nil => simp [xorAll, zeros]
  | append_singleton l y ih => rw [xorAll, List.foldl_concat, xorBytes, List.length_zipWith]; exact (min_le_left ..).trans ih
theorem handed_le (n : ℕ) (l : List large_engine.list.Part) (m : List Bytes) : (handed n l m).length ≤ handedBytes l := by
  rw [handed, handedBytes, List.length_flatMap]
  have e : (l.map fun p => (p.degree.val + 1) * partBytes p) = l.zipIdx.map fun p => (p.1.degree.val + 1) * partBytes p.1 := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 l, List.map_map]
    rfl
  rw [e]
  refine List.sum_le_sum fun p _ => ?_
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (partBytes p.1) fun x hx => ?_).trans ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact List.length_take_le ..
  · simp only [List.length_map, List.length_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (min_le_right ..)
theorem relayed_le {t l m out shown} (h : listRelayed t l m = .ok (out, shown)) (hl : PartsOk l) : ∀ x ∈ out, x.length ≤ 2 ^ 59 := by
  unfold listRelayed at h
  split at h
  · cases e : openParts t l (handed t.n.val l m) <;> rw [e] at h <;> cases h
    intro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    have := handed_le t.n.val l m
    have := (Proof.Pairs.sizes_le hl).2
    have := xorAll_le ((others m.length v).map fun j => part j (fun _ => 32) ((m.getD j []).drop (ownBytes l)) v)
    rw [List.length_append, sumToward]
    omega
  · cases h

theorem salts_loop (m : Slice (alloc.vec.Vec U8)) (h : ∀ x ∈ m.val, 64 ≤ x.val.length) (salts : alloc.vec.Vec Digest)
    (hs : salts.val.length = m.val.length) : Host.request_loop ⟨0#usize, m.len⟩ m salts ⦃ r =>
      digests r = (owned m.val).map fun b => b.drop (b.length - 64) ⦄ := by
  unfold Host.request_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Digest) => r.val.length = m.val.length ∧
    (digests r).take k = ((owned m.val).map fun b => b.drop (b.length - 64)).take k) _ _ _ _ (by simp) ⟨hs, rfl⟩ ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    have hk : k.val < m.val.length := by simpa using hk
    have := h _ (List.getElem_mem hk)
    simp only [Host.request_loop.body, e, bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair]
    step as ⟨a, back, ha, hb⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨i, hi⟩
    have hi : i.val = v.val.length - 64 := by simp [hi, hv, hw]
    rw [← hv] at this
    step as ⟨s, hs, _⟩
    have ls : s.val.length = 64 := by rw [hs, List.length_drop]; omega
    step as ⟨u, hu⟩
    refine ⟨_, rfl, by simp [hb, h1], ?_⟩
    rw [hb, digests, alloc.vec.Vec.set_val_eq, List.map_set, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl,
      List.getElem_set_self, ← digests, h2, List.take_succ_eq_append_getElem (by simpa [owned] using hk), List.getElem_map, owned_at m hk, ← hv, hu,
      Array.from_slice_val _ _ ls, hs, bytes_drop, hi, bytes_length]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [Host.request_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [digests, h1]), List.take_of_length_le (by simp [owned])] at h2
theorem strip_loop (number salted : Usize) (m : Slice (alloc.vec.Vec U8)) :
    Host.answer_loop0 ⟨0#usize, m.len⟩ number m (alloc.vec.Vec.with_capacity _ m.len) salted true ⦃ r good =>
      (good = true ↔ ¬ ∃ x ∈ owned m.val, x.length < salted.val ∨ number.val = 0 ∧ x.length ≠ 64) ∧
      (good = true → owned r.val = (owned m.val).map fun x => x.take (x.length - salted.val)) ⦄ := by
  have := m.property
  unfold Host.answer_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec U8) × Bool) => s.1.val.length ≤ k ∧
    (s.2 = true ↔ ¬ ∃ x ∈ (owned m.val).take k, x.length < salted.val ∨ number.val = 0 ∧ x.length ≠ 64) ∧
    (s.2 = true → owned s.1.val = ((owned m.val).take k).map fun x => x.take (x.length - salted.val))) _ _ _ _ (by simp)
    ⟨by simp, by simp, fun _ => rfl⟩ ?_ ?_
  · rintro k it it' ⟨x, g⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk : k.val < m.val.length := by simpa using hk
    simp only [Host.answer_loop0.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    apply spec_bind (Pₘ := fun z : Span × Bool => z.1 = it' ∧ (z.2 = true ↔ ¬ (v.val.length < salted.val ∨ number.val = 0 ∧ v.val.length ≠ 64)))
    · split
      · have a : ¬ v.val.length < salted.val := by scalar_tac
        split
        · have b : number.val ≠ 0 := by scalar_tac
          simp [a, b]
        · have b : number.val = 0 := by scalar_tac
          step as ⟨w, hw⟩
          simp [a, b, hw.trans hv.symm, UScalar.eq_equiv]
      · have a : v.val.length < salted.val := by scalar_tac
        simp [a]
    rintro ⟨_, b⟩ ⟨rfl, hb⟩
    simp only [uncurry_apply_pair] at hb ⊢
    rw [List.take_succ_eq_append_getElem (by simpa [owned] using hk), owned_at m hk, ← hv]
    have e2 : (g && b) = true ↔ ¬ ∃ x ∈ (owned m.val).take k.val ++ [bytes v.val], x.length < salted.val ∨ number.val = 0 ∧ x.length ≠ 64 := by
      rw [Bool.and_eq_true, h2, hb]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, bytes_length, not_or]
    split
    · rename_i c
      have c' := hb.1 (Bool.and_eq_true_iff.1 c).2
      step as ⟨v1, h4⟩
      step as ⟨v2, h5⟩
      obtain rfl : v = v1 := hv.trans h4.symm
      obtain rfl : v = v2 := hv.trans h5.symm
      step as ⟨i, hi⟩
      step as ⟨s, hs, _⟩
      step as ⟨u, hu⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, by simp [hy]; omega, iff_of_true rfl (e2.1 c), fun _ => ?_⟩
      rw [hy, owned, List.map_append, ← owned, h3 (Bool.and_eq_true_iff.1 c).1, List.map_append]
      simp [hu, hs, hi, bytes_take]
    · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, iff_of_false nofun (mt e2.2 ‹_›), nofun⟩
  · rintro it it' ⟨x, g⟩ e ⟨-, h2, h3⟩
    simp only [Host.answer_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [owned])] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩
theorem append_loop (W : Words64) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (q : alloc.vec.Vec U8) (h : ∀ x ∈ owned out.val, x.length ≤ 2 ^ 59)
    (hq : q.val.length ≤ 2 ^ 59) : Host.answer_loop1 ⟨0#usize, out.len⟩ out q ⦃ r => owned r.val = (owned out.val).map (· ++ bytes q.val) ⦄ := by
  have := max64 W
  unfold Host.answer_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec U8)) => r.val.length = out.val.length ∧ r.val.drop k = out.val.drop k ∧
    (owned r.val).take k = ((owned out.val).map (· ++ bytes q.val)).take k) _ _ _ _ (by simp) ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2, h3⟩
    have hk : k.val < out.val.length := by simpa using hk
    simp only [Host.answer_loop1.body, e, bind_tc_ok]
    step as ⟨v, back, hv, hb⟩
    rw [List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons (h1 ▸ hk), ← hv] at h2
    obtain ⟨e1, e2⟩ := List.cons.inj h2
    have := h _ (List.mem_map_of_mem (List.getElem_mem hk))
    rw [bytes_length, ← e1] at this
    step with extend_spec v q.deref (by simp; omega) as ⟨u, hu⟩
    refine ⟨_, rfl, by simp [hb, h1], by rw [hb, alloc.vec.Vec.set_val_eq, List.drop_set_of_lt (by omega), e2], ?_⟩
    rw [hb, owned, alloc.vec.Vec.set_val_eq, List.map_set, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl,
      List.getElem_set_self, ← owned, h3, List.take_succ_eq_append_getElem (by simpa [owned] using hk), hu, e1]
    simp [owned]
  · rintro it it' x e ⟨h1, -, h2⟩
    simp only [Host.answer_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [owned, h1]), List.take_of_length_le (by simp [owned])] at h2
theorem ended_spec [Fact Words64] (r : Relay) (h : LargeEngine.Formed r.plan) :
    Relay.ended r ⦃ b => (b = true ↔ r.stopped = false ∧ r.round.val = rounds r.plan) ⦄ := by
  unfold Relay.ended
  split
  · simp [*]
  · step with Plan.rounds_spec _ h as ⟨i, hi⟩
    rw [← hi, decide_eq_true_iff, UScalar.eq_equiv, and_iff_right (Bool.eq_false_iff.2 ‹_›)]

end Refine.FrazilLarge.Generation.Hosting
