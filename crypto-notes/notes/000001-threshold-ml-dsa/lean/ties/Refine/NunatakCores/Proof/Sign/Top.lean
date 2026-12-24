import Refine.NunatakCores.Proof.Sign.TopPlanes
/-! # The top -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
variable [X : nunatak_cores.Ext]

omit X in
theorem top_bytes : view.TOP_BYTES ⦃ r => r.val = 768 ⦄ := by
  unfold view.TOP_BYTES
  have := core_val2
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  omega

theorem top_raw (W : Words64) {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) (a : items.Attempt) (out : alloc.vec.Vec U8)
    {m : ℕ} {pt : ℕ → K} {slotAt : ℕ → ℕ} (h0 : st.number.val = 0) (hn : n < 2 ^ m)
    (hsmall : profile.Profile.small sh.group.profile ⦃ e => IsSmall e m ⦄)
    (hslot : ∀ s : Usize, s.val < sh.group.profile.slots.val → profile.Profile.slot sh.group.profile s ⦃ r => IsE m r (pt s.val) ⦄)
    (hL : L.slots.val.length = sh.group.profile.slots.val)
    (hmask : ∀ s < sh.group.profile.slots.val, (L.slots.val[s]!).2.val.length = 24 ∧
      ∀ l < 1536, bit (L.slots.val[s]!).2.val l = decide (slotAt l = s))
    (hat : ∀ l < 1536, slotAt l < sh.group.profile.slots.val)
    (hw : a.w.val.length = 4 ∧ ∀ v ∈ a.w.val, v.val.length = m * 24) (ho : out.val.length < 2 ^ 60) :
    sign.Step.top st sh layer L a out ⦃ r => bytes r.val = bytes out.val ++ (pads st sh layer).bits "nunatak-cores/top" 0 768
      (topBits m (fun l => weight (pointE m) (pt (slotAt l)) st.signers.val sh.me.val) a.w.val) ⦄ := by
  unfold sign.Step.top
  have hc := core_val2
  have hs := h.small
  have hme := h.me
  refine spec_bind hsmall fun e he => ?_
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨words, hz⟩
  have l0 : words.val.length = 96 := by rw [hz]; simp; omega
  have z0 : ∀ p, bit words.val p = false := fun p => by
    rw [bit_eq, hz, Residue.replicate_zero (z := 0#u64) rfl, Nat.zero_testBit]
  -- the planes, slot by slot
  have first : sign.Step.top_loop0 ⟨0#usize, sh.group.profile.slots⟩ st sh.me L a sh.group.profile.form sh.group.profile.n
      sh.group.profile.f sh.group.profile.stages sh.group.profile.nonce_digits sh.group.profile.block_digits sh.group.profile.middle
      sh.group.profile.cell_bits sh.group.profile.masks sh.group.profile.slots sh.group.profile.approvers sh.group.profile.sealed e words
      ⦃ r => r.1 = st ∧ r.2.1 = L ∧ r.2.2.val.length = 96 ∧ wide r.2.2.val =
        topBits m (fun l => weight (pointE m) (pt (slotAt l)) st.signers.val sh.me.val) a.w.val ⦄ := by
    unfold sign.Step.top_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = 96 ∧ ∀ p < 6144, bit v.val p = (decide (slotAt (p % 1536) < k) &&
      pr m (weight (pointE m) (pt (slotAt (p % 1536))) st.signers.val sh.me.val * lane m 24 (a.w.val[p / 1536]!).val (p % 1536))))
      _ _ _ words (by simp) ⟨l0, fun p _ => by simp [z0]⟩ ?_ ?_
    · rintro s it it' v hs' ex ⟨l, q⟩
      simp only [sign.Step.top_loop0.body, ex, bind_tc_ok]
      refine spec_bind (hslot s hs') fun y hy => ?_
      refine spec_bind (lagrange_atE_spec n e st.signers sh.me y he hy hn h.signers hme (by omega)) fun col hcol => ?_
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      step as ⟨rs, mask, ep⟩
      obtain ⟨m1, m2⟩ := hmask s.val hs'
      rw [getElem!_pos L.slots.val _ (by omega), ← ep] at m1 m2
      dsimp only at m1 m2
      refine spec_bind (add_planes_spec _ (alloc.vec.Vec.deref mask) a e col he hcol l (by simpa using m1) hw) ?_
      rintro r ⟨g3, g4⟩
      refine (spec_ok _).2 ⟨_, rfl, g3, fun p hp => ?_⟩
      show bit r.val p = _
      rw [g4 p hp, deref_val, m2 _ (by omega)]
      show (bit v.val p ^^ _) = _
      rw [q p hp]
      by_cases c : slotAt (p % 1536) = s.val
      · simp [c]
      · simp only [c, decide_false, Bool.false_and, Bool.xor_false]
        congr 1; simp; omega
    · rintro it it' v ex ⟨l, q⟩
      simp only [sign.Step.top_loop0.body, ex, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, l, Nat.eq_of_testBit_eq fun p => ?_⟩
      rw [topBits, Nat.testBit_ofBits]
      split
      · rename_i hp
        show bit _ p = _
        rw [q p hp, decide_eq_true (hat _ (by omega)), Bool.true_and]
      · have lt := wide_lt v.val
        exact Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  refine spec_bind first ?_
  rintro ⟨st', L', w1⟩ ⟨u1, u2, l1, e1⟩
  dsimp only at u1 u2 l1 e1 ⊢
  obtain rfl : st = st' := u1.symm
  obtain rfl : L = L' := u2.symm
  refine spec_bind (others_spec h L) fun others eo => ?_
  have lo : others.val.length = (pads st sh layer).others.length := by rw [← eo, nats_length]
  -- the pads
  have second : ∀ pad, sign.Step.top_loop1 ⟨0#usize, others.len⟩ st sh.group.profile.form sh.group.profile.n
      sh.group.profile.f sh.group.profile.stages sh.group.profile.nonce_digits sh.group.profile.block_digits sh.group.profile.middle
      sh.group.profile.cell_bits sh.group.profile.masks sh.group.profile.slots sh.group.profile.approvers sh.group.profile.sealed sh.group.holders sh.group.kid
      sh.group.pk sh.group.tr sh.group.a sh.group.t sh.me sh.s1 sh.s2 sh.tag sh.bit_tag sh.tags sh.bit_tags sh.sigmas sh.own sh.origin sh.setup
      layer L w1 others pad ⦃ r => r.1.val.length = 96 ∧ wide r.1.val = (pads st sh layer).others.foldl
        (fun x l => x ^^^ number (read ((pads st sh layer).tape "nunatak-cores/top" 0 l) 0 768)) (wide w1.val) ⦄ := by
    intro pad
    unfold sign.Step.top_loop1
    refine index_loop _ (fun k (s : alloc.vec.Vec U64 × Array U8 768#usize) => s.1.val.length = 96 ∧ wide s.1.val =
      ((pads st sh layer).others.take k).foldl
        (fun x l => x ^^^ number (read ((pads st sh layer).tape "nunatak-cores/top" 0 l) 0 768)) (wide w1.val))
      _ _ _ (w1, pad) (by simp) ⟨l1, by simp⟩ ?_ ?_
    · rintro j it it' ⟨v, b⟩ hj ex ⟨l, q⟩
      have hj : j.val < others.val.length := by simpa using hj
      dsimp only at l q
      simp only [sign.Step.top_loop1.body, ex, bind_tc_ok]
      step as ⟨o, eo'⟩
      have at' : (pads st sh layer).others[j.val]'(lo ▸ hj) = o.val := by simp [← eo, nats, eo']
      have lt : o.val < n := others_lt h _ (at' ▸ List.getElem_mem _)
      refine spec_bind (stream_spec h L o lt) fun s hs => ?_
      rw [h0, show stepName sh.group.profile.stages.val 0 = "nunatak-cores/top" from if_pos rfl] at hs
      simp only [Array.to_slice_mut, lift, bind_tc_ok]
      step with squeeze_array s _ hs as ⟨u, y, g1, g2⟩
      step with top_bytes as ⟨nb, hnb⟩
      refine spec_bind (xor_spec v _ nb hnb l) ?_
      rintro r ⟨g3, g4⟩
      refine (spec_ok _).2 ⟨_, rfl, g3, ?_⟩
      rw [List.take_succ_eq_append_getElem (lo ▸ hj), List.foldl_append, ← q, at']
      dsimp only
      rw [g4, g1]; rfl
    · rintro it it' ⟨v, b⟩ ex ⟨l, q⟩
      simp only [sign.Step.top_loop1.body, ex, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, l, ?_⟩
      rw [q, List.take_of_length_le (by simp [lo])]
  refine spec_bind (second _) ?_
  rintro ⟨w2, pad⟩ ⟨l2, e2⟩
  dsimp only at l2 e2 ⊢
  refine spec_bind (wipe_array _ (fun _ => ⟨_, rfl⟩) pad) fun _ _ => ?_
  step
  step as ⟨i3, hi3⟩
  refine spec_mono (put_bits_spec W out _ i3 ho (by simp [l2]; omega) (by omega)) fun r hr => ?_
  rw [hr, deref_val, e2, e1, show (i3.val + 7) / 8 = 768 by omega]; rfl

end Refine.NunatakCores.Proof.Sign
