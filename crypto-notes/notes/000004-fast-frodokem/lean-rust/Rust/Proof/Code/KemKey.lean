import Rust.Proof.Code.KemKit

/-! Functions of frodo::kem meet their Verus contracts. -/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [Outside] [Contracts]

attribute [-step] core.slice.Slice.split_at.spec core.slice.Slice.split_at_mut.spec
  core.slice.Slice.copy_from_slice.step_spec alloc.vec.from_elem_spec Aeneas.Std.Array.to_slice_mut_spec
  as_slice_spec as_mut_slice_spec Contracts.sample frodo.buf.Heap.bytes_mut_spec frodo.buf.Lanes.zeroed_spec
attribute [local step] kem_split8 kem_split8_mut copy8 zeros8 to_slice8 to_slice8_mut as_slice8 as_mut_slice8 sample8 clone8
  heap_mut8 zero25

@[step] theorem frodo.kem.PublicKey.new_spec (engine : fastfrodo.frodo.hash.Engine) (set : fastfrodo.frodo.params.ParamSet) (pk : alloc.vec.Vec Std.U8) (generator : fastfrodo.frodo.product.Generator) (state : Aeneas.Std.Array Std.U64 25#usize) (done_ : Std.Usize)
    (hc1 : Engine.chosen engine)
    (h1 : Seq.len (by8 pk.val) = pk_len (params (vParamSet set)))
    (h2 : (by8 generator.seed.val) = Seq.take (by8 pk.val) 16)
    (h3 : Generator.wf generator (vParamSet set))
    (h4 : done_.val ≤ Seq.len (by8 pk.val))
    (h5 : mod (done_.val : Int) (rate (vParamSet set) : Int) = 0)
    (h6 : (by64 state.val) = absorb_blocks zero_lanes (Seq.take (by8 pk.val) (done_.val : Int)) (rate (vParamSet set))) :
    fastfrodo.frodo.kem.PublicKey.new engine set pk generator state done_ ⦃ r state' =>
      PublicKey.wf r ∧
      (vParamSet r.set) = (vParamSet set) ∧
      (by8 r.pk.val) = (by8 pk.val) ⦄ := by
  unfold fastfrodo.frodo.kem.PublicKey.new
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  st ⟨i, hi⟩
  st ⟨bt, hbt⟩
  st ⟨s, e1, e2⟩
  st ⟨x, b, _, b1, _, b2⟩
  st ⟨s1, back1, c1, c2, c3⟩
  st ⟨s2, k1, k2, k3⟩
  st ⟨s3, back3, m1, m2, m3⟩
  st ⟨i1, hi1⟩
  st ⟨h, s4, back4, n1, n2, n3, n4, n5⟩
  st with none8 ⟨none1, z1, z2⟩
  have := mod_pk_lt (vParamSet set) _ _ (e2.trans h1) z2
  rw [← e1] at h6
  st ⟨state1, h', r1, r2⟩
  have f1 := n5 h' s4 (by kl) (by kl)
  have f2 := m3 (back4 (h', s4)) (by rw [f1, Seq.len_add]; kl)
  have f3 : 8 * Seq.len (by8 h.val) = (params (vParamSet set)).len_sec := by kl
  rw [f3, z1, add_nil, e1] at r2
  rw [m1, repeat8] at n4
  exact PublicKey.wf_intro _ (by8 h'.val) (by8 s4.val) (by8 b.val) i1.val h1 (f2.trans f1) hi1 (by kl) n4 r2
    (by rw [c3]; kl) (by rw [c3]; exact k2) (by rw [c3]; exact k3) (by rw [b2, e1]; rfl) h2 h3

@[step] theorem frodo.kem.import_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet) (pk : Aeneas.Std.Slice Std.U8)
    (hc1 : form = Outside.form) :
    fastfrodo.frodo.kem.import form set pk ⦃ r =>
      (r.isSome = true ↔ Seq.len (by8 pk.val) = pk_len (params (vParamSet set))) ∧
      (match r with
      | (.some key) => PublicKey.wf key ∧ PublicKey.spec_set key = (vParamSet set) ∧ PublicKey.spec_bytes key = (by8 pk.val)
      | _ => true = true) ⦄ := by
  unfold fastfrodo.frodo.kem.import
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  have := len_val8 pk
  st ⟨i1, hi1⟩
  split
  · rename_i h; simp only [bne_iff_ne, ne_eq] at h
    have : pk.len.val ≠ i1.val := fun e => h (UScalar.eq_of_val_eq e)
    simp only [WP.spec_ok]; refine ⟨?_, trivial⟩; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  rename_i h; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
  have := congrArg UScalar.val h
  st ⟨seed_a, x, a1, _, a2, _⟩
  st ⟨copy, hcopy⟩
  st ⟨s, back, c1, c2, c3⟩
  st ⟨s1, d1, d2⟩
  st ⟨g, g1, g2⟩
  st ⟨state, hst⟩
  st ⟨engine, he1, he2⟩
  have f1 : by8 (back s1).val = by8 pk.val := (c3 s1).trans d1
  have f2 := congrArg Seq.len f1
  have f3 : by8 g.seed.val = Seq.take (by8 (back s1).val) 16 := by rw [f1, g1, a2]; rfl
  have f4 : by64 state.a.val = absorb_blocks zero_lanes (Seq.take (by8 (back s1).val) ((0#usize).val : Int)) (rate (vParamSet set)) :=
      hst.trans (absorb_start _ _)
  have f5 : mod ((0#usize).val : Int) (rate (vParamSet set)) = 0 := mod_zero_rate _
  have f6 : (0#usize).val ≤ Seq.len (by8 (back s1).val) := Nat.zero_le _
  st ⟨pk1, y, p1, p2, p3⟩
  exact ⟨⟨fun _ => by kl, fun _ => rfl⟩, p1, p2, p3.trans f1⟩

@[step] theorem frodo.kem.PublicKey.bytes_spec (self : fastfrodo.frodo.kem.PublicKey)  :
    fastfrodo.frodo.kem.PublicKey.bytes self ⦃ r =>
      (by8 r.val) = PublicKey.spec_bytes self ⦄ := by
  unfold fastfrodo.frodo.kem.PublicKey.bytes
  have hs := sizes (vParamSet self.set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  ks
  exact r_post

@[step] theorem frodo.kem.PublicKey.release_spec (self : fastfrodo.frodo.kem.PublicKey)  :
    fastfrodo.frodo.kem.PublicKey.release self ⦃ _ =>
      True ⦄ := by
  unfold fastfrodo.frodo.kem.PublicKey.release
  have hs := sizes (vParamSet self.set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  ks

@[step] theorem frodo.kem.parts_spec (set : fastfrodo.frodo.params.ParamSet) (sk : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 sk.val) = sk_len (params (vParamSet set))) :
    fastfrodo.frodo.kem.parts set sk ⦃ r =>
      ((by8 r.1.val), (by8 r.2.1.val), (by8 r.2.2.1.val), (by8 r.2.2.2.val)) = sk_parts (params (vParamSet set)) (by8 sk.val) ∧
      (by8 sk.val) = Seq.add (Seq.add (Seq.add (by8 r.1.val) (by8 r.2.1.val)) (by8 r.2.2.1.val)) (by8 r.2.2.2.val) ∧
      Seq.len (by8 r.1.val) = (params (vParamSet set)).len_sec / 8 ∧
      Seq.len (by8 r.2.1.val) = pk_len (params (vParamSet set)) ∧
      Seq.len (by8 r.2.2.1.val) = 16 * (params (vParamSet set)).n ∧
      Seq.len (by8 r.2.2.2.val) = (params (vParamSet set)).len_sec / 8 ⦄ := by
  unfold fastfrodo.frodo.kem.parts
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  st ⟨i, hi⟩
  st ⟨s, rest, a1, a2, a3, a4⟩
  st ⟨i1, hi1⟩
  st ⟨pk, rest1, b1, b2, b3, b4⟩
  st ⟨i2, hi2⟩
  st ⟨st', pkh, c1, c2, c3, c4⟩
  refine ⟨?_, ?_, by kl, by kl, by kl, by kl⟩
  · rw [parts_eq _ _ _ _ _ hi hi1 hi2, c3, c4, b3, b4, a3, a4]
  · rw [add_assoc8, add_assoc8, c3, c4, kem_take_add_skip _ _ (by omega) (by kl), b3, b4,
      kem_take_add_skip _ _ (by omega) (by kl), a3, a4, kem_take_add_skip _ _ (by omega) (by kl)]

@[step] theorem frodo.kem.PublicKey.hashed_spec (set : fastfrodo.frodo.params.ParamSet) (pk : Aeneas.Std.Slice Std.U8) (hash : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 pk.val) = pk_len (params (vParamSet set)))
    (h2 : Seq.len (by8 hash.val) = (params (vParamSet set)).len_sec / 8)
    (h3 : (by8 hash.val) = shake (params (vParamSet set)) (by8 pk.val) (params (vParamSet set)).len_sec) :
    fastfrodo.frodo.kem.PublicKey.hashed set pk hash ⦃ r =>
      PublicKey.wf r ∧
      (vParamSet r.set) = (vParamSet set) ∧
      (by8 r.pk.val) = (by8 pk.val) ⦄ := by
  unfold fastfrodo.frodo.kem.PublicKey.hashed
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  have := len_val8 pk
  have := len_val8 hash
  st ⟨copy, hcopy⟩
  st ⟨s, back, c1, c2, c3⟩
  st ⟨s1, d1, d2⟩
  st ⟨s2, back3, m1, m2, m3⟩
  st ⟨h, s3, back4, n1, n2, n3, n4, n5⟩
  st ⟨h', r1, r2⟩
  have f0 : by8 (back s1).val = by8 pk.val := (c3 s1).trans d1
  have f00 := congrArg Seq.len f0
  st ⟨s4, e1, e2⟩
  st ⟨⟩
  st ⟨s6, _, _⟩
  st ⟨⟩
  st ⟨seed_a, b, a1, b1, a2, b2⟩
  st ⟨g, g1, g2⟩
  st ⟨i2, hi2⟩
  st ⟨bt, hbt⟩
  st ⟨s7, back1, t1, t2, t3⟩
  st ⟨s8, k1, k2, k3⟩
  have f1 := n5 h' s3 (by kl) (by kl)
  have f2 := m3 (back4 (h', s3)) (by rw [f1, Seq.len_add]; kl)
  rw [m1, repeat8] at n4
  refine ⟨PublicKey.wf_intro _ (by8 h'.val) (by8 s3.val) (by8 b.val) hash.len.val (by kl) (f2.trans f1) (by kl) (by kl) n4
    (by rw [r1, h3, f0]) (by rw [t3]; kl) (by rw [t3]; exact k2) (by rw [t3]; exact k3) (by rw [b2, e1]; rfl)
    (by rw [g1, a2, e1]; rfl) g2, f0⟩

@[step] theorem frodo.kem.load_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet) (bytes : Aeneas.Std.Slice Std.U8)
    (hc1 : form = Outside.form) :
    fastfrodo.frodo.kem.load form set bytes ⦃ r =>
      (r.isSome = true ↔ is_loadable (params (vParamSet set)) (by8 bytes.val)) ∧
      (match r with
      | (.some key) => SecretKey.wf key ∧ PublicKey.spec_set (SecretKey.spec_public key) = (vParamSet set) ∧ SecretKey.spec_bytes key = (by8 bytes.val) ∧ (SecretKey.spec_seed key).isNone = true
      | _ => true = true) ⦄ := by
  unfold fastfrodo.frodo.kem.load
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  have := len_val8 bytes
  st ⟨i1, hi1⟩
  split
  · rename_i h; simp only [bne_iff_ne, ne_eq] at h
    have : bytes.len.val ≠ i1.val := fun e => h (UScalar.eq_of_val_eq e)
    simp only [WP.spec_ok]; refine ⟨?_, trivial⟩; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hl; have := hl.1; omega
  rename_i h; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
  have := congrArg UScalar.val h
  st ⟨⟩
  st ⟨sk, hsk⟩
  st ⟨s, back, c1, c2⟩
  st ⟨s1, d1, d2⟩
  st ⟨s2, e1⟩
  have f0 : Heap.view (back s1) = by8 bytes.val := (c2 s1 (by omega)).trans d1
  have f1 : by8 s2.val = by8 bytes.val := e1.trans f0
  have f2 := congrArg Seq.len f1
  st ⟨x, pk, st', pkh, p1, p2, p3, p4, p5, p6⟩
  rw [f1] at p1
  have hw := lemma_support_words (vParamSet set) (by8 st'.val) p5
  have hld : is_loadable (params (vParamSet set)) (by8 bytes.val) ↔ in_support (params (vParamSet set)) (st_from_bytes (params (vParamSet set)) (by8 st'.val)) ∧
      by8 pkh.val = shake (params (vParamSet set)) (by8 pk.val) (params (vParamSet set)).len_sec := by
    unfold is_loadable; rw [← p1]
    exact ⟨fun h => h.2, fun h => ⟨by kl, h⟩⟩
  st ⟨excess, x1⟩
  st ⟨c, x2⟩
  st ⟨b, x3⟩
  split
  · rename_i hb
    have hin := hw.1.2 (x1.1 (x2.1 (x3.1 hb)))
    st ⟨computed, _⟩
    st ⟨s3, back3, m1, m2, m3⟩
    st ⟨i3, hi3⟩
    st ⟨hash, y, back4, n1, _, _, _, _⟩
    st ⟨state, hst⟩
    st with none8 ⟨none1, z1, z2⟩
    st ⟨e, he1, he2⟩
    have := mod_pk_lt (vParamSet set) _ _ p4 z2
    have f4 : by64 state.a.val = absorb_blocks zero_lanes (Seq.take (by8 pk.val) ((0#usize).val : Int)) (rate (vParamSet set)) :=
      hst.trans (absorb_start _ _)
    have f5 : mod ((0#usize).val : Int) (rate (vParamSet set)) = 0 := mod_zero_rate _
    have f6 : (0#usize).val ≤ Seq.len (by8 pk.val) ∧ Seq.len (by8 pk.val) ≤ 65536 := ⟨Nat.zero_le _, by kl⟩
    st ⟨w, hash1, r1, r2⟩
    have f3 : 8 * Seq.len (by8 hash.val) = (params (vParamSet set)).len_sec := by kl
    rw [f3, z1, add_nil] at r2
    st ⟨c', y1⟩
    st ⟨b1, y2⟩
    split
    · rename_i hb1
      have hh : by8 pkh.val = shake (params (vParamSet set)) (by8 pk.val) (params (vParamSet set)).len_sec := (y1.1 (y2.1 hb1)).symm.trans r2
      st ⟨pub, q1, q2, q3⟩
      st ⟨sb, _⟩
      have hl := hld.2 ⟨hin, hh⟩
      refine ⟨⟨fun _ => hl, fun _ => rfl⟩, ?_, q2, f0, by simp [SecretKey.spec_seed]⟩
      simp only [SecretKey.wf, SecretKey.spec_seed, f0, q2, ← p1, q3]
      exact ⟨q1, hl, trivial, by simp⟩
    · rename_i hb1
      simp only [WP.spec_ok]; refine ⟨?_, trivial⟩; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun hl => hb1 (y2.2 (y1.2 (r2.trans (hld.1 hl).2.symm)))
  · rename_i hb
    simp only [WP.spec_ok]; refine ⟨?_, trivial⟩; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun hl => hb (x3.2 (x2.2 (x1.2 (hw.1.1 (hld.1 hl).1))))

@[step] theorem frodo.kem.SecretKey.bytes_spec (self : fastfrodo.frodo.kem.SecretKey)  :
    fastfrodo.frodo.kem.SecretKey.bytes self ⦃ r =>
      (by8 r.val) = SecretKey.spec_bytes self ⦄ := by
  unfold fastfrodo.frodo.kem.SecretKey.bytes
  have hs := sizes (vParamSet self.public.set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  ks
  exact r_post

@[step] theorem frodo.kem.SecretKey.impl.public_spec (self : fastfrodo.frodo.kem.SecretKey)  :
    fastfrodo.frodo.kem.SecretKey.impl.public self ⦃ r =>
      r = SecretKey.spec_public self ⦄ := by
  unfold fastfrodo.frodo.kem.SecretKey.impl.public
  have hs := sizes (vParamSet self.public.set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  simp only [WP.spec_ok]; rfl

@[step] theorem frodo.kem.PublicKey.wipe_spec (self : fastfrodo.frodo.kem.PublicKey)  :
    fastfrodo.frodo.kem.PublicKey.wipe self ⦃ self' =>
      (by8 self'.pk.val) = zero_bytes (Seq.len (by8 self.pk.val)) ∧
      (by8 self'.bt.val) = zero_bytes (Seq.len (by8 self.bt.val)) ∧
      (by8 self'.pkh.val) = zero_bytes 32 ∧
      (by8 self'.generator.seed.val) = zero_bytes 16 ∧
      (by8 self'.generator.schedule.val) = zero_bytes 176 ⦄ := by
  unfold fastfrodo.frodo.kem.PublicKey.wipe
  have hs := sizes (vParamSet self.set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  st ⟨s, b1, a1, a2, a3⟩
  st ⟨s1, c1, c2⟩
  st ⟨s2, b2, d1, d2, d3⟩
  st ⟨s3, e1, e2⟩
  st ⟨s4, b3, f1, f2, f3⟩
  st ⟨s5, g1, g2⟩
  st ⟨g, k1, k2⟩
  refine ⟨?_, ?_, ?_, k1, k2⟩
  · rw [a3, ← a2, ← c1]; exact eq_zero_bytes _ fun p h => c2 p h.1 h.2
  · rw [d3, ← d2, ← e1]; exact eq_zero_bytes _ fun p h => e2 p h.1 h.2
  · rw [f3 _ (by omega), ← f2, ← g1]; exact eq_zero_bytes _ fun p h => g2 p h.1 h.2

@[step] theorem frodo.kem.PublicKey.duplicate_spec (self : fastfrodo.frodo.kem.PublicKey)
    (h1 : PublicKey.wf self) :
    fastfrodo.frodo.kem.PublicKey.duplicate self ⦃ r =>
      PublicKey.wf r ∧
      PublicKey.spec_set r = PublicKey.spec_set self ∧
      PublicKey.spec_bytes r = PublicKey.spec_bytes self ⦄ := by
  unfold fastfrodo.frodo.kem.PublicKey.duplicate
  have hs := sizes (vParamSet self.set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  st ⟨v, hv⟩
  st ⟨w, hw⟩
  subst hv hw
  exact ⟨h1, rfl, rfl⟩

@[step] theorem frodo.kem.SecretKey.seed_form_spec (self : fastfrodo.frodo.kem.SecretKey)
    (h1 : SecretKey.wf self) :
    fastfrodo.frodo.kem.SecretKey.seed_form self ⦃ r =>
      r.isSome = (SecretKey.spec_seed self).isSome ∧
      (match r with
      | (.some bytes) => (by8 bytes.val) = seed_form (params (PublicKey.spec_set (SecretKey.spec_public self))) ((SecretKey.spec_seed self).getD default) ∧ is_seed_form (params (PublicKey.spec_set (SecretKey.spec_public self))) (by8 bytes.val)
      | _ => true = true) ⦄ := by
  unfold fastfrodo.frodo.kem.SecretKey.seed_form
  have hs := sizes (vParamSet self.public.set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  split
  · rename_i h
    simp [SecretKey.spec_seed, h]
  rename_i h
  have h0 : self.seed_form_len.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
  have hp := SecretKey.lemma_pair self h1
  simp only [SecretKey.wf, SecretKey.spec_seed, if_neg h0] at h1
  simp only [SecretKey.spec_seed, if_neg h0, PublicKey.spec_set, SecretKey.spec_public, PublicKey.spec_bytes,
    SecretKey.spec_bytes] at hp
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := h1
  st ⟨s, a1, a2⟩
  st ⟨r, x, b1, _, b2, _⟩
  have hf : by8 r.val = seed_form (params (vParamSet self.public.set))
      (Seq.take (by8 self.seed.b.val) (seed_len (params (vParamSet self.public.set)))) := by
    rw [b2, a1, w5, seed_form, w6]
    congr 1
    exact w2.2.2
  simp only [SecretKey.spec_seed, if_neg h0, PublicKey.spec_set, SecretKey.spec_public, Option.getD_some]
  refine ⟨rfl, hf, by kl, ?_⟩
  have ht : Seq.take (by8 r.val) (seed_len (params (vParamSet self.public.set))) =
      Seq.take (by8 self.seed.b.val) (seed_len (params (vParamSet self.public.set))) := by
    rw [hf]; exact take_add _ _ _ (by rw [hp.2.2.2.1])
  rw [ht]; exact hf

end FrodoAsm.Verus.Kem
