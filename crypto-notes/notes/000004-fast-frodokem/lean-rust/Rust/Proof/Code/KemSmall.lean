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

@[step] theorem frodo.kem.derive_into_spec (engine : fastfrodo.frodo.hash.Engine) (pk : fastfrodo.frodo.kem.PublicKey) (u : Aeneas.Std.Slice Std.U8) (salt : Aeneas.Std.Slice Std.U8) (out : Aeneas.Std.Array Std.U8 96#usize)
    (hc1 : Engine.chosen engine)
    (h1 : PublicKey.wf pk)
    (h2 : Seq.len (by8 u.val) = (params (vParamSet pk.set)).len_sec / 8)
    (h3 : Seq.len (by8 salt.val) = (params (vParamSet pk.set)).len_salt / 8) :
    fastfrodo.frodo.kem.derive_into engine pk u salt out ⦃ r out' =>
      Seq.len (by8 r.1.val) = (params (vParamSet pk.set)).len_se / 8 ∧
      Seq.len (by8 r.2.val) = (params (vParamSet pk.set)).len_sec / 8 ∧
      ((by8 r.1.val), (by8 r.2.val)) = cut (derive (params (vParamSet pk.set)) (Seq.take (by8 pk.pkh.val) (((params (vParamSet pk.set)).len_sec / 8 : Nat) : Int)) (by8 u.val) (by8 salt.val)) ((params (vParamSet pk.set)).len_se / 8) ⦄ := by
  unfold fastfrodo.frodo.kem.derive_into
  have hs := sizes (vParamSet pk.set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  st ⟨s, a1, a2⟩
  st ⟨i, hi⟩
  st ⟨pkh, x, b1, _, b2, _⟩
  st ⟨s1, back, c1, c2, c3⟩
  st ⟨i1, hi1⟩
  st ⟨i2, hi2⟩
  st ⟨g, s2, back2, d1, _, _, _, _⟩
  st ⟨g1, e1, e2⟩
  st ⟨s3, s4, f1, f2, f3, f4⟩
  have k : 8 * Seq.len (by8 g.val) = (params (vParamSet pk.set)).len_se + (params (vParamSet pk.set)).len_sec := by kl
  refine ⟨by kl, by kl, ?_⟩
  rw [f3, f4, e2, k, b2, a1, hi, hi1]; rfl

@[step] theorem frodo.kem.message_matrix_spec (form : fastfrodo.kernels.frodo.Form) (pk : fastfrodo.frodo.kem.PublicKey) (u : Aeneas.Std.Slice Std.U8) (s1 : Aeneas.Std.Slice Std.U8) (e2 : Aeneas.Std.Slice Std.U8) (scratch : Aeneas.Std.Slice Std.U8) (vt : Aeneas.Std.Slice Std.U8) (c : Aeneas.Std.Slice Std.U8)
    (hc1 : form = Outside.form)
    (h1 : PublicKey.wf pk)
    (h2 : Seq.len (by8 u.val) = (params (vParamSet pk.set)).len_sec / 8)
    (h3 : Seq.len (by8 s1.val) = 16 * (params (vParamSet pk.set)).n)
    (h4 : all_small (by8 s1.val))
    (h5 : Seq.len (by8 e2.val) = 128)
    (h6 : ready form (by8 scratch.val) (by8 s1.val) (params (vParamSet pk.set)).n)
    (h7 : Seq.len (by8 vt.val) = 128)
    (h8 : Seq.len (by8 c.val) = 128) :
    fastfrodo.frodo.kem.message_matrix form pk u s1 e2 scratch vt c ⦃ vt' c' =>
      Seq.len (by8 c'.val) = 128 ∧
      (
      let p : Params := params (vParamSet pk.set)
      let v : Seq (Seq Int) := mat_add p (mat_mul p (smat (by8 s1.val) 8 p.n) (unpack p (Seq.skip (by8 pk.pk.val) 16) p.n 8)) (smat (by8 e2.val) 8 8)
      mat p (by8 c'.val) 8 8 = mat_add p v (encode p (bits (by8 u.val)))) ⦄ := by
  unfold fastfrodo.frodo.kem.message_matrix
  have hs := sizes (vParamSet pk.set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := h1
  st ⟨s, a1, a2⟩
  st ⟨vt1, b1, b2⟩
  st ⟨c1, d1, d2⟩
  refine ⟨d1, ?_⟩
  have hl : Seq.len (Seq.skip (by8 pk.pk.val) 16) = packed_len (params (vParamSet pk.set)) := by
    have := Seq.len_subrange (by8 pk.pk.val) 16 (Seq.len (by8 pk.pk.val)) (by omega) (by kl) (by omega)
    unfold Seq.skip; kl
  have ho := (lemma_pack_unpack (vParamSet pk.set) (Seq.skip (by8 pk.pk.val) 16) (params (vParamSet pk.set)).n 8
    (by rw [hl]; exact (lemma_sizes _).2.2.1)).1
  have := lemma_sb (vParamSet pk.set) (by8 s.val) (by8 s1.val) (by8 vt1.val) _ (by kl) (by kl) b1 b2 ho.1
    (fun i hi => ho.2.1 i (by rw [← ho.1]; exact hi)) (by rw [a1]; exact w6)
  rw [d2, this]

@[step] theorem frodo.kem.work_len_spec (set : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.kem.work_len set ⦃ r =>
      (r.val : Int) = Kem.work_len_spec (vParamSet set) ⦄ := by
  unfold fastfrodo.frodo.kem.work_len
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  st ⟨i, a⟩
  st ⟨i1, b⟩
  st ⟨i2, c⟩
  st ⟨i3, d1, d2, d3⟩
  st ⟨r, e⟩
  kl

@[step] theorem frodo.kem.compare_spec (set : fastfrodo.frodo.params.ParamSet) (b1 : Aeneas.Std.Slice Std.U8) (b2 : Aeneas.Std.Slice Std.U8) (c1 : Aeneas.Std.Slice Std.U8) (c2 : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 b1.val) = 16 * (params (vParamSet set)).n)
    (h2 : Seq.len (by8 b2.val) = Seq.len (by8 b1.val))
    (h3 : Seq.len (by8 c1.val) = 128)
    (h4 : Seq.len (by8 c2.val) = 128) :
    fastfrodo.frodo.kem.compare set b1 b2 c1 c2 ⦃ r =>
      (r.val = 0 ↔ mat (params (vParamSet set)) (by8 b1.val) 8 (params (vParamSet set)).n = mat (params (vParamSet set)) (by8 b2.val) 8 (params (vParamSet set)).n ∧ mat (params (vParamSet set)) (by8 c1.val) 8 8 = mat (params (vParamSet set)) (by8 c2.val) 8 8) ⦄ := by
  unfold fastfrodo.frodo.kem.compare
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  st with (frodo.codec.difference_spec (n1 := 8) (n2 := (params (vParamSet set)).n)) ⟨d1, a⟩
  st with (frodo.codec.difference_spec (n1 := 8) (n2 := 8)) ⟨d2, b⟩
  rw [← a, ← b]
  simp

@[step] theorem frodo.kem.received_spec (set : fastfrodo.frodo.params.ParamSet) (kept : Aeneas.Std.Slice Std.U8) (c1 : Aeneas.Std.Slice Std.U8) (space : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 c1.val) = packed_len (params (vParamSet set)))
    (h2 : Seq.len (by8 space.val) = 16 * (params (vParamSet set)).n)
    (h3 : Seq.len (by8 kept.val) = 0 ∨ Seq.len (by8 kept.val) = 16 * (params (vParamSet set)).n ∧ mat (params (vParamSet set)) (by8 kept.val) 8 (params (vParamSet set)).n = unpack (params (vParamSet set)) (by8 c1.val) 8 (params (vParamSet set)).n) :
    fastfrodo.frodo.kem.received set kept c1 space ⦃ r space' =>
      Seq.len (by8 r.val) = 16 * (params (vParamSet set)).n ∧
      mat (params (vParamSet set)) (by8 r.val) 8 (params (vParamSet set)).n = unpack (params (vParamSet set)) (by8 c1.val) 8 (params (vParamSet set)).n ⦄ := by
  unfold fastfrodo.frodo.kem.received
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  have hz := lemma_sizes (vParamSet set)
  st ⟨b, hb⟩
  split
  · have : 8 * Seq.len (by8 c1.val) = (params (vParamSet set)).log_q * (8 * (params (vParamSet set)).n) := by rw [h1]; exact hz.1
    st with (frodo.codec.unpack_spec (n1 := 8) (n2 := (params (vParamSet set)).n)) ⟨s1, a1, a2⟩
    exact ⟨by kl, a2⟩
  · rename_i h
    simp only [WP.spec_ok]
    rcases h3 with h3 | h3
    · exact absurd (by simpa [hb] using h3) h
    · exact h3

@[step] theorem frodo.kem.keep_spec (set : fastfrodo.frodo.params.ParamSet) (b1 : Aeneas.Std.Slice Std.U8)  :
    fastfrodo.frodo.kem.keep set b1 ⦃ r =>
      (Seq.len (by8 r.val) = 0 ∨ (by8 r.val) = (by8 b1.val)) ⦄ := by
  unfold fastfrodo.frodo.kem.keep
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  have := len_val8 b1
  st ⟨i, hi⟩
  st with ite_ok ⟨len, l1, l2⟩
  have hl : len.val = 0 ∨ len.val = Seq.len (by8 b1.val) := by
    by_cases h : i = 16#u32
    · exact .inl (by rw [l1 h]; rfl)
    · exact .inr (by rwa [l2 h])
  st ⟨kept, a⟩
  st ⟨part, x, c1, _, c2, _⟩
  st ⟨s, back, d1, d2, d3⟩
  st ⟨s1, e1, e2⟩
  rw [d3]
  rcases hl with hl | hl
  · exact .inl (by omega)
  · exact .inr (by rw [e1, c2, take_all _ _ (by omega)])

@[step] theorem frodo.kem.decrypt_into_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet) (st : Aeneas.Std.Slice Std.U8) (c1 : Aeneas.Std.Slice Std.U8) (c2 : Aeneas.Std.Slice Std.U8) (b1 : Aeneas.Std.Slice Std.U8) (c : Aeneas.Std.Slice Std.U8) (m : Aeneas.Std.Slice Std.U8) (scratch : Aeneas.Std.Slice Std.U8) (u : Aeneas.Std.Slice Std.U8)
    (hc1 : form = Outside.form)
    (h1 : Seq.len (by8 st.val) = 16 * (params (vParamSet set)).n)
    (h2 : all_small (by8 st.val))
    (h3 : Seq.len (by8 c1.val) = packed_len (params (vParamSet set)))
    (h4 : Seq.len (by8 c2.val) = c2_len (params (vParamSet set)))
    (h5 : Seq.len (by8 b1.val) = 16 * (params (vParamSet set)).n)
    (h6 : Seq.len (by8 c.val) = 128)
    (h7 : Seq.len (by8 m.val) = 128)
    (h8 : Seq.len (by8 scratch.val) = product_spec_scratch_len form (vParamSet set))
    (h9 : Seq.len (by8 u.val) = (params (vParamSet set)).len_sec / 8) :
    fastfrodo.frodo.kem.decrypt_into form set st c1 c2 b1 c m scratch u ⦃ b1' c' m' scratch' u' =>
      Seq.len (by8 b1'.val) = Seq.len (by8 b1.val) ∧
      Seq.len (by8 c'.val) = 128 ∧
      Seq.len (by8 scratch'.val) = Seq.len (by8 scratch.val) ∧
      Seq.len (by8 u'.val) = Seq.len (by8 u.val) ∧
      mat (params (vParamSet set)) (by8 b1'.val) 8 (params (vParamSet set)).n = unpack (params (vParamSet set)) (by8 c1.val) 8 (params (vParamSet set)).n ∧
      mat (params (vParamSet set)) (by8 c'.val) 8 8 = unpack (params (vParamSet set)) (by8 c2.val) 8 8 ∧
      (by8 u'.val) = decrypt (params (vParamSet set)) (st_from_bytes (params (vParamSet set)) (by8 st.val)) (unpack (params (vParamSet set)) (by8 c1.val) 8 (params (vParamSet set)).n) (unpack (params (vParamSet set)) (by8 c2.val) 8 8) ⦄ := by
  unfold fastfrodo.frodo.kem.decrypt_into
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  have hz := lemma_sizes (vParamSet set)
  have g1 : 8 * Seq.len (by8 c1.val) = (params (vParamSet set)).log_q * (8 * (params (vParamSet set)).n) := by rw [h3]; exact hz.1
  have g2 : 8 * Seq.len (by8 c2.val) = (params (vParamSet set)).log_q * (8 * 8) := by rw [h4]; exact hz.2.2.2.1
  st with (frodo.codec.unpack_spec (n1 := 8) (n2 := (params (vParamSet set)).n)) ⟨b11, a1, a2⟩
  st with (frodo.codec.unpack_spec (n1 := 8) (n2 := 8)) ⟨c3, d1, d2⟩
  st ⟨scratch1, e1, e2⟩
  st ⟨m1, f1, f2⟩
  st ⟨u1, k1, k2⟩
  refine ⟨a1, by kl, e1, k1, a2, d2, ?_⟩
  rw [k2, lemma_bs _ _ _ _ (by kl) (by kl) f1 f2, a2, d2, (lemma_st_bytes _ _ h1).2]; rfl

end FrodoAsm.Verus.Kem
