import Rust.Proof.Code.KemKit

/-! Functions of frodo::kem meet their Verus contracts. -/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [Outside] [Contracts]

attribute [-step] core.slice.Slice.split_at.spec core.slice.Slice.split_at_mut.spec
  core.slice.Slice.copy_from_slice.step_spec alloc.vec.from_elem_spec Aeneas.Std.Array.to_slice_mut_spec
  as_slice_spec as_mut_slice_spec Contracts.sample frodo.buf.Heap.bytes_mut_spec frodo.buf.Lanes.zeroed_spec
attribute [local step] kem_split8 kem_split8_mut copy8 zeros8 to_slice8 to_slice8_mut as_slice8 as_mut_slice8 sample8 clone8
  heap_mut8 zero25

@[step] theorem frodo.kem.begin_noise_spec (engine : fastfrodo.frodo.hash.Engine) (set : fastfrodo.frodo.params.ParamSet) (domain : Std.U8) (seed : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Array Std.U64 25#usize) (stream : Aeneas.Std.Slice Std.U8) (a : Aeneas.Std.Array Std.U64 25#usize) (input : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (h1 : Seq.len (by8 seed.val) ≤ 64)
    (h2 : (by64 b.val) = zero_lanes)
    (h3 : 32 * (params (vParamSet set)).n ≤ Seq.len (by8 stream.val) ∧ Seq.len (by8 stream.val) ≤ 65536)
    (h4 : mod (Seq.len (by8 stream.val) : Int) (rate (vParamSet set) : Int) = 0)
    (h5 : Seq.len (by8 input.val) ≤ Seq.len (by8 stream.val))
    (h6 : mod (Seq.len (by8 input.val) : Int) (rate (vParamSet set) : Int) = 0) :
    fastfrodo.frodo.kem.begin_noise engine set domain seed b stream a input ⦃ r b' stream' a' =>
      Seq.len (by8 stream'.val) = Seq.len (by8 stream.val) ∧
      (16 * (params (vParamSet set)).n ≤ r.val ∧ r.val ≤ Seq.len (by8 stream.val)) ∧
      mod ((Seq.len (by8 stream.val) : Int) - (r.val : Int)) (rate (vParamSet set) : Int) = 0 ∧
      (by64 a'.val) = absorb_blocks (by64 a.val) (by8 input.val) (rate (vParamSet set)) ∧
      (
      let whole : Seq u8 := shake (params (vParamSet set)) (Seq.add (Seq.push (Seq.empty : Seq u8) domain.bv) (by8 seed.val)) (8 * Seq.len (by8 stream.val))
      let wide : Int := 16 * ((params (vParamSet set)).n : Int)
      Seq.len whole = Seq.len (by8 stream.val) ∧ Seq.take (by8 stream'.val) wide = Seq.take whole wide ∧ Seq.add (Seq.take (Seq.skip (by8 stream'.val) wide) ((r.val : Int) - wide)) (squeezed (by64 b'.val) (rate (vParamSet set)) (asNat ((Seq.len whole : Int) - (r.val : Int)))) = Seq.skip whole wide) ⦄ := by
  unfold fastfrodo.frodo.kem.begin_noise
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  have := len_val8 input
  have hr := kem_rate_cases (vParamSet set)
  st ⟨b1, hb1⟩
  st ⟨needed, n1, n2, n3⟩
  st with ite_ok ⟨lead, l1, l2⟩
  have hl : (lead.val = needed.val ∧ input.len.val < needed.val) ∨ (lead.val = input.len.val ∧ needed.val ≤ input.len.val) := by
    by_cases h : input.len < needed
    · exact .inl ⟨by rw [l1 h], by scalar_tac⟩
    · exact .inr ⟨by rw [l2 h], by scalar_tac⟩
  have hm : mod (lead.val : Int) (rate (vParamSet set)) = 0 := by
    rcases hl with h | h
    · rw [h.1]; exact n1
    · rw [h.1, this]; exact h6
  have hle : lead.val ≤ Seq.len (by8 stream.val) := by kl
  st ⟨first, s, back, a1, a2, a3, a4, a5⟩
  st ⟨beside, alone, back1, c1, c2, c3, c4, c5⟩
  st ⟨i, hi⟩
  have g1 : mod (Seq.len (by8 input.val) : Int) i.val = 0 := by rw [hi]; exact h6
  st ⟨a', b2, beside1, d1, d2, d3, d4⟩
  have g0 : mod (Seq.len (by8 alone.val) : Int) (rate (vParamSet set)) = 0 := by
    have := lemma_whole_difference lead.val (Seq.len (by8 input.val)) (rate (vParamSet set)) (by omega) hm h6
    rw [← this]; congr 1; omega
  have g2 : mod (Seq.len (by8 alone.val) : Int) i.val = 0 := by rw [hi]; exact g0
  st ⟨b3, alone1, e1, e2, e3⟩
  rw [hi] at d1 d3 d4 e2 e3
  have f1 := c5 beside1 alone1 (by kl) (by kl)
  have f2 := a5 (back1 (beside1, alone1)) s (by rw [f1, Seq.len_add]; omega) (by kl)
  have hb : Seq.len (by8 beside.val) = Seq.len (by8 input.val) := by omega
  have ap := lemma_squeezed_append (by64 b1.val) (rate (vParamSet set)) (Seq.len (by8 beside.val)) (Seq.len (by8 alone.val)) hr
    (by rw [hb]; exact h6) g0
  have hs2 : Seq.len (by8 beside.val) + Seq.len (by8 alone.val) = lead.val := by omega
  rw [hs2, ← d4, ← d3, ← e2, ← e3, ← f1] at ap
  have f3 : Seq.len (by8 (back (back1 (beside1, alone1), s)).val) = Seq.len (by8 stream.val) := by
    rw [f2, Seq.len_add, f1, Seq.len_add]; omega
  have re := lemma_resumed (by64 b1.val) (by64 b3.val) (rate (vParamSet set)) (by8 (back (back1 (beside1, alone1), s)).val) lead.val
    (16 * (params (vParamSet set)).n) hr (by omega) hm (by rw [f3]; exact h4)
    (by rw [f2, take_add _ _ _ (by rw [f1, Seq.len_add]; omega), ap.1]) ap.2
  rw [f3] at re
  rw [← hb1, lemma_squeezed_len]
  push_cast at re
  exact ⟨f3, by omega, by omega, re.1, d1, rfl, re.2.1, re.2.2⟩

@[step] theorem frodo.kem.key_matrices_into_spec (engine : fastfrodo.frodo.hash.Engine) (set : fastfrodo.frodo.params.ParamSet) (generator : fastfrodo.frodo.product.Generator) (seed_se : Aeneas.Std.Slice Std.U8) (pk : Aeneas.Std.Slice Std.U8) (secret : Aeneas.Std.Slice Std.U8) (a : Aeneas.Std.Array Std.U64 25#usize)
    (hc1 : Engine.chosen engine)
    (h1 : Generator.wf generator (vParamSet set))
    (h2 : Seq.len (by8 seed_se.val) ≤ 64)
    (h3 : Seq.len (by8 pk.val) = pk_len (params (vParamSet set)))
    (h4 : Seq.len (by8 secret.val) = 16 * (params (vParamSet set)).n)
    (h5 : (by64 a.val) = zero_lanes) :
    fastfrodo.frodo.kem.key_matrices_into engine set generator seed_se pk secret a ⦃ r pk' secret' a' =>
      Seq.len (by8 pk'.val) = Seq.len (by8 pk.val) ∧
      Seq.len (by8 secret'.val) = Seq.len (by8 secret.val) ∧
      all_small (by8 secret'.val) ∧
      Seq.take (by8 pk'.val) 16 = Seq.take (by8 pk.val) 16 ∧
      (
      let p : Params := params (vParamSet set)
      let t1 : Seq (Seq Int) × Seq (Seq Int) := key_matrices p (by8 seed_se.val)
      let st : Seq (Seq Int) := t1.1
      let e : Seq (Seq Int) := t1.2
      smat (by8 secret'.val) 8 p.n = st ∧ Seq.skip (by8 pk'.val) 16 = pack p (mat_add p (mat_mul p (generate p (by8 generator.seed.val)) (transpose st)) e) p.n 8) ∧
      r.val ≤ Seq.len (by8 pk'.val) ∧
      mod (r.val : Int) (rate (vParamSet set) : Int) = 0 ∧
      (by64 a'.val) = absorb_blocks zero_lanes (Seq.take (by8 pk'.val) (r.val : Int)) (rate (vParamSet set)) ⦄ := by
  unfold fastfrodo.frodo.kem.key_matrices_into
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  have := product_len_le engine.form (vParamSet set)
  st ⟨wide, hw⟩
  st ⟨stream_len, t1, t2, t3⟩
  st ⟨scratch_len, u1, u2⟩
  st ⟨product_len, v1⟩
  st ⟨i, hi⟩
  st ⟨i1, hi1⟩
  st ⟨i2, hi2⟩
  st ⟨i3, hi3⟩
  st ⟨space, hsp⟩
  st ⟨s, bk0, a1, _⟩
  st ⟨s1, bk1, a2⟩
  st ⟨product, rest, bk2, a3, a4, _, _, _⟩
  st ⟨scratch, rest1, bk3, a5, a6, _, _, _⟩
  st ⟨stream, bk4, a7⟩
  st ⟨b, hb⟩
  st with none8 ⟨none1, z1, z2⟩
  have hsl : Seq.len (by8 stream.val) = stream_len.val := by omega
  have g1 : mod (Seq.len (by8 stream.val) : Int) (rate (vParamSet set)) = 0 := by rw [hsl]; exact t1
  have g2 : mod (Seq.len (by8 none1.val) : Int) (rate (vParamSet set)) = 0 := by rw [z2]; exact mod_zero_rate _
  st ⟨lead, a1', stream1, a2', c1, c2, c3, c4, c5, c6, c7, c8⟩
  rw [z1, absorb_nil _ _ (by kl), h5] at c5
  st ⟨st0, rest2, bk5, d1, d2, d3, d4, _⟩
  st ⟨table, ht⟩
  st ⟨st1, e1, e2⟩
  have hw' : (wide.val : Int) = (16 * ((params (vParamSet set)).n : Int)) := by omega
  rw [d3, hw', c7] at e2
  have kk := key_of_stream (vParamSet set) _ (by8 seed_se.val) _ _ ht (by rw [c6]; rfl) (by omega) e2
  have := kk.2
  st ⟨i4, hi4, _⟩
  have g3 : mod ((Seq.len (by8 rest2.val) : Int) - i4.val) (rate (vParamSet set)) = 0 := by rw [← c4]; congr 1; omega
  st ⟨done1, pk1, x1, x2, x3, rest3, a3', f1, f2, f3, f4, f5, f6, f7, f8⟩
  st ⟨secret1, k1, k2⟩
  have r1 : (i4.val : Int) = lead.val - (16 * ((params (vParamSet set)).n : Int)) := by omega
  have r2 : (Seq.len (by8 rest2.val) : Int) - i4.val = (Seq.len (by8 stream.val) : Int) - lead.val := by omega
  rw [r2, r1, d4, hw'] at f4
  rw [c6] at c8
  rw [c8] at f4
  have ea := lemma_as (vParamSet set) (by8 generator.seed.val) (by8 st1.val) _ _ (arr_len8 _) (by omega)
    (by rw [(lemma_samples_of _ _).2]
        have := len_skip8 _ (16 * ((params (vParamSet set)).n : Int)) (by omega) (by rw [c6]; omega)
        have := len_take8 _ (16 * ((params (vParamSet set)).n : Int)) (by omega) (by rw [this]; omega)
        omega)
    (by have := len_take8 (by8 rest3.val) (16 * ((params (vParamSet set)).n : Int)) (by omega) (by omega); omega) f4
  rw [k1, kk.1]
  exact ⟨f1, by omega, this, f3, rfl, by rw [f5, ea], f6, f7, f8⟩

set_option hygiene false in
/-- Side conditions from plain bounds. -/
local macro "kb" : tactic => `(tactic| first
  | with_reducible assumption | omega | (simp only [UScalar.ofNatCore_val_eq]; first | done | omega)
  | exact hc1.1 | exact hc1.2 | fail "side condition")

local syntax "sb " ("with " term:max)? "⟨" Lean.binderIdent,* "⟩" : tactic
local macro_rules
  | `(tactic| sb ⟨$xs,*⟩) => `(tactic| step -grind -threadGrindState as ⟨$xs,*⟩ by kb)
  | `(tactic| sb with $t ⟨$xs,*⟩) => `(tactic| step -grind -threadGrindState with $t as ⟨$xs,*⟩ by kb)

attribute [local irreducible] params shake noise_matrices generate smat mat pack mat_add mat_mul rate packed_len
  all_small mod Seq.take Seq.skip Seq.add by8 by64 noise_len ready samples samples_of squeezed

@[step] theorem frodo.kem.packed_product_spec (engine : fastfrodo.frodo.hash.Engine) (set : fastfrodo.frodo.params.ParamSet) (generator : fastfrodo.frodo.product.Generator) (seed_se : Aeneas.Std.Slice Std.U8) (c1 : Aeneas.Std.Slice Std.U8) (product : Aeneas.Std.Slice Std.U8) (stream : Aeneas.Std.Slice Std.U8) (scratch : Aeneas.Std.Slice Std.U8) (a : Aeneas.Std.Array Std.U64 25#usize)
    (hc1 : Engine.chosen engine)
    (h1 : Generator.wf generator (vParamSet set))
    (h2 : Seq.len (by8 seed_se.val) ≤ 64)
    (h3 : Seq.len (by8 c1.val) = packed_len (params (vParamSet set)))
    (h4 : Seq.len (by8 product.val) = 16 * (params (vParamSet set)).n)
    (h5 : (Seq.len (by8 stream.val) : Int) = noise_len (vParamSet set))
    (h6 : Seq.len (by8 scratch.val) = product_spec_scratch_len engine.form (vParamSet set))
    (h7 : (by64 a.val) = zero_lanes) :
    fastfrodo.frodo.kem.packed_product engine set generator seed_se c1 product stream scratch a ⦃ r stream' c1' product' scratch' a' =>
      Seq.len (by8 c1'.val) = Seq.len (by8 c1.val) ∧
      Seq.len (by8 r.1.val) = 16 * (params (vParamSet set)).n ∧
      Seq.len (by8 r.2.1.val) = 128 ∧
      all_small (by8 r.1.val) ∧
      ready engine.form (by8 scratch'.val) (by8 r.1.val) (params (vParamSet set)).n ∧
      (
      let p : Params := params (vParamSet set)
      let t1 : Seq (Seq Int) × Seq (Seq Int) × Seq (Seq Int) := noise_matrices p (by8 seed_se.val)
      let s1 : Seq (Seq Int) := t1.1
      let e1 : Seq (Seq Int) := t1.2.1
      let e2 : Seq (Seq Int) := t1.2.2
      smat (by8 r.1.val) 8 p.n = s1 ∧ (by8 c1'.val) = pack p (mat_add p (mat_mul p s1 (generate p (by8 generator.seed.val))) e1) 8 p.n ∧ smat (by8 r.2.1.val) 8 8 = e2) ∧
      r.2.2.val ≤ Seq.len (by8 c1'.val) ∧
      mod (r.2.2.val : Int) (rate (vParamSet set) : Int) = 0 ∧
      (by64 a'.val) = absorb_blocks zero_lanes (Seq.take (by8 c1'.val) (r.2.2.val : Int)) (rate (vParamSet set)) ⦄ := by
  unfold fastfrodo.frodo.kem.packed_product
  obtain ⟨-, -, -, -, -, -, -, -, -, hmax, hn1, hn2, hn3, -, -, -, -, -, -, hr1, hr2, hp1, -, hz1, hz2, hz3, -⟩ :=
    sizes (vParamSet set)
  have g1 : mod (Seq.len (by8 stream.val) : Int) (rate (vParamSet set)) = 0 := by rw [h5]; exact (lemma_noise_len _).1
  rw [← h5] at hz1 hz2 hz3
  try simp only [seed_a_eq, small_eq, slack_eq]
  sb ⟨wide, hw⟩
  sb ⟨state, hb⟩
  sb with none8 ⟨none1, z1, z2⟩
  have g2 : mod (Seq.len (by8 none1.val) : Int) (rate (vParamSet set)) = 0 := by rw [z2]; exact mod_zero_rate _
  sb ⟨lead, b, stream1, a1, c1', c2, c3, c4, c5, c6, c7, c8⟩
  rw [z1, absorb_nil _ _ (by kb), h7] at c5
  sb ⟨s1, rest, bk5, d1, d2, d3, d4, _⟩
  replace d2 : (Seq.len (by8 rest.val) : Int) = Seq.len (by8 stream.val) - 16 * ((params (vParamSet set)).n : Int) := by omega
  sb ⟨cdf, ht⟩
  sb ⟨s11, e1, e2⟩
  have hw' : (wide.val : Int) = (16 * ((params (vParamSet set)).n : Int)) := by omega
  rw [d3, hw', c7] at e2
  have sm := small_of_first (vParamSet set) _ _ _ ht (by kb) (by kb) e2
  sb ⟨i4, hi4, _⟩
  have g3 : mod ((Seq.len (by8 rest.val) : Int) - i4.val) (rate (vParamSet set)) = 0 := by rw [← c4]; congr 1; omega
  sb ⟨absorbed, c11, scratch1, product1, x3, rest1, a2, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
  sb ⟨s, rest2, bk6, m1, m2, m3, m4, _⟩
  replace m2 : (Seq.len (by8 rest2.val) : Int) = Seq.len (by8 stream.val) - 32 * ((params (vParamSet set)).n : Int) := by omega
  sb ⟨e2', s2, bk7, o1, o2, o3, o4, _⟩
  clear o2
  replace o1 : Seq.len (by8 e2'.val) = 128 := o1
  replace o3 : by8 e2'.val = Seq.take (by8 rest2.val) 128 := o3
  sb ⟨e21, q1, q2⟩
  have r1 : (i4.val : Int) = lead.val - (16 * ((params (vParamSet set)).n : Int)) := by omega
  have r2 : (Seq.len (by8 rest.val) : Int) - i4.val = (Seq.len (by8 stream.val) : Int) - lead.val := by omega
  rw [r2, r1, d4, hw'] at f4 f6
  rw [c6] at c8
  rw [c8] at f4 f6
  have hlen : 32 * ((params (vParamSet set)).n : Int) + 128 ≤ Seq.len (by8 stream.val) := by kb
  rw [take_skip _ _ _ (32 * ((params (vParamSet set)).n : Int)) (by omega) (by omega) (by rw [c6]; omega) (by omega)] at f4
  rw [o3, m4, hw', f6, skip_skip _ _ _ (32 * ((params (vParamSet set)).n : Int)) (by omega) (by omega) (by rw [c6]; omega) (by omega),
    take_skip _ _ _ ((32 * (params (vParamSet set)).n + 128 : Nat) : Int) (by omega) (by omega) (by rw [c6]; omega) (by omega)] at q2
  rw [Seq.take] at e2
  have nz := lemma_noise (vParamSet set) _ (by8 seed_se.val) _ _ _ _ ht (by rw [c6]; rfl) (by rw [c6]; omega) e2 (lemma_samples_of _ _).1 q2
  have k1 := Seq.len_subrange _ (16 * ((params (vParamSet set)).n : Int)) (32 * ((params (vParamSet set)).n : Int))
    (by omega) (by omega) (by rw [c6]; omega)
  have k2 := len_take8 (by8 rest1.val) (16 * ((params (vParamSet set)).n : Int)) (by omega) (by omega)
  have sa := lemma_sa (vParamSet set) (by8 generator.seed.val) (by8 s11.val) _ _ (arr_len8 _) (by omega)
    (by rw [(lemma_samples_of _ _).2]; omega) (by omega) f4
  rw [nz]
  exact ⟨f1, by omega, by omega, sm, f3, rfl, by rw [f5, sa], rfl, f7, f8, f9⟩

@[step] theorem frodo.kem.noisy_product_spec (engine : fastfrodo.frodo.hash.Engine) (set : fastfrodo.frodo.params.ParamSet) (generator : fastfrodo.frodo.product.Generator) (seed_se : Aeneas.Std.Slice Std.U8) (product : Aeneas.Std.Slice Std.U8) (stream : Aeneas.Std.Slice Std.U8) (scratch : Aeneas.Std.Slice Std.U8) (a : Aeneas.Std.Array Std.U64 25#usize) (input : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (h1 : Generator.wf generator (vParamSet set))
    (h2 : Seq.len (by8 seed_se.val) ≤ 64)
    (h3 : Seq.len (by8 product.val) = 16 * (params (vParamSet set)).n)
    (h4 : (Seq.len (by8 stream.val) : Int) = noise_len (vParamSet set))
    (h5 : Seq.len (by8 scratch.val) = product_spec_scratch_len engine.form (vParamSet set))
    (h6 : mod (Seq.len (by8 input.val) : Int) (rate (vParamSet set) : Int) = 0)
    (h7 : (Seq.len (by8 input.val) : Int) ≤ noise_len (vParamSet set)) :
    fastfrodo.frodo.kem.noisy_product engine set generator seed_se product stream scratch a input ⦃ r stream' product' scratch' a' =>
      Seq.len (by8 product'.val) = Seq.len (by8 product.val) ∧
      Seq.len (by8 r.1.val) = 16 * (params (vParamSet set)).n ∧
      Seq.len (by8 r.2.1.val) = 16 * (params (vParamSet set)).n ∧
      Seq.len (by8 r.2.2.val) = 128 ∧
      all_small (by8 r.1.val) ∧
      ready engine.form (by8 scratch'.val) (by8 r.1.val) (params (vParamSet set)).n ∧
      (by64 a'.val) = absorb_blocks (by64 a.val) (by8 input.val) (rate (vParamSet set)) ∧
      (
      let p : Params := params (vParamSet set)
      let t1 : Seq (Seq Int) × Seq (Seq Int) × Seq (Seq Int) := noise_matrices p (by8 seed_se.val)
      let s1 : Seq (Seq Int) := t1.1
      let e1 : Seq (Seq Int) := t1.2.1
      let e2 : Seq (Seq Int) := t1.2.2
      smat (by8 r.1.val) 8 p.n = s1 ∧ mat p (by8 r.2.1.val) 8 p.n = mat_add p (mat_mul p s1 (generate p (by8 generator.seed.val))) e1 ∧ smat (by8 r.2.2.val) 8 8 = e2) ⦄ := by
  unfold fastfrodo.frodo.kem.noisy_product
  obtain ⟨-, -, -, -, -, -, -, -, -, hmax, hn1, hn2, hn3, -, -, -, -, -, -, hr1, hr2, hp1, -, hz1, hz2, hz3, -⟩ :=
    sizes (vParamSet set)
  have g1 : mod (Seq.len (by8 stream.val) : Int) (rate (vParamSet set)) = 0 := by rw [h4]; exact (lemma_noise_len _).1
  rw [← h4] at hz1 hz2 hz3
  try simp only [seed_a_eq, small_eq, slack_eq]
  have := len_val8 input
  rw [← h4] at h7
  sb ⟨wide, hw⟩
  sb ⟨ab, _⟩
  sb with ite_ok ⟨early, l1, l2⟩
  have hl : early.val = 0 ∨ early.val = Seq.len (by8 input.val) := by
    by_cases h : ab = true
    · exact .inl (by rw [l1 h]; rfl)
    · exact .inr (by rwa [l2 h])
  sb ⟨before, during, y1, y2, y3, y4⟩
  sb ⟨b1, hb⟩
  have g2 : mod (Seq.len (by8 before.val) : Int) (rate (vParamSet set)) = 0 := by
    rcases hl with h | h
    · rw [y1, h]; exact mod_zero_rate _
    · rw [y1, h]; exact h6
  have g4 : mod (Seq.len (by8 during.val) : Int) (rate (vParamSet set)) = 0 := by
    rcases hl with h | h
    · rw [y2, h]; exact h6
    · rw [y2, h, Nat.sub_self]; exact mod_zero_rate _
  have y5 : Seq.len (by8 before.val) ≤ Seq.len (by8 input.val) ∧ Seq.len (by8 during.val) ≤ Seq.len (by8 input.val) := by omega
  have y6 : early.val ≤ Seq.len (by8 input.val) := by omega
  clear hl y2 l1 l2
  sb ⟨lead, b, stream1, a1, c1', c2, c3, c4, c5, c6, c7, c8⟩
  sb ⟨s1, rest, bk5, d1, d2, d3, d4, _⟩
  replace d2 : (Seq.len (by8 rest.val) : Int) = Seq.len (by8 stream.val) - 16 * ((params (vParamSet set)).n : Int) := by omega
  sb ⟨cdf, ht⟩
  sb ⟨s11, e1, e2⟩
  have hw' : (wide.val : Int) = (16 * ((params (vParamSet set)).n : Int)) := by omega
  rw [d3, hw', c7] at e2
  have sm := small_of_first (vParamSet set) _ _ _ ht (by kb) (by kb) e2
  sb ⟨i4, hi4, _⟩
  sb ⟨s, tail, bk6, m1, m2, m3, m4, m5⟩
  have r2 : (Seq.len (by8 tail.val) : Int) = (Seq.len (by8 stream.val) : Int) - lead.val := by omega
  have m6 := fun t (h : Seq.len (by8 t.val) = Seq.len (by8 tail.val)) => m5 s t m1 (h.trans m2)
  clear m2 m5
  have g3 : mod (Seq.len (by8 tail.val) : Int) (rate (vParamSet set)) = 0 := by rw [r2]; exact c4
  sb ⟨product1, scratch1, x3, tail1, a3, f1, f2, f3, f4, f5, f6, f7, _⟩
  have j1 := m6 tail1 f5
  have j2 : Seq.len (by8 (bk6 (s, tail1)).val) = Seq.len (by8 rest.val) := by rw [j1, Seq.len_add]; omega
  have hlen : 32 * ((params (vParamSet set)).n : Int) + 128 ≤ Seq.len (by8 stream.val) := by kb
  sb ⟨b11, rest2, bk7, n1, n2, n3, n4, _⟩
  replace n2 : (Seq.len (by8 rest2.val) : Int) = Seq.len (by8 stream.val) - 32 * ((params (vParamSet set)).n : Int) := by omega
  sb ⟨e2', s2, bk8, o1, o2, o3, o4, _⟩
  clear o2
  replace o1 : Seq.len (by8 e2'.val) = 128 := o1
  replace o3 : by8 e2'.val = Seq.take (by8 rest2.val) 128 := o3
  sb ⟨b12, p1, p2⟩
  sb ⟨e21, q1, q2⟩
  sb with (frodo.product.add_sa_spec (seed := by8 generator.seed.val) (s := by8 s11.val)) ⟨b13, t1, t2⟩
  have r1 : (i4.val : Int) = lead.val - (16 * ((params (vParamSet set)).n : Int)) := by omega
  rw [c6, ← r2, asNat_natCast, ← f6, ← r1, ← hw', ← d4, ← m3, ← j1, hw'] at c8
  rw [n3, c8, hw', take_skip _ _ _ (32 * ((params (vParamSet set)).n : Int)) (by omega) (by omega) (by rw [c6]; omega) (by omega)] at p2
  rw [o3, n4, c8, hw', skip_skip _ _ _ (32 * ((params (vParamSet set)).n : Int)) (by omega) (by omega) (by rw [c6]; omega) (by omega),
    take_skip _ _ _ ((32 * (params (vParamSet set)).n + 128 : Nat) : Int) (by omega) (by omega) (by rw [c6]; omega) (by omega)] at q2
  rw [Seq.take] at e2
  have nz := lemma_noise (vParamSet set) _ (by8 seed_se.val) _ _ _ _ ht (by rw [c6]; rfl) (by rw [c6]; omega) e2 p2 q2
  have sa := lemma_sa (vParamSet set) (by8 generator.seed.val) (by8 s11.val) _ _ (arr_len8 _) (by omega) (by omega) (by omega) t2
  have ab2 := lemma_absorb_blocks_append (by64 a.val) (by8 before.val) (by8 during.val) (rate (vParamSet set)) (by omega) g2
  rw [← c5, ← f7, y3, y4, kem_take_add_skip _ _ (by omega) (by omega)] at ab2
  rw [nz]
  exact ⟨f1, by omega, by omega, by omega, sm, f4, ab2.symm, rfl, sa, rfl⟩

end FrodoAsm.Verus.Kem
