import Rust.Proof.Code.KemKey
import Rust.Proof.Code.KemNoise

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

section

set_option hygiene false in
/-- Side conditions from plain bounds. -/
local macro "kb" : tactic => `(tactic| first
  | with_reducible assumption | omega | (simp only [UScalar.ofNatCore_val_eq]; first | done | omega)
  | exact hc1.1 | exact hc1.2 | fail "side condition")

local syntax "sb " ("with " term:max)? "⟨" Lean.binderIdent,* "⟩" : tactic
local macro_rules
  | `(tactic| sb ⟨$xs,*⟩) => `(tactic| step -grind -threadGrindState as ⟨$xs,*⟩ by kb)
  | `(tactic| sb with $t ⟨$xs,*⟩) => `(tactic| step -grind -threadGrindState with $t as ⟨$xs,*⟩ by kb)

attribute [local irreducible] params keygen keygen_internal shake key_matrices generate smat mat pack unpack mat_add
  mat_mul transpose rate pk_len sk_len seed_len packed_len all_small mod Seq.take Seq.skip Seq.add by8 by64

@[step] theorem frodo.kem.compute_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet) (seed : Aeneas.Std.Slice Std.U8)
    (hc1 : form = Outside.form)
    (h1 : Seq.len (by8 seed.val) = seed_len (params (vParamSet set))) :
    fastfrodo.frodo.kem.compute form set seed ⦃ r =>
      SecretKey.wf r ∧
      PublicKey.spec_set (SecretKey.spec_public r) = (vParamSet set) ∧
      SecretKey.spec_seed r = some (by8 seed.val) ⦄ := by
  unfold fastfrodo.frodo.kem.compute
  obtain ⟨-, -, -, ha16, hpk0, hsk0, -, hsd, -, hmax, hn1, hn2, -, hs1, hs2, hs3, hs4, hs5, -, hr1, -, hp1, -⟩ :=
    sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  have hlen := len_val8 seed
  sb ⟨⟩
  sb ⟨engine, _, hc1⟩
  sb ⟨i, hi⟩
  sb ⟨s, rest, a1, a2, a3, a4⟩
  replace a2 : Seq.len (by8 rest.val) = (params (vParamSet set)).len_se / 8 + 16 := by omega
  sb ⟨i1, hi1⟩
  sb ⟨seed_se, z, b1, b2, b3, b4⟩
  replace b2 : Seq.len (by8 z.val) = 16 := by omega
  sb with none8 ⟨none1, z1, z2⟩
  sb ⟨i2, hi2⟩
  sb ⟨pk, hpk⟩
  sb ⟨s1, bk1, c1, c2, c3⟩
  sb ⟨seed_a, s2, bk2, d1, d2, _, _, d5⟩
  replace d1 : Seq.len (by8 seed_a.val) = 16 := d1
  have d2' : Seq.len (by8 s2.val) = packed_len (params (vParamSet set)) := by rw [d2]; show _ - 16 = _; omega
  replace d5 := fun a (h : Seq.len (by8 a.val) = 16) => d5 a s2 h d2
  clear d2
  sb ⟨seed_a1, e1, e2⟩
  sb ⟨⟩
  sb ⟨g, g1, g2⟩
  sb ⟨i3, hi3⟩
  sb ⟨sk, hsk⟩
  sb ⟨s3, bk3, f1, f2⟩
  sb ⟨sk_s, rest1, bk4, k1, k2, _, _, k5⟩
  replace k2 : Seq.len (by8 rest1.val) = i2.val + 16 * (params (vParamSet set)).n + i.val := by omega
  sb ⟨sk_pk, rest2, bk5, l1, l2, _, _, l5⟩
  replace l2 : Seq.len (by8 rest2.val) = 16 * (params (vParamSet set)).n + i.val := by omega
  sb ⟨i4, hi4⟩
  sb ⟨st0, sk_pkh, bk6, m1, m2, _, _, m5⟩
  replace m2 : Seq.len (by8 sk_pkh.val) = i.val := by omega
  sb ⟨a, ha⟩
  sb ⟨out, bk7, n1, n2, n3⟩
  have j1 : by8 out.val = Seq.add (by8 seed_a1.val) (by8 s2.val) := by rw [n1, c3, d5 _ (by omega)]
  have j2 : Seq.len (by8 out.val) = pk_len (params (vParamSet set)) := by rw [j1, Seq.len_add]; kb
  sb ⟨done1, out1, st1, a', o1, o2, o3, o4, o5, o6, o7, o8, o9⟩
  have j3 : Seq.take (by8 out1.val) 16 = by8 g.seed.val := by rw [o4, j1, take_add _ _ _ (by omega), g1]
  have j4 := n3 out1
  rw [← j4] at o1 o6 o7 o9 j3
  have j5 := j3.symm
  sb ⟨pub, x, p1, p2, p3⟩
  sb ⟨s5, q1, q2⟩
  sb ⟨pkh, y, r1, r2, r3, _⟩
  clear r2
  sb ⟨sk_s1, t1, t2⟩
  sb ⟨s6, u1⟩
  simp only [PublicKey.spec_bytes] at u1
  have u2 : Seq.len (by8 s6.val) = pk_len (params (vParamSet set)) := by rw [u1, p3]; omega
  sb ⟨sk_pk1, v1, v2⟩
  sb ⟨sk_pkh1, w1, w2⟩
  sb ⟨zb, hsb⟩
  sb ⟨i6, hi6⟩
  sb ⟨s8, bk8, x1, x2, x3⟩
  have : ((0#usize).val : Int) + Seq.len (by8 seed.val) ≤ Seq.len (by8 s8.val) := by show (0 : Int) + _ ≤ _; kb
  sb ⟨s9, y1, y2⟩
  sb ⟨s10, q3, q4⟩
  sb ⟨pkh1, y', r4, r5, r6, _⟩
  clear r5
  sb ⟨s11, bk9, x4, x5, x6⟩
  sb ⟨s12, y3, y4⟩
  have hpkh : by8 pkh.val = shake (params (vParamSet set)) (by8 pub.pk.val) (params (vParamSet set)).len_sec := by
    have := p1.2.1
    rw [p2] at this
    rw [r3, q1, hi]; exact this
  have hpkh1 : by8 pkh1.val = by8 pkh.val := by rw [r6, q3, r3, q1]
  have hsk1 : Heap.view (bk3 (bk4 (sk_s1, bk5 (sk_pk1, bk6 (st1, sk_pkh1))))) =
      Seq.add (Seq.add (Seq.add (by8 s.val) (by8 pub.pk.val)) (by8 st1.val)) (by8 pkh.val) := by
    have e6 := m5 st1 sk_pkh1 (by omega) (by kb)
    have e5 := l5 sk_pk1 (bk6 (st1, sk_pkh1)) (by omega) (by rw [e6, Seq.len_add]; kb)
    have e4 := k5 sk_s1 (bk5 (sk_pk1, bk6 (st1, sk_pkh1))) (by omega) (by rw [e5, e6, Seq.len_add, Seq.len_add]; kb)
    rw [f2 _ (by rw [e4, e5, e6, Seq.len_add, Seq.len_add, Seq.len_add]; kb), e4, e5, e6, t1, v1, u1, w1, add_assoc8, add_assoc8]
  have h9 : Seq.take (by8 s9.val) (Seq.len (by8 seed.val)) = by8 seed.val := by
    rw [y2]; show Seq.take (Seq.add (Seq.add (Seq.take _ 0) _) _) _ = _
    rw [take_zero, take_add _ _ _ (by simp [Seq.add, Seq.len])]; simp only [Seq.add, List.nil_append]
  have hseed : Seq.take (by8 (bk9 s12).val) (i6.val : Int) = Seq.add (by8 seed.val) (by8 pkh.val) := by
    rw [x6 _ (by omega), y4, x4, x3 _ (by omega), hlen, h9, hpkh1, take_add _ _ _ (by rw [Seq.len_add]; omega)]
  have hseed0 : Seq.take (by8 (bk9 s12).val) (seed_len (params (vParamSet set)) : Int) = by8 seed.val := by
    rw [x6 _ (by omega), y4, x4, x3 _ (by omega), hlen, h9, add_assoc8, take_add _ _ _ (by omega)]
  have k8 : 8 * Seq.len (by8 seed_a.val) = 128 := by omega
  rw [k8, z1, add_nil, add_nil] at e2
  have kg := lemma_keygen (vParamSet set) (by8 seed.val) (by8 st1.val) (by8 pub.pk.val) (by8 pkh.val) (by
    simp only [cut]
    rw [← hi, ← hi1, ← a4, ← b3, ← b4, p3, j3]
    exact ⟨by omega, o5, by kb, g1.trans e2, o6, by rw [← p3]; exact hpkh⟩)
  rw [← hi, ← a3] at kg
  have pa := lemma_parts (params (vParamSet set)) (by8 s.val) (by8 pub.pk.val) (by8 st1.val) (by8 pkh.val) (by omega)
    (by rw [p3]; omega) (by rw [(kem_lemma_dimensions _).2.2]; omega)
  have h0 : i6.val ≠ 0 := by kb
  refine ⟨?_, p2, ?_⟩
  · simp only [SecretKey.wf, SecretKey.spec_seed, if_neg h0, p2, hsk1, pa, hseed0, hseed, is_loadable]
    refine ⟨p1, ⟨?_, kg.2, hpkh⟩, trivial, by omega, trivial, kg.1⟩
    simp only [Seq.len_add]; rw [p3]; kb
  · simp only [SecretKey.spec_seed, if_neg h0, p2, hseed0]

end

@[step] theorem frodo.kem.expand_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet) (seed : Aeneas.Std.Slice Std.U8)
    (hc1 : form = Outside.form)
    (h1 : Seq.len (by8 seed.val) = seed_len (params (vParamSet set))) :
    fastfrodo.frodo.kem.expand form set seed ⦃ r =>
      SecretKey.wf r ∧
      PublicKey.spec_set (SecretKey.spec_public r) = (vParamSet set) ∧
      SecretKey.spec_seed r = some (by8 seed.val) ⦄ := by
  unfold fastfrodo.frodo.kem.expand
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  st ⟨⟩
  st ⟨key, a1, a2, a3⟩
  st ⟨⟩
  exact ⟨a1, a2, a3⟩

@[step] theorem frodo.kem.load_seed_form_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet) (bytes : Aeneas.Std.Slice Std.U8)
    (hc1 : form = Outside.form) :
    fastfrodo.frodo.kem.load_seed_form form set bytes ⦃ r =>
      (r.isSome = true ↔ is_seed_form (params (vParamSet set)) (by8 bytes.val)) ∧
      (match r with
      | (.some key) => SecretKey.wf key ∧ PublicKey.spec_set (SecretKey.spec_public key) = (vParamSet set) ∧ SecretKey.spec_seed key = some (Seq.take (by8 bytes.val) (seed_len (params (vParamSet set)) : Int))
      | _ => true = true) ⦄ := by
  unfold fastfrodo.frodo.kem.load_seed_form
  have hs := sizes (vParamSet set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  have := len_val8 bytes
  st ⟨i1, hi1⟩
  st ⟨i2, hi2⟩
  st ⟨i3, hi3⟩
  split
  · rename_i h; simp only [bne_iff_ne, ne_eq] at h
    have : bytes.len.val ≠ i3.val := fun e => h (UScalar.eq_of_val_eq e)
    simp only [WP.spec_ok]; refine ⟨?_, trivial⟩; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hl; have := hl.1; omega
  rename_i h; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
  have := congrArg UScalar.val h
  st ⟨⟩
  st ⟨seed, x, a1, _, a3, _⟩
  st ⟨key, b1, b2, b3⟩
  st ⟨o, c1, c2⟩
  rw [b3] at c1 c2
  rw [b2] at c2
  st ⟨s, d1⟩
  subst d1
  simp only [Option.getD_some] at c2
  rw [a3, hi1] at b3 c2
  st ⟨c, e1⟩
  st ⟨b, e2⟩
  split
  · rename_i hb
    have := e1.1 (e2.1 hb)
    st ⟨⟩
    exact ⟨⟨fun _ => this ▸ c2.2, fun _ => rfl⟩, b1, b2, b3⟩
  · rename_i hb
    st ⟨w, _⟩
    refine ⟨fun h => by simp at h, fun hl => absurd (e2.2 (e1.2 (c2.1.trans hl.2.symm))) hb⟩

end FrodoAsm.Verus.Kem
