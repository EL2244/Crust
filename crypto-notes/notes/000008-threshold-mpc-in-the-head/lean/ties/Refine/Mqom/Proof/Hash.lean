import Refine.Mqom.Proof.Field
import Refine.Mqom.Proof.HashParts
import Refine.Mqom.Proof.Shake
/-! hash.rs, and the encoding of keys -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}
open tf_core.shake

theorem absorb_blocks {s x} (h : Absorbed s x) (l : Slice K) :
    hash.Prefix.new_loop0 ⟨0#usize, l.len⟩ l s ⦃ r => Absorbed r (x ++ l.val.flatMap (toBits ·.val)) ⦄ := by
  refine index_loop _ (fun k s => Absorbed s (x ++ (l.val.take k).flatMap (toBits ·.val))) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · intro i it it' s hi e h
    simp only [hash.Prefix.new_loop0.body, e, Std.lift, bind_tc_ok]
    step as ⟨b, hb⟩
    step as ⟨a, ha⟩
    step with Sponge.absorb_spec h as ⟨t, ht⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by scalar_tac), ← hb]
    simpa [ha] using ht
  · intro it it' s e h
    simp only [hash.Prefix.new_loop0.body, e, bind_tc_ok]
    simpa using h

theorem absorb_digests {s x} (h : Absorbed s x) (l : Slice Digest) :
    hash.Prefix.new_loop1 ⟨0#usize, l.len⟩ l s ⦃ r => Absorbed r (x ++ (l.val.map dig).flatMap toBits) ⦄ := by
  refine index_loop _ (fun k s => Absorbed s (x ++ ((l.val.take k).map dig).flatMap toBits)) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · intro i it it' s hi e h
    simp only [hash.Prefix.new_loop1.body, e, Std.lift, bind_tc_ok]
    step as ⟨b, hb⟩
    step with Sponge.absorb_spec h as ⟨t, ht⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by scalar_tac), ← hb]
    simpa [toBits_dig] using ht
  · intro it it' s e h
    simp only [hash.Prefix.new_loop1.body, e, bind_tc_ok]
    simpa using h

theorem message_spec (m : Slice U8) : hash.message m ⦃ d => dig d = xof 3 (bits m.val) 256 ⦄ := by
  simp only [hash.message, xof_eq, Shake.absorb, Shake.finish, Xof.bytes, outputAt_168, bind_tc_ok]
  exact (spec_ok _).2 (dig_output (Array.from_val ..))

theorem commitments_spec (h : Set P p) (salt : K) {leaves : Slice U8} {aux : Slice K} {C : Nat → Bits}
    (hC : ∀ e < P.tau, (C e).length = 256 * 2 ^ P.ell) (hl : bits leaves.val = (List.range P.tau).flatMap C)
    (ha : aux.val.length = P.tau) : hash.commitments p salt leaves aux ⦃ r => r.val.map dig = tab P.tau fun e =>
      xof 7 (toBits (BitVec.ofNat 8 e) ++ toBits salt.val ++ C e ++ toBits (aux.val.getD e 0).val) 256 ⦄ := by
  have := h.sizes
  have ht := h.tau
  have := usize_big
  have : 2 ^ P.ell ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
  have hl : Parts leaves p.tau.val (32 * 2 ^ P.ell) C := ht ▸ ⟨hl, fun e he => by rw [hC e he]; omega⟩
  have := hl.length
  unfold hash.commitments
  step as ⟨a, _⟩
  step with leaves_spec h as ⟨b, _⟩
  step as ⟨c, hc⟩
  · have : a.val * b.val ≤ 544 * 2048 := Nat.mul_le_mul (by omega) (by omega)
    omega
  step
  step
  step with heads_spec as ⟨heads, hh⟩
  step with append_spec as ⟨tails, hT, _⟩
  replace hT : Parts tails.deref p.tau.val 16 fun e => toBits (aux.val.getD e 0).val := by
    refine ⟨?_, fun _ _ => toBits_length _⟩
    rw [deref_val, hT, ht, ← ha, ← List.flatMap_map (f := (aux.val.getD · 0)) (g := (toBits ·.val))]
    exact congrArg (List.flatMap _) (List.ext_getElem (by simp) fun i h _ => by simp [h])
  step as ⟨d, _⟩
  step as ⟨n, hn⟩
  refine spec_mono (groups_spec hh hl hT (by omega) (by omega) _ (by omega)) fun r hr => ?_
  simp only [hr, ht, xof, List.append_assoc]

theorem batching_matrix_spec (h : Set P p) (c : Digest) : hash.batching_matrix p c ⦃ r =>
    Words (P := P) r.val (P.eta * P.m) (elem (xof 8 (toBits (dig c)) (128 * P.m))) ⦄ := by
  have := h.sizes
  have := usize_big
  unfold hash.batching_matrix
  step with equations_spec h as ⟨m, hm⟩
  step as ⟨n, hn⟩
  step as ⟨v, hv, hv'⟩
  simp only [xof_eq, Shake.absorb, Shake.finish, Xof.fill, outputAt_168, Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have l : v.slice.length = 16 * P.m := by rw [← hm, ← hn, ← hv']; rfl
  have e (s : Slice U8) : (alloc.vec.Vec.deref ⟨s⟩).val = s.val := deref_val _
  refine spec_mono (parse_spec h _ (k := 128 * P.m) ?_) fun r hr => ?_
  · rw [e, Slice.from_val, length_output]; omega
  rw [e, Slice.from_val, length_output, bits_output _ (d := 128 * P.m) (by omega), l, TfCore.ofBits_take _ (by omega),
    show 8 * (16 * P.m) / P.b = P.eta * P.m by cases h <;> rfl] at hr
  rw [toBits_dig, ← Array.val_to_slice]
  exact hr

theorem pk_bits {k : keys.PublicKey} (h : Set P k.params) : (pkOf P k).bits = bits k.seed.val ++ bits k.y.val := by
  obtain ⟨-, -, ht, -, -, -, -, -, -, -, hm, -⟩ := h.sizes
  have hb := b_pos (P := P)
  rw [pkOf, PK.parse, PK.bits, ht, Faest.toBits_ofBits (by simp)]
  congr 1
  rw [← Faest.toBits_ofBits (n := 256) (l := bits k.y.val) (by simp)]
  refine congrArg toBits (bv_ext fun i hi => ?_)
  have : i / P.b < P.m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  simp only [pack, getLsbD_bvOfFn, Vector.getD, elem]
  simp [this, hi, Nat.mod_lt _ hb, Nat.div_add_mod]

theorem key_to_bytes_spec (k : keys.PublicKey) : k.to_bytes ⦃ b => b.val = k.seed.val ++ k.y.val ⦄ := by
  unfold keys.PublicKey.to_bytes
  step*
  simp only [*, Array.val_to_slice]
  refine List.ext_getElem! (by simp) fun i => ?_
  have h : k.seed.val.length = 32 := k.seed.property
  have : k.y.val.length = 32 := k.y.property
  by_cases i < 32 <;> by_cases i < 64 <;> simp_lists [h]

theorem key_from_bytes_spec (p : params.Params) (b : Std.Array U8 64#usize) : keys.PublicKey.from_bytes p b ⦃ k =>
    k.params = p ∧ k.seed.val = b.val.take 32 ∧ k.y.val = b.val.drop 32 ⦄ := by
  unfold keys.PublicKey.from_bytes
  simp only [Std.lift, bind_tc_ok]
  step with array_spec as ⟨s, hs⟩
  step with array_spec as ⟨y, hy⟩
  exact ⟨by simpa using hs, by rw [hy, List.take_of_length_le (by simp)]; simp⟩

theorem prefix_new_spec {k : keys.PublicKey} (h : Set P k.params) {pub : Pub P} {com₁ : Slice Digest} {answers : Slice K}
    (hk : pub.pk = pkOf P k) (hc : com₁.val.map dig = pub.com₁.toList)
    (ha : answers.val = pub.alphas.toList.flatMap fun a => [a.1, a.2]) :
    hash.Prefix.new k com₁ answers ⦃ s => PrefixOf s pub ⦄ := by
  have := h.sizes
  have := h.tau
  have := usize_big
  have : com₁.val.length = P.tau := by simpa using congrArg List.length hc
  have : answers.val.length = 2 * (P.tau - 2) := by simp [ha, List.length_flatMap, Nat.mul_comm]
  unfold hash.Prefix.new
  rw [hidden_eq]
  step
  step as ⟨a, _⟩
  step as ⟨b, _⟩
  step
  step with Sponge.new_spec as ⟨s1, h1⟩
  step with Sponge.new_spec as ⟨s2, h2⟩
  step with absorb_blocks h1 as ⟨s3, h3⟩
  step with key_to_bytes_spec as ⟨kb, hkb⟩
  simp only [Std.lift, bind_tc_ok]
  step with Sponge.absorb_spec h2 as ⟨s4, h4⟩
  step with absorb_digests h4 as ⟨s5, h5⟩
  rw [ha, List.flatMap_assoc] at h3
  rw [Array.val_to_slice, hkb, bits_append, ← pk_bits h, ← hk, hc, List.append_assoc] at h5
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h3
  simp only [PrefixOf, link, List.append_nil]
  exact ⟨h3, h5⟩

theorem signature_id_spec {s : hash.Prefix} {pub : Pub P} (hs : PrefixOf s pub) {a : Vector K 4}
    {hidden : Std.Array K 4#usize} (ha : hidden.val = a.toList) (μ : Digest) : s.signature_id hidden μ ⦃ id =>
    dig id = lastOf (standard P D) (presigId (standard P D) pub a) (bits μ.val) ⦄ := by
  have := usize_big
  unfold hash.Prefix.signature_id
  rw [hidden_eq]
  simp only [Std.lift, bind_tc_ok]
  step
  step with append_spec as ⟨b, hb, _⟩
  · simp [alloc.vec.Vec.with_capacity]; omega
  step with Sponge.finish_spec hs.1 as ⟨c, hc⟩
  step with xof_spec as ⟨s1, h1⟩
  step with Sponge.finish_spec hs.2 as ⟨d, hd⟩
  step with shake_absorb_spec as ⟨s2, _, h2⟩
  step with shake_absorb_spec as ⟨s3, _, h3⟩
  step with shake_finish_spec as ⟨x, hx, hx'⟩
  step with xof_bytes_spec as ⟨y, _, hy⟩
  rw [hx, hx', h3, h2, h1] at hy
  refine (dig_output hy).trans ?_
  rw [deref_val, hb, Array.val_to_slice, ha, show (alloc.vec.Vec.with_capacity U8 _).val = [] from rfl] at hc
  rw [Array.val_to_slice, ← toBits_dig, hc] at hd
  simp only [Array.val_to_slice, ← toBits_dig d, hd, lastOf, presigId, standard, xof, link, vecBits, List.append_nil,
    bits_nil, List.nil_append, List.append_assoc]
  rfl

theorem prefix_bytes_spec (h : Set P p) {s : hash.Prefix} {pub : Pub P} (hs : PrefixOf s pub) : s.to_bytes ⦃ b =>
    b.val.length = 400 ∧ ∀ a : Std.Array U8 400#usize, a.val = b.val → hash.Prefix.from_bytes p a = ok s ⦄ := by
  have := h.sizes
  have := h.tau
  have := usize_big
  unfold hash.Prefix.to_bytes
  step with Sponge.to_bytes_spec as ⟨u, u1, u2⟩
  step with Sponge.to_bytes_spec as ⟨v, v1, v2⟩
  refine spec_mono (extend_spec _ _ _ (fun _ _ => rfl) (by rw [deref_val]; omega)) fun b hb => ⟨by simp [*], fun a ha => ?_⟩
  suffices hash.Prefix.from_bytes p a ⦃ r => r = s ⦄ by obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
  unfold hash.Prefix.from_bytes
  rw [hidden_eq, show keys.PublicKey.BYTES = 64#usize by simp [keys.PublicKey.BYTES]]
  step as ⟨x, hx, _⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step with Sponge.from_bytes_spec as ⟨s1, a1, a2⟩
  step as ⟨y, hy, _⟩
  step as ⟨l, hl⟩
  step as ⟨m, hm⟩
  step as ⟨n, hn⟩
  step with Sponge.from_bytes_spec as ⟨s2, b1, b2⟩
  have len {α : Type} (f : α → Bits) (hf : ∀ a, (f a).length = 256) (l : List α) : (l.flatMap f).length = 256 * l.length := by
    simp [List.length_flatMap, hf, Nat.mul_comm]
  have p1 := hs.1.1
  have p2 := hs.2.1
  simp only [link, PK.bits, List.length_append, toBits_length, List.length_nil, Vector.length_toList, Sponge.rate,
    len pairBits (by simp [pairBits]), len toBits toBits_length] at p1 p2
  rw [show x.val = u.val by simp [hx, ha, hb, List.slice, u1]] at a2
  rw [show y.val = v.val by simp [hy, ha, hb, u1]] at b2
  rw [Sponge.ext a2 u2 (by omega), Sponge.ext b2 v2 (by omega)]

end Refine.Mqom
