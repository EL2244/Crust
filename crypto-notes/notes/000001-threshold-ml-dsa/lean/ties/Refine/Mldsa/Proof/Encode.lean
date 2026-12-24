import Refine.Mldsa.Proof.EncodeHint
import Refine.Mldsa.Proof.Round
import Fips204.Proof.Interface
/-! # The encodings of keys and signatures -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

/-- One call of pack_centred, on entry r of a vector whose centred values lie in (b - 2^bits, b]. -/
theorem pack_entry {n : ℕ} (v : List Poly) (Z : Vector R n) (r : ℕ) (hr : r < n) (a : Poly) (ha : a = v[r]!) (b bits : U32)
    (y : Slice U8) (i : Usize) (A : ℕ) (hv : AllRed v n) (hZ : Fips204.centre (vq v n) = Z) (h1 : 1 ≤ bits.val)
    (h22 : bits.val ≤ 22) (hb : bits.val = bitlen (A + b.val)) (hlt : b.val < 2 ^ bits.val)
    (hw : Within (b.val - 2 ^ bits.val) b.val Z) (hy : i.val + 32 * bits.val ≤ y.val.length) :
    encode.pack_centred a b bits y i ⦃ s => Written s.val y.val i.val (bitPack Z[r] A b.val) ⦄ := by
  have e : centre1 (rq a) = Z[r] := by rw [← hZ, ha]; simp [Fips204.centre, vq, centre1]
  refine spec_mono (pack_centred_spec a b bits y i h1 h22 hlt (ha ▸ hv.2 r hr) (fun j => e ▸ hw ⟨r, hr⟩ j) hy) fun s hs => ?_
  rw [bitPack]
  rwa [e, bitPack, Nat.sub_add_cancel (by omega), bitlen_mask, hb] at hs
/-- One call of unpack_centred. -/
theorem unpack_entry (y : Slice U8) (i : Usize) (b bits : U32) (A : ℕ) (h1 : 1 ≤ bits.val) (h22 : bits.val ≤ 22)
    (hb : bits.val = bitlen (A + b.val)) (hlt : b.val < 2 ^ bits.val) (hy : i.val + 32 * bits.val ≤ y.val.length) :
    encode.unpack_centred y i b bits ⦃ w => Red w ∧
      rq w = toRq (bitUnpack (part (bytes y.val) i.val (32 * bits.val)) A b.val) ⦄ := by
  refine spec_mono (unpack_centred_spec y i b bits h1 h22 hlt hy) fun w ⟨h, e⟩ => ⟨h, ?_⟩
  rw [e, bitUnpack, bitUnpack, Nat.sub_add_cancel (by omega), bitlen_mask, ← hb]
theorem next_row {m r n : ℕ} (h : r < n) : m * r + m ≤ m * n := by nlinarith
/-- The numbers of a parameter set that the signature's layout reads. -/
theorem sig_numbers {p : params.Params} {set : params.Set} (hp : ParamsIs p (par set)) :
    1 ≤ p.z_bits.val ∧ p.z_bits.val ≤ 22 ∧ p.z_bits.val = bitlen ((par set).gamma1 - 1 + p.gamma1.val) ∧
    2 ^ p.z_bits.val = 2 * p.gamma1.val ∧ 0 < p.gamma1.val ∧ (par set).omega ≤ 255 ∧
    (par set).sigLen = p.hash.val + 32 * p.z_bits.val * (par set).l + (par set).omega + (par set).k := by
  rw [hp.z_bits, hp.gamma1, hp.hash]; cases set <;> decide +kernel

/-- The numbers of a parameter set that the secret key's layout reads. -/
theorem sk_numbers {p : params.Params} {set : params.Set} (hp : ParamsIs p (par set)) :
    1 ≤ p.eta_bits.val ∧ p.eta_bits.val ≤ 4 ∧ p.eta_bits.val = bitlen ((par set).eta + p.eta.val) ∧
    2 * p.eta.val < 2 ^ p.eta_bits.val ∧ (par set).eta ≤ 4 ∧ (par set).l ≤ 7 ∧ (par set).k ≤ 8 ∧
    (par set).skLen = 128 + 32 * p.eta_bits.val * (par set).l + 32 * p.eta_bits.val * (par set).k + 416 * (par set).k := by
  rw [hp.eta_bits, hp.eta]; cases set <;> decide +kernel
theorem within_of_norm {n e : ℕ} {v : Vector R n} (h : Fips204.norm v ≤ e) {a b : ℤ} (ha : a < -e) (hb : e ≤ b) :
    Within a b v := fun i j => by
  have := (norm_lt v (Nat.succ_pos e)).1 (Nat.lt_succ_of_le h) i j
  omega

@[step] theorem pk_encode_spec (set : params.Set) (rho : Array U8 32#usize) (t1 : Slice Poly) (pk : Slice U8)
    (ht : AllUnder 1024 t1.val (par set).k) (hp : (par set).pkLen ≤ pk.val.length) :
    encode.pk_encode set rho t1 pk ⦃ r => Written r.val pk.val 0 (pkEncode (par set) (bytes rho.val) (vi t1.val _)) ⦄ := by
  have len : (par set).pkLen = 32 + 320 * (par set).k := by cases set <;> decide
  have := ht.1
  unfold encode.pk_encode encode.pk_encode_loop
  step as ⟨s, hs⟩
  step as ⟨y, hy⟩
  step as ⟨p, hp⟩
  have l := hy.length
  rw [hs, to_slice_val, part, List.drop_zero, List.take_of_length_le (by simp)] at hy
  refine spec_mono (write_loop (vi t1.val (par set).k) (simpleBitPack · (2 ^ 10 - 1)) 320 32
    (fun _ => by rw [simpleBitPack_length, bitlen_mask]) _ _ hp.k y (by omega) (fun r it it' s hr e hl => ?_)
    fun it it' s e => ?_) fun r hr => by
      rw [pkEncode, show bitlen (q - 1) - d = 10 by rw [bitlens.1]; rfl]; exact hy.append hr (by simp)
  · have under := ht.2 r hr
    have : 320 * (r.val + 1) ≤ 320 * (par set).k := by omega
    simp only [encode.pk_encode_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [getElem!_pos _ _ (by omega), ← ha] at under
    step*
    refine ⟨_, rfl, ?_⟩
    rwa [vi, Vector.getElem_ofFn, getElem!_pos _ _ (by omega), ← ha, ← i_post, ← i1_post]
  · simp [encode.pk_encode_loop.body, e]
@[step] theorem pk_decode_spec (set : params.Set) (pk : Slice U8) (t1 : Slice Poly)
    (hp : (par set).pkLen ≤ pk.val.length) (ht : (par set).k ≤ t1.val.length) :
    encode.pk_decode set pk t1 ⦃ rho t => AllUnder 1024 t.val (par set).k ∧
      (bytes rho.val, vi t.val _) = pkDecode (par set) (bytes pk.val) ∧ SameFrom (par set).k t.val t1.val ⦄ := by
  have len : (par set).pkLen = 32 + 320 * (par set).k := by cases set <;> decide
  unfold encode.pk_decode encode.pk_decode_loop
  step as ⟨s, back, hs, hb⟩
  step as ⟨s1, h1⟩
  step as ⟨p, hp⟩
  refine spec_bind (slice_fill (fun r (a : Poly) => Under 1024 a ∧
    ri a = simpleBitUnpack (part (bytes pk.val) (32 + 320 * r) 320) (2 ^ 10 - 1)) _ p.k t1
    (fun r it it' x hr e hl => ?_) (fun it it' x e => ?_) (hp.k ▸ ht)) fun t ⟨h2, h3⟩ => ?_
  · have : 320 * (r.val + 1) ≤ 320 * (par set).k := by have := hp.k; omega
    have := hp.k
    simp only [encode.pk_decode_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨a, ha, ha'⟩
    step as ⟨x', hx⟩
    rw [hj, hi] at ha'
    exact ⟨a, ha, ha', by rw [hx]⟩
  · simp [encode.pk_decode_loop.body, e]
  · rw [hp.k] at h2 h3
    have l := h1.length
    refine (spec_ok _).2 ⟨⟨h3.1 ▸ ht, fun r hr => (h2 r hr).1⟩, Prod.ext ?_ (Vector.ext fun r hr => ?_), h3⟩
    · rw [hb, Array.from_slice_val _ _ (by scalar_tac), pkDecode]
      exact h1.whole (by simp [part]; scalar_tac)
    · simp only [vi, pkDecode, Vector.getElem_ofFn]
      exact (h2 r hr).2
@[step] theorem sk_encode_spec (set : params.Set) (x : encode.SecretParts) (s : Secret (par set)) (sk : Slice U8)
    (hx : IsSecret x s) (h1 : Fips204.norm s.s1 ≤ (par set).eta) (h2 : Fips204.norm s.s2 ≤ (par set).eta)
    (h0 : Within (-4096) 4096 s.t0) (hs : (par set).skLen ≤ sk.val.length) :
    encode.sk_encode set x sk ⦃ r => Written r.val sk.val 0 (skEncode (par set) s) ⦄ := by
  obtain ⟨e1, e2, e3, r1, v1, r2, v2, r0, v0⟩ := hx
  unfold encode.sk_encode encode.sk_encode_loop0 encode.sk_encode_loop1 encode.sk_encode_loop2
  step as ⟨p, hp⟩
  obtain ⟨b1, b4, eb, lt, e4, l7, k8, len⟩ := sk_numbers hp
  have := hp.k; have := hp.l; have := hp.eta
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  have hm : m.val = 32 * p.eta_bits.val := by scalar_tac
  rw [← hm] at len
  have c1 : Fips204.centre (vq x.s1.val _) = s.s1 :=
    v1 ▸ centre_modq _ fun i j => by have := within_of_norm (a := -5) (b := 4) h1 (by omega) (by omega) i j; omega
  have c2 : Fips204.centre (vq x.s2.val _) = s.s2 :=
    v2 ▸ centre_modq _ fun i j => by have := within_of_norm (a := -5) (b := 4) h2 (by omega) (by omega) i j; omega
  have c0 : Fips204.centre (vq x.t0.val _) = s.t0 := v0 ▸ centre_modq _ fun i j => by have := h0 i j; omega
  step as ⟨a1, ha1⟩
  step as ⟨y1, u1⟩
  have := u1.length
  step as ⟨a2, ha2⟩
  step as ⟨y2, u2⟩
  have := u2.length
  step as ⟨a3, ha3⟩
  step as ⟨y3, u3⟩
  have := u3.length
  rw [ha1, to_slice_val, part, List.drop_zero, List.take_of_length_le (by simp), e1] at u1
  rw [ha2, to_slice_val, part, List.drop_zero, List.take_of_length_le (by simp), e2] at u2
  rw [ha3, to_slice_val, part, List.drop_zero, List.take_of_length_le (by simp), e3] at u3
  have n1 : s.rho.length = 32 := by rw [← e1]; simp
  have n2 : s.K.length = 32 := by rw [← e2]; simp
  have n3 : s.tr.length = 64 := by rw [← e3]; simp
  have z : ((p.eta.val : ℤ) - 2 ^ p.eta_bits.val) < -(par set).eta := by zify at lt; omega
  refine spec_bind (write_loop s.s1 (bitPack · (par set).eta (par set).eta) m.val (128) (fun _ => by rw [bitPack_length]; rw [hm, eb, hp.eta]) _ _ hp.l y3
    (by omega) (fun r it it' y hr e hl => ?_) fun it it' y e => ?_) fun z0 w0 => ?_
  · have := next_row (m := m.val) hr
    simp only [encode.sk_encode_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    refine spec_bind (pack_entry x.s1.val _ r.val hr a (by rw [ha, getElem!_pos]) _ _ y j' _ r1 c1 b1 (by omega) eb (by omega)
      (within_of_norm h1 z (by omega)) (by omega)) fun y' hy => ⟨_, rfl, ?_⟩
    rwa [hj', hj, hp.eta] at hy
  · simp [encode.sk_encode_loop0.body, e]
  have := w0.length
  refine spec_bind (write_loop s.s2 (bitPack · (par set).eta (par set).eta) m.val (128 + m.val * (par set).l) (fun _ => by rw [bitPack_length]; rw [hm, eb, hp.eta]) _ _ hp.k z0
    (by omega) (fun r it it' y hr e hl => ?_) fun it it' y e => ?_) fun z1 w1 => ?_
  · have := next_row (m := m.val) hr
    simp only [encode.sk_encode_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨t, ht⟩
    have : m.val * t.val = m.val * (par set).l + m.val * r.val := by rw [ht, hp.l, mul_add]
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    refine spec_bind (pack_entry x.s2.val _ r.val hr a (by rw [ha, getElem!_pos]) _ _ y j' _ r2 c2 b1 (by omega) eb (by omega)
      (within_of_norm h2 z (by omega)) (by omega)) fun y' hy => ⟨_, rfl, ?_⟩
    rwa [hj', hj, this, hp.eta, ← add_assoc] at hy
  · simp [encode.sk_encode_loop1.body, e]
  have := w1.length
  refine spec_mono (write_loop s.t0 (bitPack · 4095 4096) 416 (128 + m.val * (par set).l + m.val * (par set).k) (fun _ => by rw [bitPack_length]; rfl) _ _ hp.k z1
    (by omega) (fun r it it' y hr e hl => ?_) fun it it' y e => ?_) fun z2 w2 => ?_
  · have := next_row (m := m.val) hr
    simp only [encode.sk_encode_loop2.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨t, ht⟩
    have : m.val * t.val = m.val * (par set).l + m.val * (par set).k := by rw [ht, hp.l, hp.k, mul_add]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    step as ⟨j', hj'⟩
    refine spec_bind (pack_entry x.t0.val _ r.val hr a (by rw [ha, getElem!_pos]) 4096#u32 13#u32 y j' 4095 r0 c0 (by decide) (by decide)
      (by decide +kernel) (by decide) h0 (by scalar_tac)) fun y' hy => ⟨_, rfl, ?_⟩
    rwa [hj', hj1, hj, hj2, this, ← add_assoc] at hy
  · simp [encode.sk_encode_loop2.body, e]
  have := w2.length
  have len : ∀ {n} (v : Vector R n), (v.toList.flatMap (bitPack · (par set).eta (par set).eta)).length = m.val * n := fun v => by
    rw [← length_take_flatMap v _ (fun _ => by rw [bitPack_length, hm, eb, hp.eta]) _ le_rfl, List.take_of_length_le (by simp)]
  rw [skEncode]
  exact ((((u1.append u2 (by omega)).append u3 (by simp only [List.length_append]; omega)).append w0
    (by simp only [List.length_append]; omega)).append w1 (by simp only [List.length_append, len]; omega)).append w2
    (by simp only [List.length_append, len]; omega)
@[step] theorem sk_decode_spec (set : params.Set) (sk : Slice U8) (hs : (par set).skLen ≤ sk.val.length) :
    encode.sk_decode set sk ⦃ x => IsSecret x (skDecode (par set) (bytes sk.val)) ⦄ := by
  unfold encode.sk_decode encode.sk_decode_loop0 encode.sk_decode_loop1 encode.sk_decode_loop2
  step as ⟨p, hp⟩
  obtain ⟨b1, b4, eb, lt, e4, l7, k8, len⟩ := sk_numbers hp
  have := hp.k; have := hp.l
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  have hm : m.val = 32 * p.eta_bits.val := by scalar_tac
  rw [← hm] at len
  step as ⟨s1, back1, hs1, hb1⟩
  step as ⟨y1, u1⟩
  step as ⟨s2, back2, hs2, hb2⟩
  step as ⟨y2, u2⟩
  step as ⟨s3, back3, hs3, hb3⟩
  step as ⟨y3, u3⟩
  refine spec_bind (fill_loop _ (fun r (a : Poly) => Red a ∧ rq a = toRq (bitUnpack (part (bytes sk.val) (128 + m.val * r) m.val) (par set).eta p.eta.val)) _ p.l _ (by simp) (by scalar_tac)
    (fun r it it' x _ hr e _ _ => ?_) fun it it' x e => ?_) fun x0 ⟨w0, _⟩ => ?_
  · have := next_row (m := m.val) (hp.l ▸ hr)
    simp only [encode.sk_decode_loop0.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    refine spec_bind (unpack_entry sk j' _ _ _ b1 (by omega) eb (by omega) (by omega)) fun a ha => ?_
    step as ⟨x', hx⟩
    rw [hj', hj, ← hm] at ha
    exact ⟨a, ha.1, ha.2, by rw [hx]⟩
  · simp [encode.sk_decode_loop0.body, e]
  refine spec_bind (fill_loop _ (fun r (a : Poly) => Red a ∧ rq a = toRq (bitUnpack (part (bytes sk.val) (128 + m.val * ((par set).l + r)) m.val) (par set).eta p.eta.val)) _ p.k _ (by simp) (by scalar_tac)
    (fun r it it' x _ hr e _ _ => ?_) fun it it' x e => ?_) fun x1 ⟨w1, _⟩ => ?_
  · have := next_row (m := m.val) (hp.k ▸ hr)
    simp only [encode.sk_decode_loop1.body, e, bind_tc_ok]
    step as ⟨t, ht⟩
    have : m.val * t.val = m.val * (par set).l + m.val * r.val := by rw [ht, hp.l, mul_add]
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    refine spec_bind (unpack_entry sk j' _ _ _ b1 (by omega) eb (by omega) (by omega)) fun a ha => ?_
    step as ⟨x', hx⟩
    rw [hj', hj, ht, hp.l, ← hm] at ha
    exact ⟨a, ha.1, ha.2, by rw [hx]⟩
  · simp [encode.sk_decode_loop1.body, e]
  refine spec_bind (fill_loop _ (fun r (a : Poly) => Red a ∧ rq a = toRq (bitUnpack (part (bytes sk.val) (128 + m.val * ((par set).l + (par set).k) + 416 * r) 416) 4095 4096)) _ p.k _ (by simp) (by scalar_tac)
    (fun r it it' x _ hr e _ _ => ?_) fun it it' x e => ?_) fun x2 ⟨w2, _⟩ => ?_
  · have := next_row (m := m.val) (hp.k ▸ hr)
    simp only [encode.sk_decode_loop2.body, e, bind_tc_ok]
    step as ⟨t, ht⟩
    have : m.val * t.val = m.val * (par set).l + m.val * (par set).k := by rw [ht, hp.l, hp.k, mul_add]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    step as ⟨j', hj'⟩
    refine spec_bind (unpack_entry sk j' 4096#u32 13#u32 4095 (by decide) (by decide) (by decide +kernel) (by decide) (by scalar_tac)) fun a ha => ?_
    step as ⟨x', hx⟩
    rw [hj', hj1, hj, hj2, ht, hp.l, hp.k] at ha
    exact ⟨a, ha.1, ha.2, by rw [hx]⟩
  · simp [encode.sk_decode_loop2.body, e]
  have l1 := u1.length; have l2 := u2.length; have l3 := u3.length
  have bits : 32 * bitlen (2 * (par set).eta) = m.val := by rw [hm, hp.eta_bits]
  rw [hp.l] at w0; rw [hp.k] at w1 w2
  refine (spec_ok _).2 ⟨?_, ?_, ?_, ⟨by simpa using l7, fun r hr => (w0 r (Nat.zero_le _) hr).1⟩, Vector.ext fun r hr => ?_,
    ⟨by simpa using k8, fun r hr => (w1 r (Nat.zero_le _) hr).1⟩, Vector.ext fun r hr => ?_,
    ⟨by simpa using k8, fun r hr => (w2 r (Nat.zero_le _) hr).1⟩, Vector.ext fun r hr => ?_⟩
  · rw [hb1, Array.from_slice_val _ _ (by scalar_tac), skDecode]
    exact u1.whole (by simp [part]; scalar_tac)
  · rw [hb2, Array.from_slice_val _ _ (by scalar_tac), skDecode]
    exact u2.whole (by simp [part]; scalar_tac)
  · rw [hb3, Array.from_slice_val _ _ (by scalar_tac), skDecode]
    exact u3.whole (by simp [part]; scalar_tac)
  · simp only [vq, modq, skDecode, Vector.getElem_ofFn, Vector.getElem_map, (w0 r (Nat.zero_le _) hr).2, bits, hp.eta]
  · simp only [vq, modq, skDecode, Vector.getElem_ofFn, Vector.getElem_map, (w1 r (Nat.zero_le _) hr).2, bits, hp.eta]
  · simp only [vq, modq, skDecode, Vector.getElem_ofFn, Vector.getElem_map, (w2 r (Nat.zero_le _) hr).2, bits]
    rfl
@[step] theorem hint_weight_spec (h : Slice Hint) (k : Usize) (hk : k.val ≤ h.val.length) (h8 : k.val ≤ 2 ^ 23) :
    encode.hint_weight h k ⦃ n => n.val = weight (v2 h.val k.val) ⦄ := by
  unfold encode.hint_weight encode.hint_weight_loop
  refine index_loop _ (fun i (n : U32) => n.val = (((v2 h.val k.val).toList.take i).map (·.count true)).sum ∧
    n.val ≤ 256 * i) _ _ _ _ (by simp) (by simp) (fun i it it' n hi e ⟨h1, h2⟩ => ?_) fun it it' n e ⟨h1, _⟩ => ?_
  · simp only [encode.hint_weight_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨w, hw⟩
    step as ⟨m, hm⟩
    have : w.val ≤ 256 := hw ▸ Vector.count_le_size
    have : m.val = n.val + w.val := by
      rw [hm, core.num.U32.wrapping_add_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    refine ⟨_, rfl, ?_, by omega⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi), this, h1, hw, ha]
    simp [v2, List.getElem?_eq_getElem (show i.val < h.val.length by omega)]
  · simp only [encode.hint_weight_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h1
    exact ⟨_, rfl, h1⟩
@[step] theorem sig_encode_spec (set : params.Set) (ct : Slice U8) (z : Slice Poly) (h : Slice Hint) (sig : Slice U8)
    (hz : AllRed z.val (par set).l)
    (hr : Within (-(par set).gamma1) (par set).gamma1 (Fips204.centre (vq z.val (par set).l)))
    (hh : (par set).k ≤ h.val.length) :
    encode.sig_encode set ct z h sig ⦃ b r => (b = true ↔ sig.val.length = (par set).sigLen ∧
        (par set).lambda / 4 ≤ ct.val.length ∧ weight (v2 h.val (par set).k) ≤ (par set).omega) ∧
      (b = false → r = sig) ∧ (b = true → bytes r.val = sigEncode (par set)
        ((bytes ct.val).take ((par set).lambda / 4)) (Fips204.centre (vq z.val _)) (v2 h.val _)) ⦄ := by
  unfold encode.sig_encode encode.sig_encode_loop
  step as ⟨p, hp⟩
  step as ⟨n, hn⟩
  obtain ⟨z1, z22, zb, z2, g0, o8, len⟩ := sig_numbers hp
  have k8 : (par set).k ≤ 8 := by cases set <;> decide
  have := hp.k; have := hp.l; have := hp.omega; have := hp.hash; have := hz.1
  split
  · exact (spec_ok _).2 ⟨⟨nofun, fun u => by scalar_tac⟩, fun _ => rfl, nofun⟩
  split
  · exact (spec_ok _).2 ⟨⟨nofun, fun u => by scalar_tac⟩, fun _ => rfl, nofun⟩
  step as ⟨w, hw⟩
  step as ⟨o, ho⟩
  rw [hp.k] at hw
  have ho : o.val = (par set).omega := by scalar_tac
  split
  · exact (spec_ok _).2 ⟨⟨nofun, fun u => by scalar_tac⟩, fun _ => rfl, nofun⟩
  have fits : sig.val.length = (par set).sigLen ∧ (par set).lambda / 4 ≤ ct.val.length ∧
    weight (v2 h.val (par set).k) ≤ (par set).omega := by scalar_tac
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  have hm : m.val = 32 * p.z_bits.val := by scalar_tac
  rw [← hm] at len
  step as ⟨y, hy⟩
  have l1 := hy.length
  have lc : (part (bytes ct.val) 0 p.hash.val).length = p.hash.val := by simp [part]; omega
  refine spec_bind (write_loop (Fips204.centre (vq z.val (par set).l)) (bitPack · ((par set).gamma1 - 1) p.gamma1.val)
    m.val p.hash.val (fun _ => by rw [bitPack_length, ← zb, hm]) _ _ hp.l y (by omega) (fun r it it' s hr' e hl => ?_)
    fun it it' s e => ?_) fun y2 h2 => ?_
  · have := next_row (m := m.val) hr'
    simp only [encode.sig_encode_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    refine spec_bind (pack_entry z.val _ r.val hr' a (by rw [ha, getElem!_pos]) _ _ s j' _ hz rfl z1 z22 zb (by omega)
      (fun a b => by have := hr a b; rw [← hp.gamma1] at this; zify at z2; omega) (by omega))
      fun s' hs => ⟨_, rfl, by rwa [hj', hj] at hs⟩
  · simp [encode.sig_encode_loop.body, e]
  have l2 := h2.length
  step as ⟨j, hj⟩
  step as ⟨j', hj'⟩
  rw [hp.l] at hj
  refine spec_bind (hint_pack_spec (par set) h p.k p.omega y2 j' hp.k hp.omega hh fits.2.2 (by omega)) fun y3 h3 => ?_
  have lz := length_take_flatMap (Fips204.centre (vq z.val (par set).l)) (bitPack · ((par set).gamma1 - 1) p.gamma1.val)
    (fun _ => by rw [bitPack_length, ← zb, ← hm]) _ le_rfl
  rw [List.take_of_length_le (by simp)] at lz
  have all := ((hy.append h2 (by omega)).append h3 (by rw [List.length_append]; omega)).whole (by
    rw [List.length_append, List.length_append, hintBitPack_length]; omega)
  refine (spec_ok _).2 ⟨⟨fun _ => fits, fun _ => rfl⟩, nofun, fun _ => ?_⟩
  rw [all, sigEncode, hp.gamma1, hp.hash, part, List.drop_zero]
@[step] theorem sig_decode_spec (set : params.Set) (sig : Slice U8) (z : Slice Poly) (h : Slice Hint)
    (hz : (par set).l ≤ z.val.length) (hh : (par set).k ≤ h.val.length) :
    encode.sig_decode set sig z h ⦃ b z' h' => z'.val.length = z.val.length ∧ h'.val.length = h.val.length ∧
      (b = true ↔ sig.val.length = (par set).sigLen ∧ (sigDecode (par set) (bytes sig.val)).2.2.isSome) ∧
      (b = true → AllRed z'.val (par set).l ∧ vq z'.val _ = modq (sigDecode (par set) (bytes sig.val)).2.1 ∧
        some (v2 h'.val _) = (sigDecode (par set) (bytes sig.val)).2.2) ⦄ := by
  unfold encode.sig_decode encode.sig_decode_loop
  step as ⟨p, hp⟩
  step as ⟨n, hn⟩
  obtain ⟨z1, z22, zb, z2, g0, o8, len⟩ := sig_numbers hp
  have := hp.l
  split
  · exact (spec_ok _).2 ⟨rfl, rfl, ⟨nofun, fun u => by scalar_tac⟩, nofun⟩
  have fits : sig.val.length = (par set).sigLen := by scalar_tac
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  have hm : m.val = 32 * p.z_bits.val := by scalar_tac
  rw [← hm] at len
  refine spec_bind (slice_fill (fun r (a : Poly) => Red a ∧ rq a = toRq (bitUnpack
    (part (bytes sig.val) (p.hash.val + m.val * r) m.val) ((par set).gamma1 - 1) p.gamma1.val)) _ p.l z
    (fun r it it' x hr e hl => ?_) (fun it it' x e => ?_) (by omega)) fun z' ⟨h2, h3⟩ => ?_
  · have := next_row (m := m.val) (hp.l ▸ hr)
    simp only [encode.sig_decode_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    refine spec_bind (unpack_entry sig j' _ _ _ z1 z22 zb (by omega) (by omega)) fun a ha => ?_
    step as ⟨x', hx⟩
    rw [hj', hj, ← hm] at ha
    exact ⟨a, ha.1, ha.2, by rw [hx]⟩
  · simp [encode.sig_decode_loop.body, e]
  step as ⟨j, hj⟩
  step as ⟨j', hj'⟩
  rw [hp.l] at hj h2
  step as ⟨s, hs, ls⟩
  refine spec_bind (hint_unpack_spec (par set) h s p.k p.omega hp.k hp.omega hh (by scalar_tac)) fun ⟨b, h'⟩ ⟨u, v, w⟩ => ?_
  have tail : bytes s.val = part (bytes sig.val) ((par set).lambda / 4 + 32 * (1 + bitlen ((par set).gamma1 - 1)) * (par set).l)
      ((par set).omega + (par set).k) := by
    rw [hs, bytes_drop, part, List.take_of_length_le (by rw [← hp.hash, ← hp.z_bits, ← hm]; simp; omega), ← hp.hash,
      ← hp.z_bits, ← hm, hj', hj]
  rw [tail, ← show (sigDecode (par set) (bytes sig.val)).2.2 = hintBitUnpack _ _ from
    congrArg (·.2.2) (sigDecode_form (par set) (bytes sig.val))] at v w
  refine (spec_ok _).2 ⟨h3.1, u, by rw [v]; exact ⟨fun t => ⟨fits, t⟩, fun t => t.2⟩, fun t =>
    ⟨⟨h3.1 ▸ hz, fun r hr => (h2 r hr).1⟩, Vector.ext fun r hr => ?_, w t⟩⟩
  simp only [vq, modq, sigDecode, Vector.getElem_ofFn, Vector.getElem_map, (h2 r hr).2, hm, hp.hash, hp.z_bits, hp.gamma1]
@[step] theorem w1_encode_spec (set : params.Set) (w1 : Slice Poly) (y : Slice U8)
    (hw : AllUnder ((q - 1) / (2 * (par set).gamma2)) w1.val (par set).k)
    (hy : 32 * bitlen ((q - 1) / (2 * (par set).gamma2) - 1) * (par set).k ≤ y.val.length) :
    encode.w1_encode set w1 y ⦃ r => Written r.val y.val 0 (w1Encode (par set) (vi w1.val _)) ⦄ := by
  have := hw.1
  unfold encode.w1_encode encode.w1_encode_loop
  step as ⟨p, hp⟩
  have bits : 1 ≤ p.w_bits.val ∧ p.w_bits.val ≤ 6 ∧ (q - 1) / (2 * (par set).gamma2) ≤ 2 ^ p.w_bits.val ∧
      (par set).k ≤ 8 := by rw [hp.w_bits]; cases set <;> decide
  rw [w1Encode]
  refine write_loop (vi w1.val (par set).k) _ (32 * p.w_bits.val) 0
    (fun _ => by rw [simpleBitPack_length, hp.w_bits]) _ _ hp.k y (by omega) (fun r it it' s hr e hl => ?_)
    fun it it' s e => ?_
  · have under := hw.2 r hr
    have fit : 32 * p.w_bits.val * r.val + 32 * p.w_bits.val ≤ y.val.length := by
      rw [← hp.w_bits] at hy; nlinarith
    simp only [encode.w1_encode_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [getElem!_pos _ _ (by omega), ← ha] at under
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have hj : j.val = 32 * p.w_bits.val := by scalar_tac
    step as ⟨m, hm⟩
    · rw [hj]; scalar_tac
    rw [hj] at hm
    step as ⟨s', hs⟩
    · exact fun j hj => (under j hj).trans_le bits.2.2.1
    refine ⟨_, rfl, ?_⟩
    rw [hp.w_bits, simpleBitPack_mask] at hs
    rwa [vi, Vector.getElem_ofFn, getElem!_pos _ _ (by omega), ← ha, Nat.zero_add, ← hm]
  · simp [encode.w1_encode_loop.body, e]

end Refine.Mldsa
