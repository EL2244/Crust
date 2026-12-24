import Refine.Mldsa.Abs
import Refine.Mldsa.Statement.Samplers
/-!
# What each public part of the crate computes

One line for each function that protocols call, under the name of its lemma. A premise is a duty of the caller: words below
q, slices that are long enough, widths in range. Outside the premises a call may panic or give any value.
-/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP mldsa Fips204 Fips204.Keccak Rust

/-- The parameter sets. -/
structure ParamsParts : Prop where
  par_stock : ∀ (set : params.Set), Stock (par set)
  params_spec : ∀ (set : params.Set), params.Set.params set ⦃ p => ParamsIs p (par set) ⦄
  pk_len_spec : ∀ (set : params.Set), params.Set.pk_len set ⦃ n => n.val = (par set).pkLen ⦄
  sk_len_spec : ∀ (set : params.Set), params.Set.sk_len set ⦃ n => n.val = (par set).skLen ⦄
  sig_len_spec : ∀ (set : params.Set), params.Set.sig_len set ⦃ n => n.val = (par set).sigLen ⦄
  w1_len_spec : ∀ (set : params.Set),
    params.Set.w1_len set ⦃ n => n.val = 32 * bitlen ((q - 1) / (2 * (par set).gamma2) - 1) * (par set).k ⦄

/-- Single coefficients. -/
structure ScalarParts : Prop where
  reduce_once_spec : ∀ (x : U32) (h : x.val < 2 * q), ring.reduce_once x ⦃ r => r.val = x.val % q ⦄
  reduce_spec : ∀ (x : U64) (h : x.val < 2 ^ 52), ring.reduce x ⦃ r => r.val = x.val % q ⦄
  reduce_signed_spec : ∀ (x : I64) (h : x.val.natAbs < 2 ^ 50),
    ring.reduce_signed x ⦃ r => (r.val : ℤ) = x.val % q ⦄
  from_signed_spec : ∀ (x : I32) (h : x.val.natAbs < q), ring.from_signed x ⦃ r => (r.val : ℤ) = x.val % q ⦄
  centre_spec : ∀ (x : U32) (h : x.val < q), ring.centre x ⦃ r => r.val = modpm x.val q ⦄
  add_spec : ∀ (a b : U32) (ha : a.val < q) (hb : b.val < q),
    ring.add a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val + b.val ⦄
  sub_spec : ∀ (a b : U32) (ha : a.val < q) (hb : b.val < q),
    ring.sub a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val - b.val ⦄
  mul_spec : ∀ (a b : U32) (ha : a.val < q) (hb : b.val < q),
    ring.mul a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val * b.val ⦄
  larger_spec : ∀ (a b : U32) (ha : a.val < 2 ^ 31) (hb : b.val < 2 ^ 31),
    ring.larger a b ⦃ r => r.val = max a.val b.val ⦄
  size_spec : ∀ (x : I32), ring.size x ⦃ r => r.val = x.val.natAbs ⦄

/-- Polynomials, norms and matrices. -/
structure RingParts : Prop where
  add_assign_spec : ∀ (a b : Poly) (ha : Red a) (hb : Red b),
    ring.add_assign a b ⦃ r => Red r ∧ rq r = Vector.zipWith (· + ·) (rq a) (rq b) ⦄
  sub_assign_spec : ∀ (a b : Poly) (ha : Red a) (hb : Red b),
    ring.sub_assign a b ⦃ r => Red r ∧ rq r = Vector.zipWith (· - ·) (rq a) (rq b) ⦄
  scale_spec : ∀ (a : Poly) (s : U32) (ha : Red a) (hs : s.val < q),
    ring.scale a s ⦃ r => Red r ∧ rq r = (rq a).map ((s.val : Fq) * ·) ⦄
  product_spec : ∀ (a b : Poly) (ha : Red a) (hb : Red b),
    ring.product a b ⦃ r => Red r ∧ rq r = multiplyNTT (rq a) (rq b) ⦄
  add_product_spec : ∀ (s a b : Poly) (hs : Red s) (ha : Red a) (hb : Red b),
    ring.add_product s a b ⦃ r => Red r ∧ rq r = addNTT (rq s) (multiplyNTT (rq a) (rq b)) ⦄
  sub_product_spec : ∀ (s a b : Poly) (hs : Red s) (ha : Red a) (hb : Red b),
    ring.sub_product s a b ⦃ r => Red r ∧ rq r = Vector.zipWith (· - ·) (rq s) (multiplyNTT (rq a) (rq b)) ⦄
  centred_spec : ∀ (a : Poly) (ha : Red a), ring.centred a ⦃ r => si r = centre1 (rq a) ⦄
  lifted_spec : ∀ (a : SignedPoly) (ha : norm1 (si a) < q), ring.lifted a ⦃ r => Red r ∧ rq r = toRq (si a) ⦄
  norm_spec : ∀ (a : Poly) (ha : Red a), ring.norm a ⦃ r => r.val = norm1 (centre1 (rq a)) ⦄
  signed_norm_spec : ∀ (a : SignedPoly) (ha : norm1 (si a) < 2 ^ 31),
    ring.signed_norm a ⦃ r => r.val = norm1 (si a) ⦄
  vector_norm_spec : ∀ (v : Slice Poly) (n : Usize) (hv : AllRed v.val n.val),
    ring.vector_norm v n ⦃ r => r.val = Fips204.norm (Fips204.centre (vq v.val n.val)) ⦄
  challenge_times_spec : ∀ (c : Poly) (s : SignedPoly) (hc : Red c) (hc1 : norm1 (centre1 (rq c)) ≤ 1)
    (hs : (∑ j : Fin 256, (centre1 (rq c))[j].natAbs) * norm1 (si s) < 2 ^ 31),
    ring.challenge_times c s ⦃ r => si r = intProduct (centre1 (rq c)) (si s) ⦄
  times_ntt_spec : ∀ {k l : ℕ} (m : ring.Matrix) (A : Vector (Vector Rq l) k) (v out : Slice Poly)
    (hm : IsMatrix m A) (hv : AllRed v.val l) (ho : k ≤ out.val.length),
    ring.Matrix.times_ntt m v out ⦃ r => AllRed r.val k ∧ vq r.val k = matrixVectorNTT A (vq v.val l) ∧
      SameFrom k r.val out.val ⦄

/-- The transform. -/
structure NttParts : Prop where
  ntt_spec : ∀ (a : Poly) (ha : Red a), ring.ntt a ⦃ r => Red r ∧ rq r = ntt (rq a) ⦄
  intt_spec : ∀ (a : Poly) (ha : Red a), ring.intt a ⦃ r => Red r ∧ rq r = intt (rq a) ⦄
  multiply_spec : ∀ (a b : Poly) (ha : Red a) (hb : Red b),
    ring.multiply a b ⦃ r => Red r ∧ rq r = ringProduct (rq a) (rq b) ⦄
  multiply_out_spec : ∀ (a b : Poly) (ha : Red a) (hb : Red b),
    ring.multiply_out a b ⦃ r => Red r ∧ rq r = intt (multiplyNTT (rq a) (rq b)) ⦄
  vector_ntt_spec : ∀ (v : Slice Poly) (n : Usize) (hv : AllRed v.val n.val),
    ring.vector_ntt v n ⦃ r => AllRed r.val n.val ∧ vq r.val n.val = (vq v.val n.val).map ntt ∧ SameFrom n.val r.val v.val ⦄
  vector_intt_spec : ∀ (v : Slice Poly) (n : Usize) (hv : AllRed v.val n.val),
    ring.vector_intt v n ⦃ r => AllRed r.val n.val ∧ vq r.val n.val = (vq v.val n.val).map intt ∧ SameFrom n.val r.val v.val ⦄
  times_spec : ∀ {k l : ℕ} (m : ring.Matrix) (A : Vector (Vector Rq l) k) (v out : Slice Poly)
    (hm : IsMatrix m A) (hv : AllRed v.val l) (ho : k ≤ out.val.length),
    ring.Matrix.times m v out ⦃ r => AllRed r.val k ∧ vq r.val k = (matrixVectorNTT A ((vq v.val l).map ntt)).map intt ∧
      SameFrom k r.val out.val ⦄

/-- Rounding and hints. -/
structure RoundParts : Prop where
  power2round_spec : ∀ (r : U32) (h : r.val < q),
    round.power2round r ⦃ a b => ((a.val : ℤ), b.val) = power2Round (r.val : Fq) ⦄
  decompose_spec : ∀ (set : params.Set) (r : U32) (h : r.val < q),
    round.decompose set r ⦃ a b => ((a.val : ℤ), b.val) = decompose (par set) (r.val : Fq) ⦄
  make_hint_spec : ∀ (set : params.Set) (z r : U32) (hz : z.val < q) (h : r.val < q),
    round.make_hint set z r ⦃ b => b = makeHint (par set) (z.val : Fq) (r.val : Fq) ⦄
  use_hint_spec : ∀ (set : params.Set) (x : Bool) (r : U32) (h : r.val < q),
    round.use_hint set x r ⦃ a => (a.val : ℤ) = useHint (par set) x (r.val : Fq) ⦄
  power2rounds_spec : ∀ (t : Poly) (h : Red t),
    round.power2rounds t ⦃ a b => Under 1024 a ∧ ri a = (rq t).map (fun r => (power2Round r).1) ∧
      norm1 (si b) ≤ 4096 ∧ si b = (rq t).map fun r => (power2Round r).2 ⦄
  high_bits_spec : ∀ (set : params.Set) (w : Poly) (h : Red w),
    round.high_bits set w ⦃ r => Under ((q - 1) / (2 * (par set).gamma2)) r ∧ ri r = (rq w).map (highBits (par set)) ⦄
  low_bits_spec : ∀ (set : params.Set) (w : Poly) (h : Red w),
    round.low_bits set w ⦃ r => norm1 (si r) ≤ (par set).gamma2 ∧ si r = (rq w).map (lowBits (par set)) ⦄
  differences_spec : ∀ (a b : Poly),
    round.differences a b ⦃ h => r2 h = Vector.zipWith (fun x y => decide (x ≠ y)) (ri a) (ri b) ⦄
  use_hints_spec : ∀ (set : params.Set) (h : Hint) (w : Poly) (hw : Red w),
    round.use_hints set h w ⦃ r => Under ((q - 1) / (2 * (par set).gamma2)) r ∧
      ri r = Vector.zipWith (useHint (par set)) (r2 h) (rq w) ⦄
  weight_spec : ∀ (h : Hint), round.weight h ⦃ n => n.val = (r2 h).count true ⦄

/-- The sponge. -/
structure KeccakParts : Prop where
  shake256_eq : spongeP 136 24 0x1F = real.H
  shake128_eq : spongeP 168 24 0x1F = real.G
  read_h : ∀ (M : Bytes) (n : ℕ), read (spongeP 136 24 0x1F M) 0 n = real.h M n
  labelled_eq : ∀ (S X : Bytes) (h : S ≠ []), spongeP 136 24 0x04 (cshakeHead [] S ++ X) = cshake256 S X
  cshake_eq : ∀ (N S X : Bytes) (h : ¬ (N = [] ∧ S = [])), spongeP 136 24 0x04 (cshakeHead N S ++ X) = cshake256N N S X
  kmac_eq : ∀ (K S X : Bytes), spongeP 136 24 0x04 (kmacHead K S ++ X ++ [0, 1]) = kmacXof256 K X S
  keccak_p_spec : ∀ (a : Array U64 25#usize) (n : Usize) (h : n.val ≤ 24),
    keccak.keccak_p a n ⦃ r => st r = keccakP n.val (st a) ⦄
  shake128_spec : keccak.Xof.shake128 ⦃ x => Took x 168 24 0x1F [] ⦄
  shake256_spec : keccak.Xof.shake256 ⦃ x => Took x 136 24 0x1F [] ⦄
  sha3_224_spec : keccak.Xof.sha3_224 ⦃ x => Took x 144 24 0x06 [] ⦄
  sha3_256_spec : keccak.Xof.sha3_256 ⦃ x => Took x 136 24 0x06 [] ⦄
  sha3_384_spec : keccak.Xof.sha3_384 ⦃ x => Took x 104 24 0x06 [] ⦄
  sha3_512_spec : keccak.Xof.sha3_512 ⦃ x => Took x 72 24 0x06 [] ⦄
  turbo_shake128_spec : ∀ (d : U8) (h1 : 1 ≤ d.val) (h : d.val < 128),
    keccak.Xof.turbo_shake128 d ⦃ x => Took x 168 12 (byte d) [] ⦄
  turbo_shake256_spec : ∀ (d : U8) (h1 : 1 ≤ d.val) (h : d.val < 128),
    keccak.Xof.turbo_shake256 d ⦃ x => Took x 136 12 (byte d) [] ⦄
  absorb_spec : ∀ {r n d M} (x : keccak.Xof) (data : Slice U8) (h : Took x r n d M),
    keccak.Xof.absorb x data ⦃ y => Took y r n d (M ++ bytes data.val) ⦄
  with_spec : ∀ {r n d M} (x : keccak.Xof) (data : Slice U8) (h : Took x r n d M),
    keccak.Xof.with x data ⦃ y => Took y r n d (M ++ bytes data.val) ⦄
  finish_spec : ∀ {r n d M} (x : keccak.Xof) (h : Took x r n d M),
    keccak.Xof.finish x ⦃ s => Gives s (spongeP r n d M) 0 ⦄
  byte_spec : ∀ {f i} (s : keccak.Stream) (h : Gives s f i),
    keccak.Stream.byte s ⦃ b t => byte b = f i ∧ Gives t f (i + 1) ⦄
  squeeze_spec : ∀ {f i} (s : keccak.Stream) (out : Slice U8) (h : Gives s f i),
    keccak.Stream.squeeze s out ⦃ t y => y.val.length = out.val.length ∧ bytes y.val = read f i out.val.length ∧
      Gives t f (i + out.val.length) ⦄
  digest32_spec : ∀ {r n d M} (x : keccak.Xof) (h : Took x r n d M),
    keccak.Xof.digest32 x ⦃ y => bytes y.val = read (spongeP r n d M) 0 32 ⦄
  digest64_spec : ∀ {r n d M} (x : keccak.Xof) (h : Took x r n d M),
    keccak.Xof.digest64 x ⦃ y => bytes y.val = read (spongeP r n d M) 0 64 ⦄
  xof_clone_spec : ∀ (x : keccak.Xof), keccak.Xof.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄
  absorb_number_spec : ∀ {r n d M} (x : keccak.Xof) (a : U64) (h : Took x r n d M),
    keccak.Xof.absorb_number x a ⦃ y => Took y r n d (M ++ leftEncode a.val) ⦄
  absorb_string_spec : ∀ {r n d M} (x : keccak.Xof) (s : Slice U8) (h : Took x r n d M) (hs : s.val.length < 2 ^ 61),
    keccak.Xof.absorb_string x s ⦃ y => Took y r n d (M ++ encodeString (bytes s.val)) ⦄
  cshake256_spec : ∀ (N S : Slice U8) (hN : N.val.length < 2 ^ 61) (hS : S.val.length < 2 ^ 61),
    keccak.Xof.cshake256 N S ⦃ x => if N.val = [] ∧ S.val = [] then Took x 136 24 0x1F []
      else Took x 136 24 0x04 (cshakeHead (bytes N.val) (bytes S.val)) ⦄
  labelled_spec : ∀ (S : Slice U8) (h : S.val ≠ []) (hS : S.val.length < 2 ^ 61),
    keccak.Xof.labelled S ⦃ x => Took x 136 24 0x04 (cshakeHead [] (bytes S.val)) ⦄
  kmac256_spec : ∀ (K S : Slice U8) (hK : K.val.length < 2 ^ 61) (hS : S.val.length < 2 ^ 61),
    keccak.Xof.kmac256 K S ⦃ x => Took x 136 24 0x04 (kmacHead (bytes K.val) (bytes S.val)) ⦄
  finish_kmac_xof_spec : ∀ {r n d M} (x : keccak.Xof) (h : Took x r n d M),
    keccak.Xof.finish_kmac_xof x ⦃ s => Gives s (spongeP r n d (M ++ [0, 1])) 0 ⦄

/-- Bit packing. -/
structure PackParts : Prop where
  pack_spec : ∀ (w : Poly) (bits : U32) (y : Slice U8) (i : Usize) (h1 : 1 ≤ bits.val) (h32 : bits.val ≤ 32)
    (hw : Under (2 ^ bits.val) w) (hy : i.val + 32 * bits.val ≤ y.val.length),
    encode.pack w bits y i ⦃ r => Written r.val y.val i.val (simpleBitPack (ri w) (2 ^ bits.val - 1)) ⦄
  unpack_spec : ∀ (y : Slice U8) (i : Usize) (bits : U32) (h1 : 1 ≤ bits.val) (h32 : bits.val ≤ 32)
    (hy : i.val + 32 * bits.val ≤ y.val.length),
    encode.unpack y i bits ⦃ w => Under (2 ^ bits.val) w ∧
      ri w = simpleBitUnpack (part (bytes y.val) i.val (32 * bits.val)) (2 ^ bits.val - 1) ⦄
  pack_centred_spec : ∀ (w : Poly) (b bits : U32) (y : Slice U8) (i : Usize) (h1 : 1 ≤ bits.val) (h22 : bits.val ≤ 22)
    (hb : b.val < 2 ^ bits.val) (hw : Red w)
    (hr : ∀ j : Fin 256, (b.val : ℤ) - 2 ^ bits.val < (centre1 (rq w))[j] ∧ (centre1 (rq w))[j] ≤ b.val)
    (hy : i.val + 32 * bits.val ≤ y.val.length),
    encode.pack_centred w b bits y i ⦃ r =>
      Written r.val y.val i.val (bitPack (centre1 (rq w)) (2 ^ bits.val - 1 - b.val) b.val) ⦄
  unpack_centred_spec : ∀ (y : Slice U8) (i : Usize) (b bits : U32) (h1 : 1 ≤ bits.val) (h22 : bits.val ≤ 22)
    (hb : b.val < 2 ^ bits.val) (hy : i.val + 32 * bits.val ≤ y.val.length),
    encode.unpack_centred y i b bits ⦃ w => Red w ∧
      rq w = toRq (bitUnpack (part (bytes y.val) i.val (32 * bits.val)) (2 ^ bits.val - 1 - b.val) b.val) ⦄

/-- Encodings. -/
structure EncodeParts : Prop where
  pk_encode_spec : ∀ (set : params.Set) (rho : Array U8 32#usize) (t1 : Slice Poly) (pk : Slice U8)
    (ht : AllUnder 1024 t1.val (par set).k) (hp : (par set).pkLen ≤ pk.val.length),
    encode.pk_encode set rho t1 pk ⦃ r => Written r.val pk.val 0 (pkEncode (par set) (bytes rho.val) (vi t1.val _)) ⦄
  pk_decode_spec : ∀ (set : params.Set) (pk : Slice U8) (t1 : Slice Poly)
    (hp : (par set).pkLen ≤ pk.val.length) (ht : (par set).k ≤ t1.val.length),
    encode.pk_decode set pk t1 ⦃ rho t => AllUnder 1024 t.val (par set).k ∧
      (bytes rho.val, vi t.val _) = pkDecode (par set) (bytes pk.val) ∧ SameFrom (par set).k t.val t1.val ⦄
  sk_encode_spec : ∀ (set : params.Set) (x : encode.SecretParts) (s : Secret (par set)) (sk : Slice U8)
    (hx : IsSecret x s) (h1 : Fips204.norm s.s1 ≤ (par set).eta) (h2 : Fips204.norm s.s2 ≤ (par set).eta)
    (h0 : Within (-4096) 4096 s.t0) (hs : (par set).skLen ≤ sk.val.length),
    encode.sk_encode set x sk ⦃ r => Written r.val sk.val 0 (skEncode (par set) s) ⦄
  sk_decode_spec : ∀ (set : params.Set) (sk : Slice U8) (hs : (par set).skLen ≤ sk.val.length),
    encode.sk_decode set sk ⦃ x => IsSecret x (skDecode (par set) (bytes sk.val)) ⦄
  hint_weight_spec : ∀ (h : Slice Hint) (k : Usize) (hk : k.val ≤ h.val.length) (h8 : k.val ≤ 2 ^ 23),
    encode.hint_weight h k ⦃ n => n.val = weight (v2 h.val k.val) ⦄
  sig_encode_spec : ∀ (set : params.Set) (ct : Slice U8) (z : Slice Poly) (h : Slice Hint) (sig : Slice U8)
    (hz : AllRed z.val (par set).l)
    (hr : Within (-(par set).gamma1) (par set).gamma1 (Fips204.centre (vq z.val (par set).l)))
    (hh : (par set).k ≤ h.val.length),
    encode.sig_encode set ct z h sig ⦃ b r => (b = true ↔ sig.val.length = (par set).sigLen ∧
        (par set).lambda / 4 ≤ ct.val.length ∧ weight (v2 h.val (par set).k) ≤ (par set).omega) ∧
      (b = false → r = sig) ∧ (b = true → bytes r.val = sigEncode (par set)
        ((bytes ct.val).take ((par set).lambda / 4)) (Fips204.centre (vq z.val _)) (v2 h.val _)) ⦄
  sig_decode_spec : ∀ (set : params.Set) (sig : Slice U8) (z : Slice Poly) (h : Slice Hint)
    (hz : (par set).l ≤ z.val.length) (hh : (par set).k ≤ h.val.length),
    encode.sig_decode set sig z h ⦃ b z' h' => z'.val.length = z.val.length ∧ h'.val.length = h.val.length ∧
      (b = true ↔ sig.val.length = (par set).sigLen ∧ (sigDecode (par set) (bytes sig.val)).2.2.isSome) ∧
      (b = true → AllRed z'.val (par set).l ∧ vq z'.val _ = modq (sigDecode (par set) (bytes sig.val)).2.1 ∧
        some (v2 h'.val _) = (sigDecode (par set) (bytes sig.val)).2.2) ⦄
  w1_encode_spec : ∀ (set : params.Set) (w1 : Slice Poly) (y : Slice U8)
    (hw : AllUnder ((q - 1) / (2 * (par set).gamma2)) w1.val (par set).k)
    (hy : 32 * bitlen ((q - 1) / (2 * (par set).gamma2) - 1) * (par set).k ≤ y.val.length),
    encode.w1_encode set w1 y ⦃ r => Written r.val y.val 0 (w1Encode (par set) (vi w1.val _)) ⦄

/-- Samplers on public seeds. -/
structure SampleParts : Prop where
  try_sample_in_ball_spec : ∀ (P : Fips204.Params) (seed : Slice U8) (tau : Usize) (ht : tau.val = P.tau) (h : P.tau ≤ 64),
    sample.try_sample_in_ball seed tau ⦃ c b => Red c ∧ norm1 (centre1 (rq c)) ≤ 1 ∧ ∑ j : Fin 256, (centre1 (rq c))[j].natAbs ≤ P.tau ∧
      (b = true ↔ (sampleInBall P real used (bytes seed.val)).isSome) ∧ ∀ x ∈ sampleInBall P real used (bytes seed.val), rq c = toRq x ⦄
  sample_in_ball_spec : ∀ (P : Fips204.Params) (seed : Slice U8) (tau : Usize) (ht : tau.val = P.tau) (h : P.tau ≤ 64),
    sample.sample_in_ball seed tau ⦃ c => Red c ∧ norm1 (centre1 (rq c)) ≤ 1 ∧ ∑ j : Fin 256, (centre1 (rq c))[j].natAbs ≤ P.tau ∧
      ∀ x ∈ sampleInBall P real used (bytes seed.val), rq c = toRq x ⦄
  try_challenge_spec : ∀ (set : params.Set) (ct : Slice U8) (hc : (par set).lambda / 4 ≤ ct.val.length),
    sample.try_challenge set ct ⦃ c b => Red c ∧ norm1 (centre1 (rq c)) ≤ 1 ∧ ∑ j : Fin 256, (centre1 (rq c))[j].natAbs ≤ (par set).tau ∧
      (b = true ↔ (sampleInBall (par set) real used ((bytes ct.val).take ((par set).lambda / 4))).isSome) ∧
      ∀ x ∈ sampleInBall (par set) real used ((bytes ct.val).take ((par set).lambda / 4)), rq c = toRq x ⦄
  challenge_spec : ∀ (set : params.Set) (ct : Slice U8) (hc : (par set).lambda / 4 ≤ ct.val.length),
    sample.challenge set ct ⦃ c => Red c ∧ norm1 (centre1 (rq c)) ≤ 1 ∧ ∑ j : Fin 256, (centre1 (rq c))[j].natAbs ≤ (par set).tau ∧
      ∀ x ∈ sampleInBall (par set) real used ((bytes ct.val).take ((par set).lambda / 4)), rq c = toRq x ⦄
  try_uniform_spec : ∀ {f i} (s : keccak.Stream) (h : Gives s f i),
    sample.try_uniform s ⦃ r t => Red r.1 ∧ (r.2 = true ↔ (rejNTTPoly ⟨real.H, fun _ j => f (i + j)⟩ used []).isSome) ∧
      (∀ x ∈ rejNTTPoly ⟨real.H, fun _ j => f (i + j)⟩ used [], rq r.1 = x) ∧ ∃ m ≤ 6, Gives t f (i + 168 * m) ⦄
  uniform_spec : ∀ {f i} (s : keccak.Stream) (h : Gives s f i),
    sample.uniform s ⦃ a t => Red a ∧ (∀ x ∈ rejNTTPoly ⟨real.H, fun _ j => f (i + j)⟩ used [], rq a = x) ∧
      ∃ m ≤ 6, Gives t f (i + 168 * m) ⦄
  expand_a_entry_spec : ∀ (rho : Array U8 32#usize) (r s : Usize),
    sample.expand_a_entry rho r s ⦃ a => Red a ∧
      ∀ x ∈ rejNTTPoly real used (bytes rho.val ++ integerToBytes s.val 1 ++ integerToBytes r.val 1), rq a = x ⦄
  try_expand_a_spec : ∀ (set : params.Set) (rho : Array U8 32#usize),
    sample.try_expand_a set rho ⦃ m b => (∃ A : Vector (Vector Rq (par set).l) (par set).k, IsMatrix m A) ∧
      (b = true ↔ (expandA (par set) real used (bytes rho.val)).isSome) ∧
      ∀ A ∈ expandA (par set) real used (bytes rho.val), IsMatrix m A ⦄
  expand_a_spec : ∀ (set : params.Set) (rho : Array U8 32#usize),
    sample.expand_a set rho ⦃ m => (∃ A : Vector (Vector Rq (par set).l) (par set).k, IsMatrix m A) ∧
      ∀ A ∈ expandA (par set) real used (bytes rho.val), IsMatrix m A ⦄

/-- Samplers on secret seeds. -/
structure SecretParts : Prop where
  bounded_spec : ∀ (P : Fips204.Params) (eta : U32) (rho : Array U8 64#usize) (n : U32) (he : eta.val = P.eta)
    (h : P.eta = 2 ∨ P.eta = 4) (hn : n.val < 2 ^ 16),
    sample.bounded eta rho n ⦃ a b => Red a ∧
      (b = true ↔ (rejBoundedPoly P real used (bytes rho.val ++ integerToBytes n.val 2)).isSome) ∧
      ∀ x ∈ rejBoundedPoly P real used (bytes rho.val ++ integerToBytes n.val 2), rq a = toRq x ⦄
  expand_s_spec : ∀ (set : params.Set) (rho : Array U8 64#usize) (s1 s2 : Slice Poly)
    (h1 : (par set).l ≤ s1.val.length) (h2 : (par set).k ≤ s2.val.length),
    sample.expand_s set rho s1 s2 ⦃ b t1 t2 => AllRed t1.val (par set).l ∧ AllRed t2.val (par set).k ∧
      SameFrom (par set).l t1.val s1.val ∧ SameFrom (par set).k t2.val s2.val ∧
      (b = true ↔ (expandS (par set) real used (bytes rho.val)).isSome) ∧
      ∀ x ∈ expandS (par set) real used (bytes rho.val), vq t1.val _ = modq x.1 ∧ vq t2.val _ = modq x.2 ⦄
  expand_mask_spec : ∀ (set : params.Set) (rho : Array U8 64#usize) (kappa : U32) (y : Slice Poly)
    (hk : kappa.val + (par set).l ≤ 2 ^ 16) (hy : (par set).l ≤ y.val.length),
    sample.expand_mask set rho kappa y ⦃ r => AllRed r.val (par set).l ∧
      vq r.val _ = modq (expandMask (par set) real (bytes rho.val) kappa.val) ∧ SameFrom (par set).l r.val y.val ⦄

/-- tr, mu and the commitment hash, and the public key of a vector t. -/
structure HashesParts : Prop where
  tr_spec : ∀ (pk : Slice U8), hash.tr pk ⦃ r => bytes r.val = real.h (bytes pk.val) 64 ⦄
  mu_internal_spec : ∀ (tr : Array U8 64#usize) (M : Slice U8),
    hash.mu_internal tr M ⦃ r => bytes r.val = real.h (bytes tr.val ++ bytes M.val) 64 ⦄
  mu_spec : ∀ (tr : Array U8 64#usize) (ctx M : Slice U8),
    hash.mu tr ctx M ⦃ r => (r.isSome ↔ ctx.val.length ≤ 255) ∧ ∀ mu ∈ r, bytes mu.val = real.h (bytes tr.val ++
      (integerToBytes 0 1 ++ integerToBytes ctx.val.length 1 ++ bytes ctx.val ++ bytes M.val)) 64 ⦄
  mu_hashed_spec : ∀ (tr : Array U8 64#usize) (ctx : Slice U8) (oid : Array U8 11#usize) (M : Slice U8),
    hash.mu_hashed tr ctx oid M ⦃ r => (r.isSome ↔ ctx.val.length ≤ 255) ∧ ∀ mu ∈ r, bytes mu.val = real.h (bytes tr.val ++
      (integerToBytes 1 1 ++ integerToBytes ctx.val.length 1 ++ bytes ctx.val ++ bytes oid.val ++ bytes M.val)) 64 ⦄
  commitment_hash_spec : ∀ (set : params.Set) (mu : Array U8 64#usize) (w1 : Slice Poly)
    (hw : AllUnder ((q - 1) / (2 * (par set).gamma2)) w1.val (par set).k),
    hash.commitment_hash set mu w1 ⦃ r => bytes r.val =
      real.h (bytes mu.val ++ w1Encode (par set) (vi w1.val _)) ((par set).lambda / 4) ++
        List.replicate (64 - (par set).lambda / 4) 0 ⦄
  split_public_spec : ∀ (set : params.Set) (rho : Array U8 32#usize) (t : Slice Poly) (pk : Slice U8)
    (ht : AllRed t.val (par set).k) (hp : (par set).pkLen ≤ pk.val.length),
    sign.split_public set rho t pk ⦃ t0 r => AllRed t0.val (par set).k ∧ SameFrom (par set).k t0.val t.val ∧
      vq t0.val _ = modq ((vq t.val (par set).k).map (·.map fun x => (power2Round x).2)) ∧
      Written r.val pk.val 0 (pkEncode (par set) (bytes rho.val) ((vq t.val _).map (·.map fun x => (power2Round x).1))) ⦄
  signing_tr_spec : ∀ (key : sign.SigningKey), sign.SigningKey.tr key ⦃ r => r = key.parts.tr ⦄
  reduced_spec : ∀ (v : Slice Poly) (n : Usize) (h : n.val ≤ v.val.length), verify.reduced v n ⦃ r => (r = true ↔ AllRed v.val n.val) ⦄

/-- The whole result of each sampler, past its bound too, and the place to which a stream moves. -/
structure ExactParts : Prop where
  try_sample_in_ball_exact : ∀ (seed : Slice U8) (tau : Usize) (ht : tau.val ≤ 64),
    sample.try_sample_in_ball seed tau ⦃ c b => Red c ∧ rq c = toRq (ballLoop real used tau.val (bytes seed.val)).1 ∧
      b = decide ((ballLoop real used tau.val (bytes seed.val)).2 = 256) ⦄
  sample_in_ball_exact : ∀ (seed : Slice U8) (tau : Usize) (ht : tau.val ≤ 64),
    sample.sample_in_ball seed tau ⦃ c => Red c ∧ rq c = toRq (ballLoop real used tau.val (bytes seed.val)).1 ⦄
  try_challenge_exact : ∀ (set : params.Set) (ct : Slice U8) (hc : (par set).lambda / 4 ≤ ct.val.length),
    sample.try_challenge set ct ⦃ c b => Red c ∧
      rq c = toRq (ballLoop real used (par set).tau ((bytes ct.val).take ((par set).lambda / 4))).1 ∧
      b = (sampleInBall (par set) real used ((bytes ct.val).take ((par set).lambda / 4))).isSome ⦄
  challenge_exact : ∀ (set : params.Set) (ct : Slice U8) (hc : (par set).lambda / 4 ≤ ct.val.length),
    sample.challenge set ct ⦃ c => Red c ∧
      rq c = toRq (ballLoop real used (par set).tau ((bytes ct.val).take ((par set).lambda / 4))).1 ⦄
  try_uniform_exact : ∀ {f i} (s : keccak.Stream) (h : Gives s f i),
    sample.try_uniform s ⦃ r t => Red r.1 ∧ rq r.1 = nttPoly (fun j => f (i + j)) used.ntt ∧
      r.2 = decide (256 ≤ (accepted (fun j => f (i + j)) used.ntt).length) ∧
      Gives t f (i + 168 * nttBlocks fun j => f (i + j)) ⦄
  uniform_exact : ∀ {f i} (s : keccak.Stream) (h : Gives s f i),
    sample.uniform s ⦃ a t => Red a ∧ rq a = nttPoly (fun j => f (i + j)) used.ntt ∧
      Gives t f (i + 168 * nttBlocks fun j => f (i + j)) ⦄
  expand_a_entry_exact : ∀ (rho : Array U8 32#usize) (r s : Usize),
    sample.expand_a_entry rho r s ⦃ a => Red a ∧
      rq a = nttPoly (real.G (bytes rho.val ++ integerToBytes s.val 1 ++ integerToBytes r.val 1)) used.ntt ⦄
  try_expand_a_exact : ∀ (set : params.Set) (rho : Array U8 32#usize),
    sample.try_expand_a set rho ⦃ m b => IsMatrix m (matrixOf (par set) real used (bytes rho.val)) ∧
      (∀ r < (8 : ℕ), ∀ s < (7 : ℕ), (par set).k ≤ r ∨ (par set).l ≤ s → (m.rows.val[r]!).val[s]! = Array.repeat 256#usize 0#u32) ∧
      b = (expandA (par set) real used (bytes rho.val)).isSome ⦄
  expand_a_exact : ∀ (set : params.Set) (rho : Array U8 32#usize),
    sample.expand_a set rho ⦃ m => IsMatrix m (matrixOf (par set) real used (bytes rho.val)) ∧
      ∀ r < (8 : ℕ), ∀ s < (7 : ℕ), (par set).k ≤ r ∨ (par set).l ≤ s → (m.rows.val[r]!).val[s]! = Array.repeat 256#usize 0#u32 ⦄
  bounded_exact : ∀ (P : Fips204.Params) (eta : U32) (rho : Array U8 64#usize) (n : U32) (he : eta.val = P.eta)
    (h : P.eta = 2 ∨ P.eta = 4) (hn : n.val < 2 ^ 16),
    sample.bounded eta rho n ⦃ a b => Red a ∧ rq a = toRq (boundedPoly P real used (bytes rho.val ++ integerToBytes n.val 2)) ∧
      b = (rejBoundedPoly P real used (bytes rho.val ++ integerToBytes n.val 2)).isSome ⦄
  expand_s_exact : ∀ (set : params.Set) (rho : Array U8 64#usize) (s1 s2 : Slice Poly)
    (h1 : (par set).l ≤ s1.val.length) (h2 : (par set).k ≤ s2.val.length),
    sample.expand_s set rho s1 s2 ⦃ b t1 t2 => AllRed t1.val (par set).l ∧ AllRed t2.val (par set).k ∧
      SameFrom (par set).l t1.val s1.val ∧ SameFrom (par set).k t2.val s2.val ∧
      vq t1.val _ = modq (vectorsOf (par set) real used (bytes rho.val)).1 ∧
      vq t2.val _ = modq (vectorsOf (par set) real used (bytes rho.val)).2 ∧
      b = (expandS (par set) real used (bytes rho.val)).isSome ⦄

def Parts : Prop := ParamsParts ∧ ScalarParts ∧ RingParts ∧ NttParts ∧ RoundParts ∧ KeccakParts ∧ PackParts ∧
  EncodeParts ∧ SampleParts ∧ SecretParts ∧ HashesParts ∧ ExactParts

end Refine.Mldsa
