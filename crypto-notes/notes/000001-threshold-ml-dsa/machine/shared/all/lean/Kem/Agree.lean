import Kem.Arrays
import OnLists.BaseEq
/-! The parts on arrays are those of FIPS 203, and so are the algorithms built from them, for each parameter set and all lists. -/
namespace KemArrays
open Standards Standards.Fips203 OnLists Agree.MlKem
open Threshold hiding Bytes
open Kem (Hashes On.candidates)
open Sig.Encode (simpleBitPack simpleBitUnpack bitsToInt intToBits)

def view (f : Rq) : Kem.Poly := f.toArray.map (·.val)

theorem sha_H : Kem.sha3.H = Kem.H := funext fun x => by
  rw [Kem.H, Kem.sha, Keccak.map_sponge (by decide) (by decide)]; dsimp only [Kem.sha3]; unfold SHA3_256; rw [Fips202.Functions.text_SHA3_256]; unfold Fips202.SHA3_256 Fips202.KECCAK; congr 2
theorem sha_G : Kem.sha3.G = Kem.G := funext fun x => by
  rw [Kem.G, Kem.sha, Keccak.map_sponge (by decide) (by decide)]; dsimp only [Kem.sha3]; unfold SHA3_512; rw [Fips202.Functions.text_SHA3_512]; unfold Fips202.SHA3_512 Fips202.KECCAK; congr 2
theorem sha_128 : Kem.sha3.shake128 = fun x n => Kem.sha 168 0x1F n x := funext fun x => funext fun n => (Keccak.map_G x n).symm
theorem sha_256 : Kem.sha3.shake256 = fun x n => Kem.sha 136 0x1F n x := funext fun x => funext fun n => (Keccak.map_H x n).symm

theorem at_view (f : Rq) (j : Nat) : (view f)[j]! = (entry f j).val := by
  by_cases h : j < 256 <;> simp [view, entry, h]

theorem poly_eq {g : Nat → Nat} {f : Rq} (h : ∀ j (hj : j < 256), g j % 3329 = f[j].val) : Kem.poly g = view f :=
  Array.ext (by simp [Kem.poly, view]) fun j _ hj => by
    have : j < 256 := by simpa [view] using hj
    simp only [Kem.poly, view, Array.getElem_ofFn, Array.getElem_map, Vector.getElem_toArray]; exact h j this

theorem pack_eq (d : Nat) {m} [Modulus d m] (F : Vector (Z m) 256) {w : Nat → Nat}
    (h : ∀ j (hj : j < 256), w j = F[j].val) : simpleBitPack d w = nats (ByteEncode d F).toList := by
  have e : nats (ByteEncode d F).toList = nats (Fips204.BitsToBytes (BytesToBits (ByteEncode d F))).toList := by
    rw [← Fips204.BitsToBytes_BytesToBits (ByteEncode d F).toList, nats_BitsToBytes, nats_BitsToBytes, Fips204.BytesToBits_eq, BytesToBits_eq]
  rw [e, nats_BitsToBytes, BytesToBits_eq, bits_ByteEncode, simpleBitPack, List.map_flatMap]
  exact congrArg _ (flatMap_eq fun i => by rw [intToBits_eq, h i i.isLt]; rfl)

theorem testBit_unpack (d : Nat) (x : List Nat) (i j : Nat) : (simpleBitUnpack d x i).testBit j =
    (j < d && (BitVec.ofNat 8 (x.getD ((i * d + j) / 8) 0)).getLsbD ((i * d + j) % 8)) := by
  rw [← field_bytes, testBit_field, getD_bytes]

theorem unpack_eq (d : Nat) (x : List Nat) (i : Fin 256) : simpleBitUnpack d x i = segment d (fit _ x) i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_unpack, segment, testBit_sum]
  split
  next hj => simp [getElem_BytesToBits, hj, fit, Nat.mod_lt]
  next hj => simp [hj]

theorem encode_eq (f : Rq) : Kem.encode (view f) = nats (ByteEncode 12 f).toList :=
  pack_eq 12 f fun j hj => by rw [at_view, entry_eq]
theorem decode_eq (x : List Nat) : Kem.decode x = view (ByteDecode 12 (fit _ x)) :=
  poly_eq fun j hj => by rw [val_ByteDecode, ← unpack_eq 12 x]
theorem compress_eq (d) [Modulus d (2 ^ d)] (f : Rq) :
    Kem.compress d (view f) = nats (ByteEncode d (f.map (Compress d))).toList :=
  pack_eq d _ fun j hj => by
    rw [at_view, entry_eq, Vector.getElem_map, val_Compress, Nat.pow_succ', Nat.mul_assoc]; rfl
theorem decompress_eq (d) [Modulus d (2 ^ d)] (x : List Nat) :
    Kem.decompress d x = view ((ByteDecode d (fit _ x)).map (Decompress d)) :=
  poly_eq fun j hj => by
    rw [Vector.getElem_map, val_Decompress, val_ByteDecode, Nat.mod_eq_of_lt (segment_lt ..), ← unpack_eq d x,
      Nat.pow_succ', Nat.mul_assoc]; rfl

theorem unpack_step (a b c : Nat) (s : List Nat) (i : Nat) : simpleBitUnpack 12 (a :: b :: c :: s) (i + 2) = simpleBitUnpack 12 s i :=
  Nat.eq_of_testBit_eq fun j => by
    rw [testBit_unpack, testBit_unpack, show ((i + 2) * 12 + j) / 8 = (i * 12 + j) / 8 + 1 + 1 + 1 by omega,
      show ((i + 2) * 12 + j) % 8 = (i * 12 + j) % 8 by omega]; rfl
theorem unpack_two {a b c : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (s : List Nat) :
    simpleBitUnpack 12 (a :: b :: c :: s) 0 = a + 256 * (b % 16) ∧ simpleBitUnpack 12 (a :: b :: c :: s) 1 = b / 16 + 16 * c := by
  simp only [simpleBitUnpack, Sig.Encode.bytesToBits, List.flatMap_cons, intToBits, List.cons_append, List.nil_append, Nat.zero_mul,
    Nat.one_mul, List.drop_zero, List.drop_succ_cons, List.take_succ_cons, List.take_zero, bitsToInt]
  omega
theorem candidates_eq (n : Nat) {s : List Nat} (l : s.length = 3 * n) (b : ∀ x ∈ s, x < 256) :
    (List.range (2 * n)).map (simpleBitUnpack 12 s) = On.candidates s := by
  induction n generalizing s with
  | zero => cases List.eq_nil_of_length_eq_zero l; rfl
  | succ n ih =>
    match s, l with
    | x :: y :: z :: s, l =>
      have e := unpack_two (b x (by simp)) (b y (by simp)) (b z (by simp)) s
      rw [On.candidates, ← ih (by simpa [Nat.mul_succ] using l) fun w m => b w (by simp [m]), ← e.1, ← e.2, Nat.mul_succ,
        List.range_succ_eq_map, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Function.comp_def, unpack_step]

theorem cbd_eq (y : List Nat) : (Kem.poly fun j => let x := simpleBitUnpack 4 y j
    x % 2 + x / 2 % 2 + (Kem.q - 1) * (x / 4 % 2 + x / 8)) = view (SamplePolyCBD 2 (fit _ y)) :=
  poly_eq fun j hj => by
    rw [show simpleBitUnpack 4 y j = _ from unpack_eq 4 y ⟨j, hj⟩, segment, SamplePolyCBD]
    generalize BytesToBits (ℓ := 128) (fit _ y) = b
    simp only [Vector.getElem_ofFn, val_mod, sum_succ, show 2 * j * 2 = j * 4 by omega]
    simp [sum, Kem.q, Nat.add_assoc]
    cases b[j * 4] <;> cases b[j * 4 + 1] <;> cases b[j * 4 + 2] <;> cases b[j * 4 + 3] <;> rfl

attribute [local irreducible] Kem.poly

theorem zeta_eq : ∀ i < 128, Kem.zeta i = (zeta i).val := by decide +kernel
theorem γ_eq : ∀ i : Fin 128, 17 ^ (2 * Kem.bitRev7 i + 1) % 3329 = (gamma i).val := by decide +kernel

theorem val_sub (a b : Z q) : (a.val + (Kem.q - 1) * b.val) % 3329 = (a - b).val := by
  simp only [Fin.val_sub, Kem.q, q]; omega

theorem add_eq (f g : Rq) : Kem.add (view f) (view g) = view (f + g) :=
  poly_eq fun j hj => by rw [at_view, at_view, entry_eq, entry_eq, Vector.getElem_add, Fin.val_add]

theorem sub_eq (f g : Rq) : Kem.sub (view f) (view g) = view (f - g) :=
  poly_eq fun j hj => by rw [at_view, at_view, entry_eq, entry_eq, Vector.getElem_sub, val_sub]

theorem ntt_eq (f : Rq) : Kem.ntt (view f) = view (NTT f) := by
  rw [Kem.ntt, NTT_eq]
  refine foldl_view (view := view) (g := forward) (by decide +kernel) (fun f len hl => poly_eq fun i hi => ?_) f
  simp only [forward, layer, Vector.getElem_ofFn, at_view, zeta_eq _ (hl i hi).1]
  split
  · simp [Fin.val_add, Fin.val_mul]
  · rw [← val_sub, Fin.val_mul]; simp only [Kem.q, q]; omega

theorem nttInv_eq (f : Tq) : Kem.nttInv (view f) = view (NTTinv f) := by
  rw [Kem.nttInv, NTTinv_eq, foldl_view (view := view) (g := backward) (by decide +kernel)
    (fun f len hl => poly_eq fun i hi => by
      simp only [backward, layer, Vector.getElem_ofFn, at_view, zeta_eq _ (hl i hi).2]
      split
      · simp [Fin.val_add]
      · simp [← val_sub, Fin.val_mul]) f]
  exact poly_eq fun j hj => by rw [at_view, entry_eq, Vector.getElem_smul, show ∀ a b : Z q, a • b = a * b from fun _ _ => rfl, Fin.val_mul]; rfl

theorem mul_eq (f g : Tq) : Kem.mul (view f) (view g) = view (f ×T g) :=
  poly_eq fun j hj => by
    have := getElem_MultiplyNTTs f g ⟨j / 2, by omega⟩
    simp only [BaseCaseMultiply, Prod.mk.injEq, ← entry_eq] at this
    simp only [at_view, ← entry_eq]
    split
    · rw [show 2 * (j / 2) = j by omega] at this
      simp [this.1, Fin.val_add, Fin.val_mul, ← γ_eq]
    · rw [show 2 * (j / 2) + 1 = j by omega, show 2 * (j / 2) = j - 1 by omega] at this
      simp [this.2, Fin.val_add, Fin.val_mul]

theorem sum_one (f : Fin 1 → Tq) : sum 1 f = f 0 := by ext1; simp [sum, List.finRange_succ]

theorem nats_flatMap {k β} {f : Nat → List Nat} {v : Vector β k} {g : β → Bytes} (h : ∀ i : Fin k, f i = nats (g v[i])) :
    (List.range k).flatMap f = nats (v.toList.flatMap g) := by
  rw [flatMap_eq (g := fun x => nats (g x)) h, nats, List.map_flatMap]; rfl
theorem slice_fit {N a b s : Nat} (x : List Nat) (h) : slice (fit N x) a b (s := s) h = fit s (x.drop a) := by
  ext1 i hi; simp [slice, fit]

/-! ## Under functions -/

theorem mapM_id {α β} (f : α → Id β) (l : List α) : l.mapM f = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih]; rfl

variable [P : ParameterSet] (h : Hashes Id)
theorem matrix_eq (ρ : List Nat) : Kem.On.matrix h ρ =
    Vector.ofFn fun i : Fin k => Vector.ofFn fun j : Fin k => (Kem.On.sampleNTT h (ρ ++ [j.val, i.val]) : Tq) := by
  have e : Kem.On.matrix h ρ = Vector.ofFn fun i : Fin k => Vector.ofFn fun j : Fin k =>
    ((List.range (k * k)).mapM (m := Id) fun n => Kem.On.sampleNTT h (ρ ++ [n % k, n / k])).getD (k * i + j) 0 := rfl
  rw [e, mapM_id]
  refine congrArg _ (funext fun i => congrArg _ (funext fun j => ?_))
  have : k * i + j < k * k := Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (Nat.mul_le_mul_left k i.isLt)
  simp [this, Nat.mod_eq_of_lt j.isLt, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt]
theorem noises_eq (η s N) : Kem.On.noises h η s N = Vector.ofFn fun i : Fin k => (Kem.On.noise h η s (N + i) : Rq) := by
  have e : Kem.On.noises h η s N = Vector.ofFn fun i : Fin k => ((List.range' N k).mapM (m := Id) (Kem.On.noise h η s)).getD i 0 := rfl
  rw [e, mapM_id]
  exact congrArg _ (funext fun i => by simp)

omit P in
theorem sample_eq (seed : List Nat) {s : List Nat} (e : h.shake128 seed 840 = s) (l : s.length = 840) (b : ∀ x ∈ s, x < 256) :
    Kem.poly ((((List.range 560).map (simpleBitUnpack 12 s)).filter (· < Kem.q)).getD · 0) = view (Kem.On.sampleNTT h seed) := by
  rw [candidates_eq 280 l b, ← e]
  exact poly_eq fun j hj => by
    show _ = (Vector.ofFn fun j : Fin 256 => (((On.candidates (h.shake128 seed 840)).filter (· < q)).getD j 0 : Nat) mod q)[j].val
    rw [Vector.getElem_ofFn, val_mod]; rfl

/-- Vectors on arrays have k entries, and the samplers on arrays are those under h. -/
structure Fits (cat : (Nat → List Nat) → List Nat) (dot : (Nat → Kem.Poly) → (Nat → Kem.Poly) → Kem.Poly) : Prop where
  η : η₁ = 2 ∧ η₂ = 2
  cat (f) : cat f = (List.range k).flatMap f
  dot (f g) (u : Fin k → Tq) : (∀ j : Fin k, Kem.mul (f j) (g j) = view (u j)) → dot f g = view (sum k u)
structure Samples (sample : List Nat → Kem.Poly) (noise : List Nat → Nat → Kem.Poly) : Prop where
  sample (x) : sample x = view (Kem.On.sampleNTT h x)
  noise (s N) : noise s N = view (Kem.On.noise h 2 s N)

attribute [local irreducible] NTT NTTinv MultiplyNTTs ByteEncode ByteDecode Kem.compress Kem.decompress Kem.ntt Kem.nttInv
  Kem.On.matrix Kem.On.noises Kem.On.noise Kem.On.sampleNTT
variable {cat dot sample noise h} (fits : Fits cat dot)
include fits

theorem dot_eq {f g : Nat → Kem.Poly} {u v : Fin k → Tq} (hf : ∀ j : Fin k, f j = view (u j))
    (hg : ∀ j : Fin k, g j = view (v j)) : dot f g = view (sum k fun j => u j ×T v j) :=
  fits.dot _ _ _ fun j => by rw [hf, hg, mul_eq]

theorem decrypt_eq (dk c : List Nat) : Kem.On.decrypt dk c = Kem.compress 1 (Kem.sub (Kem.decompress dv (c.drop (32 * du * k)))
    (Kem.nttInv (dot (fun i => Kem.decode (dk.drop (384 * i))) fun i => Kem.ntt (Kem.decompress du (c.drop (32 * du * i)))))) := by
  rw [decompress_eq dv, dot_eq fits (fun j => decode_eq _) (fun j => by rw [decompress_eq du, ntt_eq]), nttInv_eq, sub_eq, compress_eq]
  simp [Kem.On.decrypt, K_PKE.Decrypt, Fips203.dot, ByteDecode.vec, slice_fit]

theorem checkKey_eq {ek : List Nat} (b : ∀ x ∈ ek.take (384 * k), x < 256) : (EncapsulationKeyCheck (bytes ek)).isSome =
    decide (ek.length = 384 * k + 32 ∧ cat (fun i => Kem.encode (Kem.decode (ek.drop (384 * i)))) = ek.take (384 * k)) := by
  by_cases l : ek.length = 384 * k + 32
  · have f : first (384 * k + 32) (bytes ek) (by simp [l]) = fit _ ek := by ext1 i hi; simp [bytes, fit, l, hi]
    have e : ((List.range k).flatMap fun i => Kem.encode (Kem.decode (ek.drop (384 * i)))) =
        nats (ByteEncode.vec 12 (ByteDecode.vec 12 (k := k) (fit _ ek))).toList := by
      rw [toList_ByteEncode_vec]
      exact nats_flatMap fun j => by rw [decode_eq, encode_eq]; simp [ByteDecode.vec, slice_fit]
    have t : ek.take (384 * k) = nats (fit (32 * 12 * k) ek).toList := by rw [toList_fit (by omega), nats_bytes b]
    simp only [EncapsulationKeyCheck, fits.cat, e, f, t, nats_inj, Vector.toList_inj, slice_fit, List.drop_zero, length_bytes, l]
    simp; split <;> simp_all
  · simp [EncapsulationKeyCheck, l]

variable (sm : Samples h sample noise)
include sm

theorem keyGen_eq {H G : List Nat → List Nat} (eH : h.H = H) (eG : h.G = G) (seed : List Nat) : Kem.On.keyGen h seed =
    let g := G (seed.take 32 ++ [k])
    let s := fun i => Kem.ntt (noise (g.drop 32) i)
    let ek := cat (fun i => Kem.encode (Kem.add (dot (fun j => sample (g.take 32 ++ [j, i])) s) (Kem.ntt (noise (g.drop 32) (k + i))))) ++ g.take 32
    (ek, cat (fun i => Kem.encode (s i)) ++ ek ++ H ek ++ seed.drop 32) := by
  simp only [Kem.On.keyGen, eH, eG, bind, pure, fits.cat, fits.η, noises_eq, matrix_eq, toList_ByteEncode_vec]
  generalize G _ = g
  rw [← nats_flatMap (g := fun f => (ByteEncode 12 f).toList) (f := fun i => Kem.encode (Kem.add (dot (fun j => sample (g.take 32 ++ [j, i]))
      fun i => Kem.ntt (noise (g.drop 32) i)) (Kem.ntt (noise (g.drop 32) (k + i))))) fun i => by
      rw [dot_eq fits (fun j => sm.sample _) (fun j => by rw [sm.noise, ntt_eq]), sm.noise, ntt_eq, add_eq,
        encode_eq]; simp [mulVec],
    ← nats_flatMap (g := fun f => (ByteEncode 12 f).toList) (f := fun i => Kem.encode (Kem.ntt (noise (g.drop 32) i))) fun i => by
      rw [sm.noise, ntt_eq, encode_eq]; simp]

theorem encrypt_eq (ek m r : List Nat) : Kem.On.encrypt h ek m r =
    let y := fun i => Kem.ntt (noise r i)
    cat (fun i => Kem.compress du (Kem.add (Kem.nttInv (dot (fun j => sample (ek.drop (384 * k) ++ [i, j])) y)) (noise r (k + i)))) ++
      Kem.compress dv (Kem.add (Kem.add (Kem.nttInv (dot (fun i => Kem.decode (ek.drop (384 * i))) y)) (noise r (2 * k))) (Kem.decompress 1 m)) := by
  have y (j : Fin k) : Kem.ntt (noise r j) = view (NTT (Kem.On.noise h 2 r j)) := by rw [sm.noise, ntt_eq]
  simp only [Kem.On.encrypt, bind, pure, fits.cat, fits.η, noises_eq, matrix_eq, toList_ByteEncode_vec, Vector.toList_map, List.flatMap_map]
  symm
  congr 1
  · refine nats_flatMap fun i => ?_
    rw [dot_eq fits (fun j => sm.sample _) y, nttInv_eq, sm.noise, add_eq, compress_eq]
    simp [transposeMulVec]
  · rw [dot_eq fits (fun j => decode_eq _) y, nttInv_eq, sm.noise, add_eq, decompress_eq 1, add_eq, compress_eq]
    simp [Fips203.dot, ByteDecode.vec, slice_fit]
end KemArrays
