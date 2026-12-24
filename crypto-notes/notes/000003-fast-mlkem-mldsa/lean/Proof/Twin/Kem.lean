import Proof.Twin.Sponge
import Forms.MlKem
import Proof.Math.KemLayers
import Proof.Math.KemSample

/-! # ML-KEM on lists is that of note 000014, for any round function; its arrays are read as lists -/
namespace PQ.Twin.Kem
open Standards Standards.Fips203 Agree Agree.MlKem
open PQ.Spec hiding Byte
open PQ.Math
set_option linter.unusedSectionVars false
variable [Perm]

/-! ## 4.1 -/

theorem H_eq (s : Bytes) : Kem.H s = (H s).toList := (sha3_eq s).1
theorem J_eq (s : Bytes) : Kem.J s = (J s).toList := shake256Take_eq s 32

theorem G_eq (c : Bytes) : Kem.G c = ((G c).1.toList, (G c).2.toList) := by
  have : sha3 64 c = (SHA3_512 c).toList := (sha3_eq c).2
  simp [Kem.G, G, this, toList_slice, List.take_of_length_le]

theorem PRF_eq (η : Nat) (s : 𝔹 32) (b : Nat) : Kem.PRF η s.toList b = (PRF η s (.ofNat 8 b)).toList := by
  have e (M d ℓ h) : (SHAKE256 M d (ℓ := ℓ) h).toList = shake256Take M ℓ := by
    subst h; exact (shake256Take_eq ..).symm
  rw [PRF, e, Kem.PRF]

theorem stream_eq (M : Bytes) : shake128 M = stream M := by
  funext i
  simpa [shake128Take, take, stream, SHAKE128] using List.getElem_of_eq (shake128Take_eq M (i + 1)) (i := i) (by simp [shake128Take, take])

/-! ## 4.2 -/

theorem bytesToBits_eq (B : Bytes) : Kem.bytesToBits B = (bitsOfBytesLsb B).map Bool.toNat := by
  have : ∀ c : BitVec 8, (List.range 8).map (fun j => c.toNat / 2 ^ j % 2) = (bitsLsb c).toList.map Bool.toNat := by
    decide +kernel
  simp [Kem.bytesToBits, bitsOfBytesLsb, this, List.map_flatMap]

theorem bit_eq {ℓ} (B : 𝔹 ℓ) (t : Nat) (h : t < 8 * ℓ) :
    (Kem.bytesToBits B.toList).toArray[t]! = (BytesToBits B)[t].toNat := by
  simp [bytesToBits_eq, ← BytesToBits_eq, h]

theorem bitsToBytes_eq (B : Bytes) : Kem.bitsToBytes ((bitsOfBytesLsb B).map Bool.toNat) = B := by
  have : ∀ c : BitVec 8, .ofNat 8 (Kem.ofBits (fun j => (c.getLsbD j).toNat) 8) = c := by decide +kernel
  refine List.ext_getElem (by simp [Kem.bitsToBytes]) fun i _ hi => ?_
  rw [← this B[i]]
  simp only [Kem.bitsToBytes, List.getElem_map, List.getElem_range, Kem.ofBits]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  simp [show 8 * i + j < 8 * B.length by omega, getElem_bitsOfBytesLsb, show (8 * i + j) / 8 = i by omega,
    show (8 * i + j) % 8 = j by omega, this]

theorem byteEncode_eq (d : Nat) {m} [Modulus d m] (F : Vector (Z m) 256) :
    Kem.byteEncode d (F.toList.map (·.val)) = (ByteEncode d F).toList := by
  rw [← bitsToBytes_eq (ByteEncode d F).toList, bits_ByteEncode]
  simp [Kem.byteEncode, List.map_flatMap, List.flatMap_map, Function.comp_def, Nat.toNat_testBit]

theorem byteDecode_eq (d : Nat) (B : 𝔹 (32 * d)) : Kem.byteDecode d B.toList = (Vector.ofFn (segment d B)).toList :=
  map_range_eq fun i hi => by
    rw [Vector.getElem_ofFn]; exact sum_eq fun j => congrArg (· * _) (bit_eq B _ (index_lt hi j.isLt))

theorem byteDecode12_eq (B : 𝔹 (32 * 12)) : Kem.byteDecode12 B.toList = (ByteDecode 12 B).toList := by
  rw [Kem.byteDecode12, byteDecode_eq, ← Vector.toList_map]
  refine congrArg _ (Vector.ext fun i _ => Fin.ext ?_)
  rw [val_ByteDecode, Vector.getElem_map, Vector.getElem_ofFn]; rfl

theorem compress_eq (d) [Modulus d (2 ^ d)] (f : Rq) :
    Kem.byteEncode d (f.toList.map (Kem.compress d)) = (ByteEncode d (f.map (Compress d))).toList := by
  rw [← byteEncode_eq, Vector.toList_map, List.map_map]
  exact congrArg _ (List.map_congr_left fun x _ => (val_Compress d x).symm)

theorem decompress_eq (d) [Modulus d (2 ^ d)] (B : 𝔹 (32 * d)) :
    (Kem.byteDecode d B.toList).map (Kem.decompress d) = ((ByteDecode d B).map (Decompress d)).toList := by
  rw [byteDecode_eq, ← Vector.toList_map]
  congr 1; ext i
  simp [val_Decompress, val_ByteDecode, Nat.mod_eq_of_lt (segment_lt ..), Kem.decompress, Kem.roundDiv]

theorem accepted_eq (M : Bytes) (t : Nat) : Kem.accepted (stream M) (2 * t) = accepted M t := by
  have one (d : Nat) : (if d < q then [Fin.ofNat q d] else []) = [d].filterMap accept := by
    by_cases h : d < q <;> simp [accept, h, List.filterMap_cons, Fin.ext_iff, Nat.mod_eq_of_lt]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ, Kem.accepted_succ, Kem.accepted_succ, ih, one, one, accepted, accepted, List.range_succ,
      List.flatMap_append, List.filterMap_append, List.append_assoc, ← List.filterMap_append]
    simp [candidates, Kem.candidate, show (2 * t + 1) / 2 = t by omega, show (2 * t + 1) % 2 = 1 by omega]

theorem loop_ends {s t a out} (h : Kem.SampleLoop s t a out) (e : a = (Kem.accepted s (2 * t)).take 256) :
    ∃ u, 256 ≤ (Kem.accepted s (2 * u)).length := by
  induction h with
  | @done t a h => exact ⟨t, by simp [e] at h; omega⟩
  | @turn t a _ h _ ih =>
    have : (Kem.accepted s (2 * t)).length < 256 := by simp [e] at h; omega
    exact ih (by rw [e, List.take_of_length_le (by omega), Kem.step_eq s t this])

/-- Algorithm 7: the relation on lists holds of what note 000014 returns, and of nothing if it does not end. -/
theorem SampleNTT_iff (B : 𝔹 34) (a : Kem.Poly) :
    Kem.SampleNTT B.toList a ↔ (SampleNTT B).map (·.toList) = some a := by
  rw [Kem.SampleNTT, stream_eq, Option.map_eq_some_iff]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := loop_ends h rfl
    obtain rfl := Kem.SampleLoop.unique h (Kem.sample_of hu)
    exact ⟨first 256 _ hu, (SampleNTT_eq_some ..).2 ⟨u, accepted_eq .. ▸ List.take_prefix ..⟩, rfl⟩
  · rintro ⟨â, h, rfl⟩
    obtain ⟨t, r, h⟩ := (SampleNTT_eq_some ..).1 h
    have := Kem.sample_of (s := stream B) (n := 2 * t) (by simp [accepted_eq, ← h])
    rwa [accepted_eq, ← h, List.take_left' (by simp)] at this

theorem samplePolyCBD_eq (η : Nat) (B : 𝔹 (64 * η)) : Kem.samplePolyCBD η B.toList = (SamplePolyCBD η B).toList :=
  map_range_eq fun i hi => by
    have := Nat.mul_le_mul_right η (show 2 * i ≤ 510 by omega)
    rw [SamplePolyCBD, Vector.getElem_ofFn]
    dsimp only
    have e (s) (h : s + η ≤ 8 * (64 * η)) := sum_eq (n := η) (f := fun j => (Kem.bytesToBits B.toList).toArray[s + j]!)
      fun j => bit_eq B (s + j) (by omega)
    rw [e _ (by omega), e _ (by omega)]
    ext; simp [Fin.val_sub, Kem.q]; omega

theorem noise_eq (η : Nat) (σ : 𝔹 32) (N : Nat) : Kem.noise η σ.toList N = (noise η σ N).toList := by
  rw [Kem.noise, PRF_eq, samplePolyCBD_eq, noise]

/-! ## 4.3 -/

theorem entry_eq' (f : Rq) (x : Nat) : f.toList[x]! = entry f x := by
  simp [entry, List.getElem!_eq_getElem?_getD]; rfl

theorem zeta_eq : ∀ i < 128, Kem.zeta i = zeta i := by decide +kernel
theorem γ_eq : ∀ i : Fin 128, Kem.γ i = gamma i := by decide +kernel

theorem ntt_eq (f : Rq) : Kem.ntt f.toList = (NTT f).toList := by
  rw [Kem.ntt_layers _ (by simp), NTT_eq]
  refine foldl_view (view := Vector.toList) (by decide +kernel) (fun f len hl => map_range_eq fun i hi => ?_) f
  simp only [forward, layer, Vector.getElem_ofFn, entry_eq', zeta_eq _ (hl i hi).1]

theorem nttInv_eq (f : Tq) : Kem.nttInv f.toList = (NTTinv f).toList := by
  rw [Kem.nttInv_layers _ (by simp), NTTinv_eq, show Kem.lens.reverse = [2, 4, 8, 16, 32, 64, 128] from rfl,
    foldl_view (view := Vector.toList) (g := backward) (by decide +kernel) (fun f len hl => map_range_eq fun i hi => by
      simp only [backward, layer, Vector.getElem_ofFn, entry_eq', zeta_eq _ (hl i hi).2]) f, ← Vector.toList_map]
  rfl

theorem multiplyNTTs_eq (f g : Tq) : Kem.multiplyNTTs f.toList g.toList = (f ×T g).toList := by
  refine flatMap_pairs _ _ fun i => ?_
  have := getElem_MultiplyNTTs f g i
  simp only [entry_eq', γ_eq, entry_eq _ _ (show 2 * i.val < 256 by omega), entry_eq _ _ (show 2 * i.val + 1 < 256 by omega)]
  rw [show Kem.baseCaseMultiply = BaseCaseMultiply from rfl, ← this]

theorem add_eq (f g : Rq) : Kem.add f.toList g.toList = (f + g).toList := Vector.toList_zipWith.symm
theorem sub_eq (f g : Rq) : Kem.sub f.toList g.toList = (f - g).toList := Vector.toList_zipWith.symm

theorem dot_eq {k} {f g : Nat → Kem.Poly} {u v : Fin k → Tq} (hf : ∀ j : Fin k, f j = (u j).toList)
    (hg : ∀ j : Fin k, g j = (v j).toList) : Kem.dot k f g = (sum k fun j => u j ×T v j).toList := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sum_last, ← add_eq, ← ih (fun j => hf j.castSucc) fun j => hg j.castSucc, ← multiplyNTTs_eq, ← hf, ← hg,
      Kem.dot, List.range_succ, List.foldl_append]
    rfl

/-! ## 5 to 8 -/

attribute [local irreducible] G H J NTT NTTinv MultiplyNTTs noise expand ByteEncode ByteDecode
variable [P : ParameterSet]

abbrev params (P : ParameterSet) : Kem.Params := ⟨P.k, P.η₁, P.η₂, P.du, P.dv⟩

theorem params_eq : params ML_KEM_512 = Kem.p512 ∧ params ML_KEM_768 = Kem.p768 ∧ params ML_KEM_1024 = Kem.p1024 :=
  ⟨rfl, rfl, rfl⟩

/-- The matrix `A` on lists has the entries of `Â`. -/
def Same (A : Kem.Matrix) (Â : Vector (Vector Tq k) k) : Prop := ∀ i j : Fin k, A i j = Â[i][j].toList

theorem expands_iff (ρ : 𝔹 32) (A : Kem.Matrix) : Kem.Expands k ρ.toList A ↔ ∃ Â, expand ρ = some Â ∧ Same A Â := by
  have e (i j : Nat) := SampleNTT_iff (ρ ++ #v[BitVec.ofNat 8 j, BitVec.ofNat 8 i]) (A i j)
  simp only [Vector.toList_append, Option.map_eq_some_iff] at e
  simp only [expand_eq_some]
  refine ⟨fun h => ?_, fun ⟨Â, h, s⟩ i hi j hj => (e i j).2 ⟨_, h ⟨i, hi⟩ ⟨j, hj⟩, (s ⟨i, hi⟩ ⟨j, hj⟩).symm⟩⟩
  have h (i j : Fin k) := Classical.choose_spec ((e i j).1 (h i i.isLt j j.isLt))
  exact ⟨.ofFn fun i => .ofFn fun j => _, fun i j => by simpa using (h i j).1, fun i j => by simpa using (h i j).2.symm⟩

/-- A relation on lists, against a function of note 000014 that samples the matrix first. -/
theorem exists_iff {α β} (ρ : 𝔹 32) {f : Kem.Matrix → β} {g : Vector (Vector Tq k) k → α} {view : α → β}
    (h : ∀ A Â, Same A Â → f A = view (g Â)) (y : β) :
    (∃ A, Kem.Expands k ρ.toList A ∧ y = f A) ↔ ((expand ρ).map g).map view = some y := by
  simp only [expands_iff, Option.map_map, Option.map_eq_some_iff, Function.comp]
  refine ⟨fun ⟨A, ⟨Â, e, s⟩, hy⟩ => ⟨Â, e, by rw [hy, h A Â s]⟩, fun ⟨Â, e, hy⟩ => ?_⟩
  have s : Same (fun i j => if h : i < k ∧ j < k then Â[i][j].toList else []) Â := fun i j => by simp
  exact ⟨_, ⟨Â, e, s⟩, by rw [← hy, h _ Â s]⟩

omit P in
theorem at_map {k} {f : Nat → Kem.Poly} (j : Fin k) : ((List.range k).map f)[j.val]! = f j := by simp

omit P in
theorem piece_eq {k ℓ n} (B : 𝔹 ℓ) (h : 0 + n * k = n * k ∧ n * k ≤ ℓ) (j : Fin k) : Kem.piece B.toList n j =
    (slice (slice B 0 (n * k) h) (n * j) (n * (j + 1)) ⟨rfl, Nat.mul_le_mul_left _ j.isLt⟩).toList := by
  have := Nat.mul_le_mul_left n j.isLt
  simp only [toList_slice, List.drop_zero, List.take_take, Nat.min_eq_left this]; rfl

theorem pkeKeyGen_iff (d : 𝔹 32) {β} {f : Bytes × Bytes → β} {view} (h : ∀ r, f (r.1.toList, r.2.toList) = view r) (y) :
    (∃ A, Kem.Expands k (Kem.seeds (params P) d.toList).1 A ∧ y = f (Kem.pkeKeyGen (params P) A d.toList)) ↔
      (K_PKE.KeyGen d).map view = some y := by
  rw [KeyGen_eq, Kem.seeds, G_eq]
  refine exists_iff _ (fun A Â s => ?_) y
  rw [← h]
  simp only [Kem.pkeKeyGen, Kem.seeds, G_eq, params, noise_eq, ntt_eq, Vector.toList_append, toList_ByteEncode_vec,
    List.flatMap_map]
  refine congrArg f (congr (congrArg _ (congr (congrArg _ (flatMap_eq fun i => ?_)) rfl)) ?_)
  · rw [dot_eq (s i) at_map, at_map, add_eq, Kem.byteEncode12, byteEncode_eq]; simp [mulVec]
  · exact flatMap_eq fun i => by rw [Kem.byteEncode12, byteEncode_eq]; simp

theorem pkeEncrypt_iff (ek : 𝔹 (384 * k + 32)) (m r : 𝔹 32) {β} {f : Bytes → β} {view}
    (h : ∀ c, f c.toList = view c) (y) :
    (∃ A, Kem.Expands k (Kem.seedOf (params P) ek.toList) A ∧
      y = f (Kem.pkeEncrypt (params P) A ek.toList m.toList r.toList)) ↔ (K_PKE.Encrypt ek m r).map view = some y := by
  rw [Encrypt_eq, show Kem.seedOf (params P) ek.toList = _ from (toList_slice ek _ _ 32 (by simp)).symm]
  refine exists_iff _ (fun A Â s => ?_) y
  rw [← h]
  simp only [Kem.pkeEncrypt, params, noise_eq, ntt_eq, Vector.toList_append, Vector.toList_cast,
    toList_ByteEncode_vec, Vector.toList_map, List.flatMap_map]
  refine congrArg f (congr (congrArg _ ?_) ?_)
  · refine flatMap_eq fun i => ?_
    rw [dot_eq (s · i) at_map, nttInv_eq, add_eq, compress_eq]; simp [transposeMulVec]
  · rw [dot_eq (fun j => by rw [piece_eq ek (by simp) j]; exact byteDecode12_eq _) at_map, nttInv_eq, add_eq,
      decompress_eq 1 m, add_eq, compress_eq]
    simp [dot, ByteDecode.vec]

theorem pkeDecrypt_eq (dk : 𝔹 (384 * k)) (c : 𝔹 (32 * (du * k + dv))) :
    Kem.pkeDecrypt (params P) dk.toList c.toList = (K_PKE.Decrypt dk c).toList := by
  have e (h) : slice dk 0 (384 * k) h = dk := by ext1; simp
  simp only [Kem.pkeDecrypt, K_PKE.Decrypt, params]
  rw [show Kem.slice c.toList _ _ = _ from (toList_slice c _ _ (32 * dv) (by bound)).symm, decompress_eq,
    dot_eq (fun j => by rw [piece_eq dk (by simp) j, e]; exact byteDecode12_eq _)
      (fun j => by rw [piece_eq c (by bound) j, decompress_eq, ntt_eq]), nttInv_eq, sub_eq, compress_eq]
  simp [dot, ByteDecode.vec]

/-- Algorithm 16, for seeds of 32 bytes. -/
theorem KeyGen_iff (d z : 𝔹 32) (ek dk : Bytes) : Kem.KeyGen (params P) d.toList z.toList ek dk ↔
    (ML_KEM.KeyGen_internal d z).map (fun r => (r.1.toList, r.2.toList)) = some (ek, dk) := by
  simp only [ML_KEM.KeyGen_internal, bind_pure_comp, Option.map_eq_map, Option.map_map]
  exact pkeKeyGen_iff d (f := fun r => (r.1, r.2 ++ r.1 ++ Kem.H r.1 ++ z.toList))
    (fun r => by simp only [Function.comp, H_eq, Vector.toList_cast, Vector.toList_append]) _

/-- Algorithm 17, for a key and a message of the lengths in the text. -/
theorem Encaps_iff (ek : 𝔹 (384 * k + 32)) (m : 𝔹 32) (K c : Bytes) : Kem.Encaps (params P) ek.toList m.toList K c ↔
    (ML_KEM.Encaps_internal ek m).map (fun r => (r.1.toList, r.2.toList)) = some (K, c) := by
  simp only [ML_KEM.Encaps_internal, bind_pure_comp, Option.map_eq_map, Option.map_map, Kem.Encaps, Kem.encapsWith,
    H_eq, G_eq]
  exact pkeEncrypt_iff ek m _ (f := fun c => (_, c)) (fun _ => rfl) _

/-- Algorithm 18, for a key and a ciphertext of the lengths in the text. -/
theorem Decaps_iff (dk : 𝔹 (768 * k + 96)) (c : 𝔹 (32 * (du * k + dv))) (K : Bytes) :
    Kem.Decaps (params P) dk.toList c.toList K ↔ (ML_KEM.Decaps_internal dk c).map (·.toList) = some K := by
  have e (a b s h) : Kem.slice dk.toList a b = (slice dk a b (s := s) h).toList := (toList_slice ..).symm
  simp only [ML_KEM.Decaps_internal, Kem.Decaps, Kem.decapsWith, Kem.ekOf, Kem.hashOf, show (params P).k = k from rfl,
    e 0 (384 * k) (384 * k) (by omega), e (384 * k) (768 * k + 32) (384 * k + 32) (by omega),
    e (768 * k + 32) (768 * k + 64) 32 (by omega), e (768 * k + 64) (768 * k + 96) 32 (by omega), pkeDecrypt_eq, G_eq, J_eq, ← apply_ite pure, bind_pure_comp, Option.map_eq_map,
    Option.map_map]
  exact pkeEncrypt_iff _ _ _ (f := fun c' => if c.toList ≠ c' then _ else _)
    (fun c' => by simp only [Function.comp, ne_eq, Vector.toList_inj]; split <;> rfl) _

/-- 7.2 and 7.3, for all strings. -/
theorem ekValid_eq (ek : Bytes) : Kem.ekValid (params P) ek = (EncapsulationKeyCheck ek).isSome := by
  by_cases h : ek.length = 384 * k + 32
  · obtain ⟨ek, rfl⟩ : ∃ v : 𝔹 (384 * k + 32), ek = v.toList := ⟨⟨ek.toArray, h⟩, rfl⟩
    have : first (384 * k + 32) ek.toList (by simp) = ek := by ext1; simp
    have e : ((List.range k).flatMap fun i => Kem.byteEncode12 (Kem.byteDecode12 (Kem.piece ek.toList 384 i))) =
        (ByteEncode.vec 12 (ByteDecode.vec 12 (k := k) (slice ek 0 (384 * k)))).toList := by
      rw [toList_ByteEncode_vec]
      refine flatMap_eq fun j => ?_
      rw [piece_eq ek (by simp) j, byteDecode12_eq, Kem.byteEncode12, byteEncode_eq]; simp [ByteDecode.vec]
    simp only [Kem.ekValid, EncapsulationKeyCheck, params, e, this,
      show Kem.slice ek.toList 0 (384 * k) = _ from (toList_slice ek _ _ (32 * 12 * k) (by simp)).symm, Vector.toList_inj]
    simp; split <;> simp_all
  · simp [Kem.ekValid, EncapsulationKeyCheck, params, h]

theorem dkValid_eq (dk : Bytes) : Kem.dkValid (params P) dk = (DecapsulationKeyCheck dk).isSome := by
  by_cases h : dk.length = 768 * k + 96
  · simp only [Kem.dkValid, DecapsulationKeyCheck, params, H_eq, Kem.ekOf, Kem.hashOf, Kem.slice, ne_eq, ← Vector.toList_inj,
      toList_slice, toList_first, List.take_of_length_le (Nat.le_of_eq h)]
    simp [h]; split <;> simp_all
  · simp [Kem.dkValid, DecapsulationKeyCheck, params, h]

theorem cValid_eq (c : Bytes) : Kem.cValid (params P) c = (CiphertextCheck c).isSome := by
  by_cases h : c.length = 32 * (du * k + dv) <;> simp [Kem.cValid, CiphertextCheck, params, h]

end PQ.Twin.Kem
