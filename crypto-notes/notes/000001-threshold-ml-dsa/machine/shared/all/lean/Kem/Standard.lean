import Kem.Agree
import Forms.MlKem
import Standards.Fips203.Kernel
/-! ML-KEM of the games is ML-KEM of FIPS 203 wherever each run of SampleNTT ends within its 840 bytes (`Full`). -/
namespace Threshold.Kem
open Standards Standards.Fips203 OnLists KemArrays
open Agree.MlKem (map_range_eq)

/-- For each entry of the matrix on ρ, the 840 bytes of SampleNTT hold 256 values below q. -/
def Full [ParameterSet] [Fips202.Functions] (ρ : 𝔹 32) : Prop :=
  ∀ i < k, ∀ j < k, 256 ≤ ((On.candidates (sha3.shake128 (nats ρ.toList ++ [j, i]) 840)).filter (· < Fips203.q)).length

theorem nats_take (X : Standards.Bytes) (n) : (nats X).take n = nats (X.take n) := List.map_take.symm
theorem nats_drop (X : Standards.Bytes) (n) : (nats X).drop n = nats (X.drop n) := List.map_drop.symm
theorem nats_byte {b : Nat} (h : b < 256) : [b] = nats [BitVec.ofNat 8 b] := by simp [nats, Nat.mod_eq_of_lt h]

section
variable [F : Fips202.Functions]
theorem candidates_stream (M : Standards.Bytes) (n : Nat) :
    On.candidates (sha3.shake128 (nats M) (3 * n)) = (List.range n).flatMap (candidates M) := by
  have p (X : Standards.Bytes) : On.candidates (nats X) = Kernel.pairs X := by
    fun_induction Kernel.pairs X with
    | case1 a b c r ih => exact congrArg (_ :: _ :: ·) ih
    | case2 t n => rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> first | rfl | exact (n _ _ _ _ rfl).elim
  have e : sha3.shake128 (nats M) (3 * n) = nats ((List.range (3 * n)).map (stream M)) := by
    rw [map_range_eq (v := (SHAKE128 M (8 * (3 * n)) : 𝔹 (3 * n))) fun i hi => (getElem_SHAKE128 _ _ _ _ i hi).symm]
    simp only [sha3, bytes_nats]
  rw [e, p, Kernel.pairs_eq]; rfl
attribute [local irreducible] accepted
theorem sampleNTT_std (B : 𝔹 34) (h : 256 ≤ ((On.candidates (sha3.shake128 (nats B.toList) 840)).filter (· < Fips203.q)).length) : SampleNTT B = some (On.sampleNTT sha3 (nats B.toList)) := by
  have e (l : List Nat) : l.filter (· < Fips203.q) = (l.filterMap accept).map (·.val) := by
    induction l with
    | nil => rfl
    | cons d l ih => by_cases h : d < 3329 <;> simp [accept, h, List.filterMap_cons] <;> exact ih
  rw [candidates_stream _ 280, e, ← accepted.eq_1, List.length_map] at h
  rw [(SampleNTT_eq_some B (first 256 _ h)).2 ⟨280, toList_first .. ▸ List.take_prefix ..⟩]
  simp only [On.sampleNTT, bind, pure]
  rw [candidates_stream _ 280, e, ← accepted.eq_1]
  generalize accepted B.toList 280 = l at h
  refine congrArg some (Vector.ext fun j hj => Fin.ext ?_)
  have : j < l.length := Nat.lt_of_lt_of_le hj h
  have := l[j].isLt
  simp [*, val_mod]; simp only [Fips203.q] at *; omega
theorem noise_std (η) (σ : 𝔹 32) {N : Nat} (h : N < 256) : On.noise sha3 η (nats σ.toList) N = Fips203.noise η σ N := by
  simp only [On.noise, bind, pure, sha3, nats_byte h, ← nats_append, bytes_nats, fit_nats, Fips203.noise, Fips203.PRF, Nat.mul_assoc]
theorem G_std (c : Standards.Bytes) : (sha3.G (nats c)).take 32 = nats (Fips203.G c).1.toList ∧ (sha3.G (nats c)).drop 32 = nats (Fips203.G c).2.toList := by
  simp [sha3, Fips203.G, bytes_nats, toList_slice, List.take_of_length_le, nats_take, nats_drop]
theorem H_std (c : Standards.Bytes) : sha3.H (nats c) = nats (Fips203.H c).toList := by simp only [sha3, bytes_nats]; rfl
theorem J_std (c : Standards.Bytes) : sha3.shake256 (nats c) 32 = nats (Fips203.J c).toList := by simp only [sha3, bytes_nats]; rfl
omit F in
theorem fit_slice {N s : Nat} (B : 𝔹 N) (h) : fit s (nats B.toList) = slice B 0 s h := by
  rw [← fit_nats B, slice_fit, fit_nats]; rfl
omit F in
theorem cut {N} (B : 𝔹 N) (a b s h) : (B.toList.drop a).take s = (slice B a b (s := s) h).toList := by
  rw [toList_slice, List.take_drop, h.1]
omit F in
theorem tail {N} (B : 𝔹 N) (a s h) : B.toList.drop a = (slice B a N (s := s) h).toList := by
  rw [toList_slice, List.take_of_length_le (by simp)]

attribute [local irreducible] On.sampleNTT On.noise
variable [P : ParameterSet]
theorem expand_std {ρ : 𝔹 32} (h : Full ρ) : expand ρ = some (On.matrix sha3 (nats ρ.toList)) := by
  have : k ≤ 4 := by have := P.range; grind
  refine (expand_eq_some ..).2 fun i j => ?_
  have e : nats (ρ ++ #v[BitVec.ofNat 8 j, BitVec.ofNat 8 i]).toList = nats ρ.toList ++ [j.val, i.val] := by
    rw [Vector.toList_append]
    simp [nats, Nat.mod_eq_of_lt (show i.val < 256 by omega), Nat.mod_eq_of_lt (show j.val < 256 by omega)]
  rw [sampleNTT_std _ (e ▸ h i i.isLt j j.isLt), matrix_eq, e]
  simp
theorem noises_std (η) (σ : 𝔹 32) {N : Nat} (h : N ≤ k) : On.noises sha3 η (nats σ.toList) N = Vector.ofFn fun i : Fin k => Fips203.noise η σ (N + i) := by
  have : k ≤ 4 := by have := P.range; grind
  rw [noises_eq]; exact congrArg _ (funext fun i => noise_std _ _ (by omega))

attribute [local irreducible] Fips203.G Fips203.H Fips203.J NTT NTTinv Fips203.noise expand ByteEncode ByteDecode K_PKE.Decrypt On.matrix On.noises Full sha3
/-! For each parameter set, and for any functions in the place of those of FIPS 202. -/
theorem On.keyGen_std (d z : 𝔹 32) (h : Full (Fips203.G (d.toList ++ [BitVec.ofNat 8 k])).1) :
    (ML_KEM.KeyGen_internal d z).map (fun r => (nats r.1.toList, nats r.2.toList)) = some (On.keyGen sha3 (nats (d.toList ++ z.toList))) := by
  have hk : k ≤ 4 := by have := P.range; grind
  simp only [ML_KEM.KeyGen_internal, KeyGen_eq, expand_std h, On.keyGen, bind, pure, nats_take, nats_drop, List.take_left' (Vector.length_toList ..),
    List.drop_left' (Vector.length_toList ..), nats_byte (b := k) (by omega), ← nats_append, G_std, noises_std _ _ (Nat.zero_le _),
    noises_std _ _ (Nat.le_refl _), Vector.map_ofFn, Function.comp_def, Nat.zero_add, H_std]
  simp only [Option.map_some, Option.bind_some, Vector.toList_cast, Vector.toList_append]
theorem On.encrypt_std (ek : 𝔹 (384 * k + 32)) (m r : 𝔹 32) (h : Full (slice ek (384 * k) (384 * k + 32))) :
    (K_PKE.Encrypt ek m r).map (nats ·.toList) = some (On.encrypt sha3 (nats ek.toList) (nats m.toList) (nats r.toList)) := by
  have hk : k ≤ 4 := by have := P.range; grind
  simp only [Encrypt_eq, expand_std h, On.encrypt, bind, pure, nats_drop, tail ek (384 * k) 32 (by omega), noises_std _ _ (Nat.zero_le _),
    noises_std _ _ (Nat.le_refl _), noise_std _ _ (show 2 * k < 256 by omega), Vector.map_ofFn, Function.comp_def, Nat.zero_add, fit_nats,
    fit_slice ek (s := 32 * 12 * k) (by omega), Option.map_some, Vector.toList_cast, Vector.toList_append, nats_append]
attribute [local irreducible] K_PKE.Encrypt On.encrypt
theorem On.encaps_std (ek : 𝔹 (384 * k + 32)) (m : 𝔹 32) (h : Full (slice ek (384 * k) (384 * k + 32))) :
    (ML_KEM.Encaps_internal ek m).map (fun r => (nats r.1.toList, nats r.2.toList)) = some (On.encaps sha3 (nats ek.toList) (nats m.toList)) := by
  obtain ⟨c, e, hc⟩ := Option.map_eq_some_iff.1 (On.encrypt_std ek m (Fips203.G (m.toList ++ (Fips203.H ek.toList).toList)).2 h)
  simp only [ML_KEM.Encaps_internal, On.encaps, bind, pure, H_std, ← nats_append, G_std, ← hc]
  simp [e]
theorem On.decaps_std (dk : 𝔹 (768 * k + 96)) (c : 𝔹 (32 * (du * k + dv)))
    (h : Full (slice (slice dk (384 * k) (768 * k + 32) : 𝔹 (384 * k + 32)) (384 * k) (384 * k + 32))) :
    (ML_KEM.Decaps_internal dk c).map (nats ·.toList) = some (On.decaps sha3 (nats dk.toList) (nats c.toList)) := by
  simp only [ML_KEM.Decaps_internal, On.decaps, On.decrypt, bind, pure, fit_nats, fit_slice dk (s := 384 * k) (by omega), nats_drop, nats_take,
    ← nats_append, G_std, J_std, cut dk (384 * k) (768 * k + 32) (384 * k + 32) (by omega), cut dk (768 * k + 32) (768 * k + 64) 32 (by omega),
    tail dk (768 * k + 64) 32 (by omega)]
  generalize K_PKE.Decrypt _ c = m
  generalize Fips203.G _ = g
  obtain ⟨c', e, hc⟩ := Option.map_eq_some_iff.1 (On.encrypt_std _ m g.2 h)
  simp only [e, ← hc, nats_inj, Vector.toList_inj]
  by_cases h : c = c' <;> simp [h, @eq_comm _ c']
end

attribute [local instance] kem
theorem keyGen_standard (d z : 𝔹 32) (h : Full (Fips203.G (d.toList ++ [BitVec.ofNat 8 k])).1) :
    (ML_KEM.KeyGen_internal d z).map (fun r => (nats r.1.toList, nats r.2.toList)) = some (keyGen (nats (d.toList ++ z.toList))) :=
  On.keyGen_std d z h
theorem encaps_standard (ek : 𝔹 (384 * k + 32)) (m : 𝔹 32) (h : Full (slice ek (384 * k) (384 * k + 32))) :
    (ML_KEM.Encaps_internal ek m).map (fun r => (nats r.1.toList, nats r.2.toList)) = some (encaps (nats ek.toList) (nats m.toList)) :=
  On.encaps_std ek m h
/-- The seed of the matrix is the end of the encapsulation key in dk. -/
theorem decaps_standard (dk : 𝔹 (768 * k + 96)) (c : 𝔹 (32 * (du * k + dv)))
    (h : Full (slice (slice dk (384 * k) (768 * k + 32) : 𝔹 (384 * k + 32)) (384 * k) (384 * k + 32))) :
    (ML_KEM.Decaps_internal dk c).map (nats ·.toList) = some (decaps (nats dk.toList) (nats c.toList)) :=
  On.decaps_std dk c h
end Threshold.Kem
