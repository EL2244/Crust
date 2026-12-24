import Witness.Claims.Hash
import Witness.Kem.Premises
import Proof.Kem.ExpectSound
/-! # Inputs for the contracts of ML-KEM -/
namespace PQ.Kem.Claims
open Spec Spec.Kem Fast
open Spec.Keccak (little)

abbrev zeros (n : Nat) : Bytes := List.replicate n 0
abbrev sets : List Params := [p512, p768, p1024]

/-- An encapsulation key that begins with `l` and goes on with zeros. -/
def ekWith (P : Params) (l : Bytes) : Bytes := l ++ zeros (ekSize P - l.length)
/-- A decapsulation key with the secret vector 0. -/
def dkWith (P : Params) (h z : Bytes) : Bytes := zeros (384 * P.k) ++ ekWith P [] ++ h ++ z
def ctWith (P : Params) (b : Byte) : Bytes := b :: zeros (ctSize P - 1)
def zWith (b : Byte) : Bytes := b :: zeros 31

theorem inputs : ∀ P ∈ sets, P.k ≤ 4 ∧ (∀ l ∈ [[], [1], [255, 255]], (ekWith P l).length = ekSize P ∧ seedOf P (ekWith P l) = zeros 32) ∧
    (∀ l ∈ [[], [1]], ∀ i < P.k, ∀ v ∈ Math.Dsa.digits 12 (little (piece (ekWith P l) 384 i)) 256, v < q) ∧
    (∃ i < P.k, ∃ v ∈ Math.Dsa.digits 12 (little (piece (ekWith P [255, 255]) 384 i)) 256, ¬v < q) ∧
    (∀ b ∈ [0, 1], (ctWith P b).length = ctSize P) ∧ 0 < ctSize P := by decide +kernel

theorem ek_ends {P} (h : P ∈ sets) {l} (hl : l ∈ [[], [1], [255, 255]]) : Ends P (seedOf P (ekWith P l)) :=
  ((inputs P h).2.1 l hl).2 ▸ zero_ends (inputs P h).1

theorem ek_valid {P} (h : P ∈ sets) {l} (hl : l ∈ [[], [1]]) : ekValid P (ekWith P l) = true :=
  (valid_iff ((inputs P h).2.1 l (by revert l; decide)).1).2 fun i hi => Math.Kem.byteDecode_eq .. ▸ (inputs P h).2.2.1 l hl i hi

theorem ek_invalid {P} (h : P ∈ sets) : ¬ekValid P (ekWith P [255, 255]) = true := fun v =>
  let ⟨i, hi, x, hx, n⟩ := (inputs P h).2.2.2.1
  n ((valid_iff ((inputs P h).2.1 _ (by decide)).1).1 v i hi x (Math.Kem.byteDecode_eq .. ▸ hx))

theorem length_H (s : Bytes) : (H s).length = 32 := by simp [H, sha3, take]

theorem dk_parts (P : Params) {h z : Bytes} (lh : h.length = 32) (lz : z.length = 32) :
    (dkWith P h z).length = dkSize P ∧ Spec.Kem.slice (dkWith P h z) 0 (384 * P.k) = zeros (384 * P.k) ∧ ekOf P (dkWith P h z) = ekWith P [] ∧
      hashOf P (dkWith P h z) = h ∧ Spec.Kem.slice (dkWith P h z) (768 * P.k + 64) (768 * P.k + 96) = z := by
  have e : (ekWith P []).length = 384 * P.k + 32 := by simp [ekWith, ekSize]
  unfold dkWith ekOf hashOf Spec.Kem.slice dkSize
  generalize ekWith P [] = ek at e
  have a : (zeros (384 * P.k)).length = 384 * P.k := List.length_replicate
  generalize zeros (384 * P.k) = s at a
  refine ⟨by simp; omega, by simp [← a], ?_, ?_, ?_⟩
  · rw [List.append_assoc (s ++ ek), List.take_left' (by simp; omega), List.drop_left' a]
  · rw [List.take_left' (by simp; omega), List.drop_left' (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega), List.drop_left' (by simp; omega)]

theorem dk_ends {P} (hP : P ∈ sets) {h z : Bytes} (lh : h.length = 32) (lz : z.length = 32) : Ends P (seedOf P (ekOf P (dkWith P h z))) :=
  (dk_parts P lh lz).2.2.1 ▸ ek_ends hP (by decide)

theorem dk_valid (P : Params) {z : Bytes} (lz : z.length = 32) : dkValid P (dkWith P (H (ekWith P [])) z) = true := by
  have := dk_parts P (length_H (ekWith P [])) lz
  simp [dkValid, this.1, this.2.2.1, this.2.2.2.1, dkSize]

/-- Hashes that differ, and seeds from which the matrix can be sampled. -/
noncomputable def differ (P : Params) : Bool :=
  hashed 136 6 (ekWith P []) 32 fun a => hashed 136 6 (ekWith P [1]) 32 fun b => a != zeros 32 &&
    hashed 72 6 (zeros 32 ++ a) 64 fun a => hashed 72 6 (zeros 32 ++ b) 64 fun b => a.take 32 != b.take 32
noncomputable def reject (P : Params) : Bool := [0, 1].all fun c =>
  hashed 136 31 (zWith 0 ++ ctWith P c) 32 fun a => hashed 136 31 (zWith 1 ++ ctWith P c) 32 fun b => a != b
noncomputable def sampled (P : Params) : Bool :=
  hashed 72 6 (zeros 32 ++ [BitVec.ofNat 8 P.k]) 64 fun a => (List.range P.k).all fun i => (List.range P.k).all fun j =>
    hashed 168 31 (a.take 32 ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i]) (168 * 4) fun l => Nat.ble 256 ((Sample.kemSample false).accepted l).length

set_option maxRecDepth 100000 in
theorem hashes : ∀ P ∈ sets, differ P = true ∧ reject P = true ∧ sampled P = true := by decide +kernel

theorem dk_invalid {P} (h : P ∈ sets) : ¬dkValid P (dkWith P (zeros 32) (zeros 32)) = true := fun v => by
  have := dk_parts P (h := zeros 32) (z := zeros 32) rfl rfl
  have d := (hashes P h).1
  simp only [differ, hashed_eq, Nat.reduceLT, Bool.and_eq_true, bne_iff_ne] at d
  simp only [dkValid, this.2.2.1, this.2.2.2.1, Bool.and_eq_true, decide_eq_true_eq] at v
  exact d.1 v.2

theorem seed_ends {P} (h : P ∈ sets) : Ends P (seeds P ((zeros 64).take 32)).1 := by
  have d := (hashes P h).2.2
  simp only [sampled, hashed_eq, Nat.reduceLT, List.all_eq_true, List.mem_range, Nat.ble_eq] at d
  refine ⟨fun i j => (Math.Kem.accepted (shake128 (_ ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i])) (2 * (56 * 4))).take 256,
    fun i hi j hj => Math.Kem.sample_of ?_⟩
  rw [← found_eq, List.length_map]
  exact d i hi j hj

/-- Two valid keys give different shared secrets. -/
theorem encaps_differ {P} (h : P ∈ sets) {K c} (a : Encaps P (ekWith P []) (zeros 32) K c) (b : Encaps P (ekWith P [1]) (zeros 32) K c) : False := by
  have d := (hashes P h).1
  simp only [differ, hashed_eq, Nat.reduceLT, Bool.and_eq_true, bne_iff_ne] at d
  obtain ⟨_, -, a⟩ := a
  obtain ⟨_, -, b⟩ := b
  exact d.2 ((congrArg Prod.fst a).symm.trans (congrArg Prod.fst b))

theorem encrypt_congr {P : Params} {ρ A A'} (a : Expands P.k ρ A) (b : Expands P.k ρ A') (ek m r) :
    pkeEncrypt P A ek m r = pkeEncrypt P A' ek m r := by
  have (y : Nat → Poly) (F : Nat → Poly → Poly) : ((List.range P.k).map fun i => F i (dot P.k (A · i) y)) =
      (List.range P.k).map fun i => F i (dot P.k (A' · i) y) := List.map_congr_left fun i hi => congrArg _ <| dot_congr fun j hj => by
    rw [Math.Kem.SampleLoop.unique (a j hj i (List.mem_range.1 hi)) (b j hj i (List.mem_range.1 hi))]
  simp only [pkeEncrypt]
  rw [this _ fun i f => add (nttInv f) (Spec.Kem.noise P.η₂ r (P.k + i))]

theorem multiply_zero (g g' : Poly) : multiplyNTTs (List.replicate 256 0) g = multiplyNTTs (List.replicate 256 0) g' := by
  have z (i : Nat) : (List.replicate 256 (0 : Zq))[i]! = 0 := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  simp only [multiplyNTTs, baseCaseMultiply, z, Fin.zero_mul]

theorem decrypt_same : ∀ P ∈ sets, pkeDecrypt P (zeros (384 * P.k)) (ctWith P 0) = pkeDecrypt P (zeros (384 * P.k)) (ctWith P 1) := fun P h => by
  have k : ∀ P ∈ sets, (∀ i < P.k, piece (zeros (384 * P.k)) 384 i = zeros 384) ∧
      Spec.Kem.slice (ctWith P 0) (32 * P.du * P.k) (32 * (P.du * P.k + P.dv)) =
        Spec.Kem.slice (ctWith P 1) (32 * P.du * P.k) (32 * (P.du * P.k + P.dv)) := by decide +kernel
  have z : byteDecode12 (zeros 384) = List.replicate 256 0 := by rw [byteDecode12, Math.Kem.byteDecode_eq]; decide +kernel
  have e (u u' : Nat → Poly) : dot P.k (fun i => byteDecode12 (piece (zeros (384 * P.k)) 384 i)) u =
      dot P.k (fun i => byteDecode12 (piece (zeros (384 * P.k)) 384 i)) u' := dot_congr fun i hi => by
    rw [(k P h).1 i hi, z]; exact multiply_zero ..
  simp only [pkeDecrypt, (k P h).2]
  rw [e]

/-- Two valid keys that differ in z give different results for one of two ciphertexts. -/
theorem decaps_differ {P} (h : P ∈ sets) (a : ∀ c ∈ [0, 1], ∃ K, ∀ z ∈ [0, 1], Decaps P (dkWith P (H (ekWith P [])) (zWith z)) (ctWith P c) K) :
    False := by
  have d := (hashes P h).2.1
  simp only [reject, hashed_eq, Nat.reduceLT, List.all_eq_true, bne_iff_ne] at d
  have p (z) := dk_parts P (length_H (ekWith P [])) (show (zWith z).length = 32 from rfl)
  simp only [Decaps, decapsWith, (p _).2.1, (p _).2.2.1, (p _).2.2.2.1, (p _).2.2.2.2] at a
  obtain ⟨A, e⟩ := ek_ends h (l := []) (by decide)
  have same : ∀ c ∈ [0, 1], ctWith P c = pkeEncrypt P A (ekWith P []) (pkeDecrypt P (zeros (384 * P.k)) (ctWith P c))
      (G (pkeDecrypt P (zeros (384 * P.k)) (ctWith P c) ++ H (ekWith P []))).2 := fun c hc => Classical.byContradiction fun n => by
    obtain ⟨K, a⟩ := a c hc
    obtain ⟨_, e0, a0⟩ := a 0 (by decide)
    obtain ⟨_, e1, a1⟩ := a 1 (by decide)
    rw [encrypt_congr e0 e, ite_eq_left n] at a0
    rw [encrypt_congr e1 e, ite_eq_left n] at a1
    exact d c hc (a0.symm.trans a1)
  have s0 := same 0 (by decide)
  rw [decrypt_same P h, ← same 1 (by decide)] at s0
  exact absurd (List.cons.inj s0).1 (by decide)

end PQ.Kem.Claims
