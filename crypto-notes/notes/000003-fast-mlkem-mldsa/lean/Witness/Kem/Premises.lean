import Proof.Twin.KemApi
import Spec.Real
import Proof.Twin.Sponge
import Proof.Kem.Ready
import Proof.Routine.Extract
/-! # The preconditions of the functions are satisfiable -/
namespace PQ.Kem
open Spec Spec.Kem Spec.Keccak

/-- Evaluates the lanes of a state before it is passed on. -/
def force : Keccak.State → (Keccak.State → Bool) → Bool
  | [], k => k []
  | x :: r, k => Nat.rec (force r fun l => k (0 :: l)) (fun n _ => force r fun l => k (BitVec.ofNat 64 (n + 1) :: l)) x.toNat

theorem force_eq : ∀ (a : Keccak.State) (k), force a k = k a
  | [], _ => rfl
  | x :: r, k => by
    rw [force]
    cases e : x.toNat <;> simp only [Nat.rec_zero, force_eq r]
    · rw [BitVec.eq_of_toNat_eq (y := 0) e]
    · rw [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def turns : List Lane → Keccak.State → (Keccak.State → Bool) → Bool
  | [], a, k => k a
  | c :: r, a, k => force (theta a) fun a => force (rho a) fun a => force (iota c (chi (pi a))) fun a => turns r a k

theorem turns_eq : ∀ (l a k), turns l a k = k (l.foldl round a)
  | [], _, _ => rfl
  | _ :: r, _, _ => by simp only [turns, force_eq, turns_eq r]; rfl

/-- n more blocks bring the number of accepted candidates to 256. -/
def enough : Nat → Keccak.State → Nat → Bool
  | 0, _, c => Nat.ble 256 c
  | n + 1, a, c => turns roundConstants a fun b => enough n b (c + ((Sample.kemSample false).accepted (take (byte a) 168)).length)

theorem enough_ok (a : Keccak.State) : ∀ (n t : Nat), enough n (Nat.repeat permute t a) (found (squeeze 168 a) t).length = true →
    256 ≤ (found (squeeze 168 a) (t + n)).length
  | 0, _, h => Nat.le_of_ble_eq_true h
  | n + 1, t, h => by
    have e : take (fun i => squeeze 168 a (168 * t + i)) (168 * 1) = take (byte (Nat.repeat permute t a)) 168 :=
      List.map_congr_left fun i hi => by
        have := List.mem_range.1 hi
        simp only [squeeze]; congr 2 <;> omega
    rw [enough, turns_eq, ← Twin.permute_real, ← e, ← List.length_append, ← found_add] at h
    exact Nat.add_right_comm t 1 n ▸ enough_ok a n (t + 1) h

def first (ρ : Bytes) (i j : Nat) : Keccak.State :=
  List.zipWith (· ^^^ ·) zero (lanes (pad 168 0x1f (ρ ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i])))

def tries (k : Nat) (ρ : Bytes) : Bool :=
  (List.range k).all fun i => (List.range k).all fun j => turns roundConstants (first ρ i j) (enough 4 · 0)

theorem one_block (rate : Nat) {p : Bytes} (h : p.length = rate) (r : 0 < rate) :
    absorb rate p = roundConstants.foldl round (List.zipWith (· ^^^ ·) zero (lanes p)) := by
  rw [absorb, h, Nat.div_self r, List.range_one, List.foldl_cons, List.foldl_nil, Nat.mul_zero, List.drop_zero,
    List.take_of_length_le (Nat.le_of_eq h), absorbBlock, Twin.permute_real]

theorem ends_of {P : Params} {ρ : Bytes} (l : ρ.length = 32) (h : tries P.k ρ = true) : Ends P ρ := by
  simp only [tries, List.all_eq_true, List.mem_range, turns_eq] at h
  refine ⟨fun i j => (Math.Kem.accepted (shake128 (ρ ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i])) (2 * (56 * 4))).take 256,
    fun i hi j hj => Math.Kem.sample_of ?_⟩
  have p : (pad 168 0x1f (ρ ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i])).length = 168 := by simp [pad, l]
  have := h i hi j hj
  rw [first, ← one_block 168 p (by decide)] at this
  rw [← found_eq, List.length_map, shake128, sponge]
  generalize absorb 168 _ = a at *
  exact enough_ok a 4 0 (by simpa [found, take, Sample.Shape.accepted, Sample.Shape.verdicts, Nat.repeat] using this)

set_option maxRecDepth 100000
kernelize tries

theorem tried : tries 4 (List.replicate 32 0) = true := tries.k_eq ▸ (by kernel_rfl : tries.k 4 (List.replicate 32 0) = true)

theorem zero_ends {P : Params} (hk : P.k ≤ 4) : Ends P (List.replicate 32 0) := by
  have := tried
  refine ends_of rfl ?_
  simp only [tries, List.all_eq_true, List.mem_range] at this ⊢
  exact fun i hi j hj => this i (by omega) j (by omega)

/-- The all-zero key is valid, and sampling its matrix terminates. -/
theorem encaps_pre : ∀ P ∈ [p512, p768, p1024], let ek := List.replicate (ekSize P) 0
    (encaps P).pre [ek, List.replicate 32 0] ∧ ekValid P ek := fun P h => by
  have : ∀ P ∈ [p512, p768, p1024], P.k ≤ 4 ∧ seedOf P (List.replicate (ekSize P) 0) = List.replicate 32 0 ∧
    ∀ i < P.k, piece (List.replicate (ekSize P) 0) 384 i = List.replicate 384 0 := by decide +kernel
  refine ⟨show Ends P (seedOf P (List.replicate (ekSize P) 0)) from (this P h).2.1 ▸ zero_ends (this P h).1, (valid_iff List.length_replicate).2 fun i hi => ?_⟩
  rw [(this P h).2.2 i hi, Math.Kem.byteDecode_eq]; decide +kernel

theorem decaps_pre : ∀ P ∈ [p512, p768, p1024], (decaps P).pre [List.replicate (ctSize P) 0, List.replicate (dkSize P) 0] := fun P h => by
  have : ∀ P ∈ [p512, p768, p1024], P.k ≤ 4 ∧ seedOf P (ekOf P (List.replicate (dkSize P) 0)) = List.replicate 32 0 := by decide +kernel
  exact show Ends P (seedOf P (ekOf P (List.replicate (dkSize P) 0))) from (this P h).2 ▸ zero_ends (this P h).1

def seeded (P : Params) : Bool :=
  turns roundConstants (List.zipWith (· ^^^ ·) zero (lanes (pad 72 6 (List.replicate 32 0 ++ [BitVec.ofNat 8 P.k])))) fun a =>
    tries P.k (take (byte a) 32)

kernelize seeded

theorem keygen_pre : (keygen p512).pre [List.replicate 64 0] := by
  have : seeded p512 = true := seeded.k_eq ▸ (by kernel_rfl : seeded.k p512 = true)
  rw [seeded, turns_eq, ← one_block 72 (by decide) (by decide)] at this
  have e : (seeds p512 ((List.replicate 64 0).take 32)).1 =
      take (byte (absorb 72 (pad 72 6 (List.replicate 32 0 ++ [BitVec.ofNat 8 p512.k])))) 32 := by
    rw [← Top.take_state (by decide), ← List.drop_zero (l := Top.stateBytes _), first_block (rate := 72) (by decide) (by decide)]
    simp only [seeds, G, sha3, sponge, take, ← List.map_take]; rfl
  exact show Ends p512 _ from e ▸ ends_of (by simp [take]) this

end PQ.Kem
