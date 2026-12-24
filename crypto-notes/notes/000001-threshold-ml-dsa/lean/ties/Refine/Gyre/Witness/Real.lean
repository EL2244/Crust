import Refine.Gyre.Witness.Keys
/-! # A key of ML-DSA-65 from KeyGen, as a check for the kernel -/
namespace Refine.Gyre.Witness
open Fips204 Fips204.Witness Fips204.Twin
set_option maxRecDepth 100000

/-- KeyGen ends on the seed 0, the first byte of `t₁` is not zero, and SampleInBall ends on the commitment hash of that key, the
empty message and zero high bits. -/
noncomputable def realCheck : Bool := now zetasN fun Z => keyT ml65 Z (seed 0) fun _ pk _ => !Nat.beq (pk.getD 32 0).val 0 &&
  hash pk 64 fun tr => hash (tr ++ [0, 0]) 64 fun mu => hash (mu ++ .replicate 768 0) 48 fun ct => ball ml65 Z ct fun _ => true
theorem real_check : realCheck = true := by decide +kernel
theorem real_facts : ∃ pk sk, keyGenInternal ml65 real bnd (seed 0) = some (pk, sk) ∧ pk.getD 32 0 ≠ 0 ∧
    (sampleInBall ml65 real bnd (real.h (real.h (real.h pk 64 ++ [0, 0]) 64 ++ .replicate 768 0) 48)).isSome := by
  have h := real_check
  rw [realCheck, now_eq] at h
  obtain ⟨_, pk, sk, e, -, h⟩ := key_spec (.inr (.inl rfl)) h
  rw [Bool.and_eq_true, hash_eq, hash_eq, hash_eq] at h
  obtain ⟨c, -, e', -⟩ := ball_spec h.2
  exact ⟨pk, sk, e, fun z => by have := h.1; rw [z] at this; exact absurd this (by decide), by rw [e']; rfl⟩
end Refine.Gyre.Witness
