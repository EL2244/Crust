import Sylvanite.Proof.Impl.HashInst
namespace Sylvanite.Claim
open Aeneas Aeneas.Std sylvanite_core Hash Fips202

/-- The hash layer of the code, sponge.rs over keccak.rs, computes the first 136 bytes of SHAKE256 as FIPS 202 defines it on
bit strings.
About: source. Model: standard. -/
theorem fips : (∃ H : Hashing shakeBlock, H.toHasher = @Hasher.sponge_rs Perm.keccak_rs) ∧
    ∀ m, Standards.bitsOfBytesLsb (bytes (List.ofFn (shakeBlock m))) =
      (Standards.Fips202.SHAKE256 (Standards.bitsOfBytesLsb m) 1088).toList :=
  ⟨shipped_shake, shakeBlock_bits⟩

end Sylvanite.Claim
