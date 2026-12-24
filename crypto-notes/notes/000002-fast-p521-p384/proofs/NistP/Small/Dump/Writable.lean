import NistP.Small.Dump.Images
/-! # The premises of Written.public, met at once -/
namespace NistP.Small.Dumps
open NistP.SmallBase

/-- STATUS: witness: the shape of each comb of each dump is writable. -/
theorem writable : ∀ D ∈ [avx2384, avx2521, ifma384, ifma521, ifma128384, ifma128521, mulx384, mulx521, Dumps.neon384, Dumps.neon521, portable384, portable521, Dumps.sve384, Dumps.sve521, words384],
    ∀ i < 4, Writable (D.consts.shape i) (i == 2) := by
  simp only [List.forall_mem_cons]
  exact ⟨avx2384_ok.writable, avx2521_ok.writable, ifma384_ok.writable, ifma521_ok.writable, ifma128384_ok.writable, ifma128521_ok.writable, mulx384_ok.writable, mulx521_ok.writable, neon384_ok.writable, neon521_ok.writable,
    portable384_ok.writable, portable521_ok.writable, sve384_ok.writable, sve521_ok.writable, words384_ok.writable, nofun⟩

/-- STATUS: witness: for the three shapes of public combs, the constants, the shape and the values that a writer shows meet the premises together. -/
theorem public_met : ((∃ R, avx2384.consts.Of P384 R) ∧ (∃ R, mulx384.consts.Of P384 R) ∧ ∃ R, avx2521.consts.Of P521 R) ∧ Writable (avx2384.consts.shape 0) false ∧ (∃ r, Written P384 avx2384.consts 0 P384.G r) ∧
    Writable (mulx384.consts.shape 0) false ∧ (∃ r, Written P384 mulx384.consts 0 P384.G r) ∧ Writable (avx2521.consts.shape 0) false ∧ ∃ r, Written P521 avx2521.consts 0 P521.G r :=
  ⟨⟨⟨_, avx2384_ok.of false⟩, ⟨_, mulx384_ok.of false⟩, _, avx2521_ok.of false⟩, avx2384_ok.writable 0 (by decide), ⟨_, written_of (by decide) entries_avx2384_pub⟩,
    mulx384_ok.writable 0 (by decide), ⟨_, written_of (by decide) entries_mulx384_pub⟩, avx2521_ok.writable 0 (by decide), _, written_of (by decide) entries_avx2521_pub⟩

end NistP.Small.Dumps
