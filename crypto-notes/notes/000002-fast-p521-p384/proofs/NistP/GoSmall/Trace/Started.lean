import NistP.GoSmall.Trace.Link.Start
import NistP.GoSmall.Trace.Files.P384Six.SecretComb
import NistP.GoSmall.Trace.Files.P384Six.PublicComb
import NistP.GoSmall.Trace.Files.P384Words.SecretComb
import NistP.GoSmall.Trace.Files.P384Words.PublicComb
import NistP.GoSmall.Trace.Files.P384Narrow.SecretComb
import NistP.GoSmall.Trace.Files.P384Narrow.PublicComb
import NistP.GoSmall.Trace.Files.P384Pairs.SecretComb
import NistP.GoSmall.Trace.Files.P384Pairs.PublicComb
import NistP.GoSmall.Trace.Files.P384Trios.SecretComb
import NistP.GoSmall.Trace.Files.P384Trios.PublicComb
import NistP.GoSmall.Trace.Files.P384Wide.SecretComb
import NistP.GoSmall.Trace.Files.P384Wide.PublicComb
import NistP.GoSmall.Trace.Files.P521Narrow.SecretComb
import NistP.GoSmall.Trace.Files.P521Narrow.PublicComb
import NistP.GoSmall.Trace.Files.P521Pairs.SecretComb
import NistP.GoSmall.Trace.Files.P521Pairs.PublicComb
import NistP.GoSmall.Trace.Files.P521Trios.SecretComb
import NistP.GoSmall.Trace.Files.P521Trios.PublicComb
import NistP.GoSmall.Trace.Files.P521Wide.SecretComb
import NistP.GoSmall.Trace.Files.P521Wide.PublicComb
import NistP.GoSmall.Trace.Files.P521Words.SecretComb
import NistP.GoSmall.Trace.Files.P521Words.PublicComb
/-! # The premises on the tables of G can be met in each form -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 600
namespace NistP.GoSmall.Trace
open Link

/-- Both combs of G, for secret and for public scalars, lie in a memory of words whose workspaces are zero. -/
def Started {C : Curve} {F : Forms} (h : Pair C F) (lanes : Bool) (secret «public» : Use) : Prop :=
  ∀ e ∈ [(secret, 1), («public», 0)], ∃ (ι : ℕ → List ℕ) (s : St (impl h lanes)), HasBase C e.1 ι e.2 ∧ (∀ k, s.mem k = (impl h lanes).zero) ∧ s.Kept e.1.both ∧ ∀ k ∈ e.1.base, is F C.p lanes (s.env k) (ι k)

theorem short (C : Curve) (h : C.bytes ≤ 66) : (C.encodeU C.G).length < 2 ^ 63 := by
  rw [Curve.encodeU_of_isAff C.G_isAff]; simp; omega

/-- STATUS: P-384, arm64, Apple: the premises on the tables of G can be met. -/
theorem P384Six.started : Started P384Six.pair false P384Six.secretUse P384Six.publicUse := by
  have w := P384Six.onWords _ (.head _)
  simp only [Started, List.forall_mem_cons]
  exact ⟨base_held (by decide +kernel) P384Six.secretComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel),
    base_held (by decide +kernel) P384Six.publicComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel), nofun⟩

/-- STATUS: P-384, portable: the premises on the tables of G can be met. -/
theorem P384Words.started : Started P384Words.pair false P384Words.secretUse P384Words.publicUse := by
  have w := P384Words.onWords _ (.head _)
  simp only [Started, List.forall_mem_cons]
  exact ⟨base_held (by decide +kernel) P384Words.secretComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel),
    base_held (by decide +kernel) P384Words.publicComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel), nofun⟩

/-- STATUS: P-384, amd64 with IFMA, four lanes: the premises on the tables of G can be met. -/
theorem P384Narrow.started : Started P384Narrow.pair true P384Narrow.secretUse P384Narrow.publicUse := by
  have w := P384Narrow.onWords _ (.head _)
  simp only [Started, List.forall_mem_cons]
  exact ⟨base_held (by decide +kernel) P384Narrow.secretComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel),
    base_held (by decide +kernel) P384Narrow.publicComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel), nofun⟩

/-- STATUS: P-384, amd64 with AVX2: the premises on the tables of G can be met. -/
theorem P384Pairs.started : Started P384Pairs.pair true P384Pairs.secretUse P384Pairs.publicUse := by
  have w := P384Pairs.onWords _ (.head _)
  simp only [Started, List.forall_mem_cons]
  exact ⟨base_held (by decide +kernel) P384Pairs.secretComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel),
    base_held (by decide +kernel) P384Pairs.publicComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel), nofun⟩

/-- STATUS: P-384, arm64 with NEON or SVE2: the premises on the tables of G can be met. -/
theorem P384Trios.started : Started P384Trios.pair true P384Trios.secretUse P384Trios.publicUse := by
  have w := P384Trios.onWords _ (.head _)
  simp only [Started, List.forall_mem_cons]
  exact ⟨base_held (by decide +kernel) P384Trios.secretComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel),
    base_held (by decide +kernel) P384Trios.publicComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel), nofun⟩

/-- STATUS: P-384, amd64 with IFMA, eight lanes: the premises on the tables of G can be met. -/
theorem P384Wide.started : Started P384Wide.pair true P384Wide.secretUse P384Wide.publicUse := by
  have w := P384Wide.onWords _ (.head _)
  simp only [Started, List.forall_mem_cons]
  exact ⟨base_held (by decide +kernel) P384Wide.secretComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel),
    base_held (by decide +kernel) P384Wide.publicComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel), nofun⟩

/-- STATUS: P-521, amd64 with IFMA, four lanes: the premises on the tables of G can be met. -/
theorem P521Narrow.started : Started P521Narrow.pair true P521Narrow.secretUse P521Narrow.publicUse := by
  have w := P521Narrow.onWords _ (.head _)
  simp only [Started, List.forall_mem_cons]
  exact ⟨base_held (by decide +kernel) P521Narrow.secretComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel),
    base_held (by decide +kernel) P521Narrow.publicComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel), nofun⟩

/-- STATUS: P-521, amd64 with AVX2: the premises on the tables of G can be met. -/
theorem P521Pairs.started : Started P521Pairs.pair true P521Pairs.secretUse P521Pairs.publicUse := by
  have w := P521Pairs.onWords _ (.head _)
  simp only [Started, List.forall_mem_cons]
  exact ⟨base_held (by decide +kernel) P521Pairs.secretComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel),
    base_held (by decide +kernel) P521Pairs.publicComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel), nofun⟩

/-- STATUS: P-521, arm64 with NEON or SVE2: the premises on the tables of G can be met. -/
theorem P521Trios.started : Started P521Trios.pair true P521Trios.secretUse P521Trios.publicUse := by
  have w := P521Trios.onWords _ (.head _)
  simp only [Started, List.forall_mem_cons]
  exact ⟨base_held (by decide +kernel) P521Trios.secretComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel),
    base_held (by decide +kernel) P521Trios.publicComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel), nofun⟩

/-- STATUS: P-521, amd64 with IFMA, eight lanes: the premises on the tables of G can be met. -/
theorem P521Wide.started : Started P521Wide.pair true P521Wide.secretUse P521Wide.publicUse := by
  have w := P521Wide.onWords _ (.head _)
  simp only [Started, List.forall_mem_cons]
  exact ⟨base_held (by decide +kernel) P521Wide.secretComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel),
    base_held (by decide +kernel) P521Wide.publicComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel), nofun⟩

/-- STATUS: P-521, portable: the premises on the tables of G can be met. -/
theorem P521Words.started : Started P521Words.pair false P521Words.secretUse P521Words.publicUse := by
  have w := P521Words.onWords _ (.head _)
  simp only [Started, List.forall_mem_cons]
  exact ⟨base_held (by decide +kernel) P521Words.secretComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel),
    base_held (by decide +kernel) P521Words.publicComb w (by decide +kernel) (short _ (by decide)) (by decide +kernel), nofun⟩

end NistP.GoSmall.Trace
