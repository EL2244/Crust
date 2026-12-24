import Refine.RimeEarned.Statement.FixedCalls
import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Frame
import Refine.RimeEarned.Proof.Bits
/-! # Rows of a fixed set, as the proofs on keys read them -/
noncomputable section
namespace Refine.RimeEarned.FixedSet
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
variable {x : params.Row} {ρ : Row}
theorem rows_fit : ∀ ρ ∈ rows, ρ.kind = .fixed → Gauss.Fits (ρ.X1, 1) (ρ.X2, 1) ρ.l ρ.k ∧ Rime.Lemmas.Sampler.bound ρ.X1 1 ≤ 2 ^ 19 ∧
    Rime.Lemmas.Sampler.bound ρ.X2 1 ≤ 2 ^ 19 := by decide +kernel
theorem imageLen_range (h : ρ.Sizes) : 4416 ≤ imageLen ρ ∧ imageLen ρ ≤ 5888 ∧ imageLen ρ = 736 * ρ.k := by
  have := h.k; unfold imageLen; omega
theorem image_len_spec [rime_earned.Ext] (h : IsRow x ρ) : piece.image_len x ⦃ r => r.val = imageLen ρ ⦄ := by
  have := h.sizes.k; have := @usize_big
  unfold piece.image_len
  refine spec_bind (k2_spec h) fun k hk => ?_
  step as ⟨r, hr⟩
  rw [hr, hk]; rfl
end Refine.RimeEarned.FixedSet
