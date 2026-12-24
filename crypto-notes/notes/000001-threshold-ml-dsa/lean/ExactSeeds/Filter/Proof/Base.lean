import ExactSeeds.Filter.Statement.Alone
/-! # The premises that both forms share -/
namespace ExactSeeds.Filter
open Online (Setting)
structure Proof.Base (S : Setting) (ρ : Row) : Prop where (radius : ρ.r ≤ 196) (delta : S.σ.delta < 1) (stays : 0.671 ≤ stays S.σ ρ)
theorem Fit.base {S : Setting} {ρ : Row} (F : Fit S ρ) : Proof.Base S ρ := ⟨F.radius, F.delta, F.stays⟩
theorem Alone.Fit.base {S : Setting} {ρ : Row} (F : Alone.Fit S ρ) : Proof.Base S ρ := ⟨F.radius, F.delta, F.stays⟩
end ExactSeeds.Filter
