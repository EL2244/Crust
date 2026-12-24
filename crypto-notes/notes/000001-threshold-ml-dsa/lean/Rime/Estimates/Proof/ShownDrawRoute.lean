import Rime.Estimates.Proof.ShownPlan
noncomputable section
namespace Rime.Estimates.Shown.Late
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}
abbrev Cell (ρ : Row) := Option (Fin ρ.n) × Fin ρ.n
abbrev Both (ρ : Row) (W : World ρ.n) : Ora ρ W ⊕ Dig → Type := Two (Ans ρ W) fun _ => Draw ρ
abbrev law : (z : Ora ρ W) → PMF (Ans ρ W z) := laws (fun _ => unif Dig) Rest.Dealt.Ora.law
end Rime.Estimates.Shown.Late
