import EarnedNearer.Statement
import RimeCapped.Statement.Lemmas
/-! # The masked sum on the draws and tests of Rime under two counts -/
noncomputable section
namespace EarnedNearer.Witness
open Classical Finset Real Common RimeCapped Row

/-- The bound holds for the draws of RimeCapped.Prices, in the format of ML-DSA-65: t nonces on cosets at Σ(I), each given a set flag, against
the Gaussians around minus the shifts. So the notions of the statement are those of RimeCapped. -/
def AtBase : Prop := ∀ ρ κ h0 g t, RimeCapped.Fit ρ κ → Fit κ h0 ρ.M g t → ∀ A, RimeCapped.Good ρ κ A → ∀ accept, Accepts κ.d0 accept →
  ∀ (I : Places ρ.m) c (x : Fin t → Centre) (w : Fin t → Vec 6 Fq), (∀ i, κ.clip ρ.M (nu I c (x i)) ≤ 1 / 2) →
    let run (i : Fin t) := (onCoset 0 A 0 I (w i)).bind fun y => (y, ·) <$> accept (Row.theta I c (x i) y)
    renyi κ.a ((fun y => ∑ i, y i) <$> each t fun i => Prod.fst <$> given (run i) (·.2))
      ((fun y => ∑ i, y i) <$> each t fun i => onCoset 0 A (-ρ.shift c (x i)) I (w i)) ≤
      .ofReal (exp (∑ i, gamma κ h0 ρ.M g t (nu I c (x i))))
end EarnedNearer.Witness
