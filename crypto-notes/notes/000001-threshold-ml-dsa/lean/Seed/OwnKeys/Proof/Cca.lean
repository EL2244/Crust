import Seed.OwnKeys.Proof.CcaRandom
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys
open Classical Common Finset Seed.Tree
open scoped ENNReal
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W)
  [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd]

/-- With the real key, the reduction sees the ideal game until j is opened, but for a failure of decapsulation. -/
theorem hitK_le (𝒜 : Adversary N V W L Lb Sd EK C) (j : Fin N) :
    (prob (ideal x k) 𝒜 fun _ ω xs => Ever xs fun ys => hitK k ω ys j).toReal ≤
      k.cca (toCca x k 𝒜 j) true + k.fails := hitK_le' x k 𝒜 j
/-- With a uniform key, each counted call meets it at two places at most. -/
theorem cca_false_le (𝒜 : Adversary N V W L Lb Sd EK C) (j : Fin N) (q : ℕ) (hq : 𝒜.Calls counted q) :
    k.cca (toCca x k 𝒜 j) false ≤ 2 * q / Fintype.card W := cca_false_le' x k 𝒜 j q hq
end Seed.OwnKeys
