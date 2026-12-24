import Refine.Serac.Proof.Honest.Second
/-! # A false D keeps a release shut -/
noncomputable section
namespace Refine.Serac.Witness
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Refine.Serac.Proof Refine.Serac.Proof.Honest

/-- **Control.** If the blind over P is not zero and the reported D is false, the third values toward a keeper miss its key. -/
theorem falseMask {g S sh layer h v vw} {k : Shown} {σ : ℕ → Secrets} {terms : ℕ → List Four} {rest : ℕ → List Fq} {i : ℕ} {key b : Six}
    (t : Team g S sh layer) (kind : g.profile.kind = .Second) (hs : Shared g S sh h v S) (hi : i ≤ f g.profile)
    (hk : InSix g.profile S (fun j => ((σ j).keys i).2.2.1) key) (hb : InSix g.profile S (fun j => ((σ j).blinds i).2.1) b)
    (e : ∀ j ∈ members S, releaseTerms (sh j) S vw k (h j).a (rest j) (pointOf g sh h k.c j) (h j).κ (σ j) = some (terms j))
    (blind : b ≠ 0) (lie : (k.d : Fp) ≠ v.masked g.profile.scale.val k.c) : ∑ j ∈ members S, ((terms j)[i]!).2.2.1 ≠ key := by
  rw [Second.third_sum t kind hs hi hk hb e]
  intro z
  have := SeedEngine.Proof.isField_Six.nontrivial
  let _ := Terms.Proof.isField_Fp.toField
  let _ := SeedEngine.Proof.isField_Six.toField
  rcases mul_eq_zero.1 (add_eq_right.1 z) with z | z
  · exact blind z
  · exact lie (sub_eq_zero.1 ((AdjoinRoot.of _).injective (z.trans (map_zero _).symm))).symm

end Refine.Serac.Witness
