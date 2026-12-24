import Refine.Nunatak.Proof.JoinedSigned.Count
import Refine.Nunatak.Proof.JoinedLate.Link
/-! # The bounds with signed replies, at KMAC -/
namespace Refine.Nunatak.Joined.Signed

theorem secure_of (a : Carried) : Secure := by
  intro W h g B Γ _ C D e e' c enc J A n₁ n d r m b o s P T K plain M hP
  refine ⟨fun strong => a W g B Γ C D _ c enc J strong A K.2.2.1 (expands_design K.1 K.2.2.2.1 coefficients fun _ => rfl) plain,
    fun ks => ?_⟩
  intro pk keys A' k
  obtain ⟨x, y, z⟩ := (counted B Γ c).1 keys ks (A pk).2
  exact Bound.Instances.secureInstances W h g B C D e e' c keys J A' n₁ n d r m b o P T K k (x (M pk).1) (y _ _ _ _ _ _ _ _ (M pk).2.1)
    (z T (M pk).2.2) hP

end Refine.Nunatak.Joined.Signed
