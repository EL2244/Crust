import Rime.Model.Protocol
/-! # Suite 7: the purpose of estimates

The game reads the noise of estimates at the use dither, which is F at purpose 9. The specification gives estimates
the purpose 10. Each claim holds for all F, so at F.estimating it is the claim for F with the specification's
purposes. -/
namespace Rime
/-- F with the purpose 9 read at 10. -/
def Prf.estimating (F : Prf) : Prf := fun K p c lab => F K (if p = 9 then 10 else p) c lab
/-- Under F.estimating the noise of estimates is F at purpose 10, and all other uses stay. -/
def Estimates.Purposes : Prop := ∀ (F : Prf) K, (∀ lab i, F.estimating.use K (.dither lab) i = F K 10 i lab) ∧
  ∀ u, (∀ lab, u ≠ .dither lab) → F.estimating.use K u = F.use K u
theorem Estimates.purposes : Purposes := fun _ _ => ⟨fun _ _ => rfl, fun u h => by
  cases u <;> first | rfl | exact absurd rfl (h _)⟩
end Rime
