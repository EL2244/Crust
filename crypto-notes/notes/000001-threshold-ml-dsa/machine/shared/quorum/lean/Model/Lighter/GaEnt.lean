import Model.Lighter.GaEnt1
/-! Every string is a point of Open with a small chance. -/
namespace Lighter.Layer
open Skel Sig E2E Classical
open Sig.Assemble (coef toq)
open Skel.Dist Skel.Prog
variable {K : Layer} {A : Mat}
theorem entropy (hK : K.Fit) (hL : K.toLevel.Ok) (μ : Y) (wa : Vq) (x : Bytes) :
    K.flat.Pr (fun w => decide (x ∈ K.points A μ fun i => w i + wa i)) ≤ 1 / 2 ^ 5500 := by
  obtain ⟨h1, h2, _, _, _, _, _, h⟩ := hL
  rcases h with ⟨h, hk⟩ | h
  · have hm : K.m = 16 := by unfold Level.m; rw [h]
    refine Rat.le_trans (Ent.general (b := 4) (β := 1 / 15) hK (by decide +kernel) (by rw [hm]; decide +kernel) (by rw [hm]; decide)
      (by rw [hm]; exact Ent.coord16) μ wa x) (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ?_ (by decide +kernel)) Ent.num16)
    rw [show K.d2 = 1536 + (K.d2 - 1536) by unfold Level.d2; omega]
    exact Ent.pow_anti (by decide +kernel) (by decide +kernel) _ _
  · have hm : K.m = 44 := by unfold Level.m; rw [h]
    refine Rat.le_trans (Ent.general (b := 6) (β := 1 / 43) hK (by decide +kernel) (by rw [hm]; decide +kernel) (by rw [hm]; decide)
      (by rw [hm]; exact Ent.coord44) μ wa x) (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ?_ (by decide +kernel)) Ent.num44)
    rw [show K.d2 = 1024 + (K.d2 - 1024) by unfold Level.d2; omega]
    exact Ent.pow_anti (by decide +kernel) (by decide +kernel) _ _
end Lighter.Layer
