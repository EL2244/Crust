import Block.Engine.Proof.BaseLaw
import Moulin.Proof.Engine.BaseEach
open Common Common.Coin Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Base.lawOf_bind_congr2 Base.map_apply_inj' lawOf_below lawOf_below_congr lawOf_elt_congr
  lawOf_family_congr)
open Classical Finset
open scoped ENNReal
variable {Q' Q₂ ι κ β γ σ : Type} {R : Q' → Type} {R₂ : Q₂ → Type} {G : Setup} (a : (x : Q') → PMF (R x))
attribute [local irreducible] poly co In

theorem lawOf_cube (b : (x : Port G) → PMF x.Reply) {Λ : ℕ} (hΛ : 0 < Λ) (z : ℤ) :
    lawOf b (interval (G := G) Λ) z = if -(Λ : ℤ) ≤ z ∧ z < Λ then ((2 * Λ : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [interval, lawOf_map, Base.map_apply_inj' sub_left_injective _ (b := z + Λ) (add_sub_cancel_right _ _),
    lawOf_below b (by omega)]
  exact if_congr (by push_cast; omega) rfl rfl
theorem lawOf_string_congr (a' : (x : Q₂) → PMF (R₂ x)) :
    lawOf a (crs : Coin.Prog Q' R (Crs G)) = lawOf a' (crs : Coin.Prog Q₂ R₂ (Crs G)) := by
  have hu : ∀ d N, lawOf a (elt d (below N) : Coin.Prog Q' R O) = lawOf a' (elt d (below N)) :=
    fun d N => lawOf_elt_congr a a' d (lawOf_below_congr a a' N)
  unfold crs
  refine Base.lawOf_bind_congr2 a a' (lawOf_family_congr a a' fun _ => hu _ _) fun _ => ?_
  refine Base.lawOf_bind_congr2 a a' (lawOf_family_congr a a' fun _ => hu _ _) fun _ => ?_
  refine Base.lawOf_bind_congr2 a a' (hu _ _) fun _ => ?_
  refine Base.lawOf_bind_congr2 a a' (hu _ _) fun _ => ?_
  refine Base.lawOf_bind_congr2 a a' (hu _ _) fun _ => ?_
  refine Base.lawOf_bind_congr2 a a' (lawOf_family_congr a a' fun _ => lawOf_family_congr a a' fun _ => hu _ _) fun _ => ?_
  exact Base.lawOf_bind_congr2 a a'
    (lawOf_family_congr a a' fun _ => lawOf_family_congr a a' fun _ => lawOf_family_congr a a' fun _ => hu _ _) fun _ => rfl

variable (h : (x : Q') → σ → Coin.Prog Q₂ R₂ (R x × σ)) (s : σ)
end MoulinBlock.Engine
