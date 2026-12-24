import Cost.Proof.Unpriced
import MoulinMajority.Adaptive.OnBytes.Counted.Joined
/-! # No run depends on the prices, and the two counted claims join -/
namespace MoulinMajority.Adaptive.OnBytes.Counted
open Common Cost
variable {G : Setup} (k : Kit G) (D S y η y' η')

theorem runs_unpriced : @runs G (library k D S y η) = @runs G (library k D S y' η') := by
  funext A M I' Q' R' α' _ _ _ _ _
  unfold runs
  rw [Unpriced.layer_eq (E := library k D S y η) (E' := library k D S y' η') rfl rfl]
theorem carried {x c F pre} {A : Adversary G Win} (h : Follows k x y' η' (library k D S y' η') c F A pre S ∧ Bounds k x y' η' (library k D S y' η') c F A) :
    Follows k x y' η' (library k D S y η) c F A pre S ∧ Bounds k x y' η' (library k D S y η) c F A := by
  unfold Follows Bounds at h ⊢
  rwa [runs_unpriced k D S y η y' η']
theorem joined {c c'} (h : Claims c) (h' : Kem.Claims c') : Joined.Claims c c' := fun G k D x pre S g => by
  obtain ⟨F, hF⟩ := h G k D x pre S g
  obtain ⟨K, hK⟩ := h' G k D x pre S g
  refine ⟨F, K, fun y η A l ℓ b lg => ?_⟩
  obtain ⟨f, d⟩ := carried k D S y η Joined.free 0 (hF _ _ A b).2
  refine ⟨(hF y η A b).1, f, (hK y η A l ℓ b lg).1, fun s n hn q => ?_⟩
  obtain ⟨d₁, d₂, d₃, d₄⟩ := d s n hn q
  have e (all) (r : ℝ) := add_le_add_right ((hK y η A l ℓ b lg).2 (stock all false) (2 * n + calls x.M)) r
  exact ⟨d₁.trans (add_le_add_right (e ..) _), d₂.trans (add_le_add_right (e ..) _), fun L a a' => (d₃ L a a').trans (add_le_add_right (e ..) _),
    d₄.trans (add_le_add_right (e ..) _)⟩
end MoulinMajority.Adaptive.OnBytes.Counted
