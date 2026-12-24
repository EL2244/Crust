import Frm.MacDealer
namespace Frm.Lss
open Skel Comp Lean.Grind
variable {K X O : Type} [CommRing K] [Mod K X]

/-- n independent coins with distribution d. -/
noncomputable def coins (K : Type) [CommRing K] [Mod K X] (d : Dist X) : Nat → Dist (Nat → X)
  | 0 => .pure fun _ => 0
  | n + 1 => (coins K d n).bind fun ρ => d.map fun y => put ρ n y

theorem coins_mass {d : Dist X} (h : d.mass = 1) : ∀ n, (coins K d n).mass = 1
  | 0 => mass_pure _
  | n + 1 => mass_bind_supp (coins_mass h n) fun _ _ => (Unif.map_mass _ _).trans h
variable [Mod K O]
theorem lin_echo : Lin K [] fun _ : Nat → X => (0 : O) := ⟨fun _ _ r => by rw [smul_zero, madd_zero], fun _ _ _ => rfl⟩

end Frm.Lss
