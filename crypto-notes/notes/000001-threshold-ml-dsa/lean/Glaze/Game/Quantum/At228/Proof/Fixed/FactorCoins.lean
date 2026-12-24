import Glaze.Game.Proof.Fixed.FactorTools
import Glaze.Game.Quantum.At228.Proof.Fixed.FactorDefs
import Glaze.Game.Proof.Fixed.FactorCoins
/-! # Who took the coins of a pool -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Only Tied Wp)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Fixed.Factor
export Glaze.Game.Fixed.Factor (Grows Takes ideal_grows take_cases under_inv)
end Glaze.Game.At228.Fixed.Factor
noncomputable section
namespace Glaze.Game.At228.Fixed.Factor
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
variable {Γ : Setting} {z z' z'' : Ideal Γ} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {os : Party Γ.ρ → Option Opening}
  {C : Finset (Party Γ.ρ)} {J J' : Finset (B32 × ℕ)} {id : B32} {S : Finset (Party Γ.ρ)} {B : ℕ}

/-! ## The layers -/
theorem mem_ideal {x : Ask₃ Γ} {T r} (hr : r ∈ (under hashes ((scheme₃ Γ).link bad i) (.inr x) (z, T)).support) :
    (r.1, r.2.1) ∈ (ideal₂ bad (some i) x.1 z).support := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact (mem_lawWith_sample.1 hy).1
theorem low_grows (y) (l : Low Γ) (h : Grows z l.2.1) : ∀ r ∈ (low bad i os y l).support, Grows z r.2.2.1 := by
  refine under_inv (Inv := fun t : Ideal Γ × Table Γ => Grows z t.1) (fun y t h r hr => h.trans ?_) y l h
  rcases y with y | y
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hy; exact .refl _
  · exact ideal_grows (mem_ideal hr)
variable {pair : Party Γ.ρ → B32} {sent : Party Γ.ρ → Option Four}
theorem mid_grows (x) (m : Mid Γ) : ∀ r ∈ (mid bad i os pair sent x m).support, Grows m.2.2.1 r.2.2.2.1 :=
  under_inv (Inv := fun l : Low Γ => Grows m.2.2.1 l.2.1) low_grows x m (.refl _)
theorem mid_join {m : Mid Γ} {r} (hr : r ∈ (mid bad i os pair sent (.inr (.join id S B)) m).support) (ok : r.1 = true) :
    Takes m.2.2.1 r.2.2.2.1 i id S B := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rw [adapt] at hy
  obtain ⟨x, hx, hy⟩ := mem_lawWith_seq.1 hy
  rw [ask₂, lawWith_call] at hx
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hw
  rw [lawWith_call] at hv
  obtain ⟨_ | u, v⟩ := v
  · obtain rfl := mem_lawWith_pure.1 hy; cases ok
  · have t := (take_cases (mem_ideal hv)).2 nofun i rfl
    exact ⟨t.fits, t.member, t.new, (lawWith_inv (Inv := fun l : Low Γ => Grows v.1 l.2.1) low_grows _ (.refl _) y hy).took _ _ t.took⟩

end Glaze.Game.At228.Fixed.Factor
