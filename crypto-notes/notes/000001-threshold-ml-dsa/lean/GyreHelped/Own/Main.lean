import GyreHelped.Own.Statement
import GyreHelped.Standard.Main
/-! # The masks at their own width: the theorems -/
namespace GyreHelped.Own

theorem terms : Terms := fun W D => by rw [show maskKey = _ from widens', Common.Ladder.mlwe_conv]
theorem onLinks : OnLinks := fun p lock sl κ cap X b 𝒜 count n Q Nn Qc QG Qb Rk k pre S hp hℓ hc hL hb => by
  have h := (Standard.onLinks p lock sl κ cap X b 𝒜 count n Q Nn Qc QG Qb Rk k pre S hp hℓ hc hL hb).1
  dsimp only at h ⊢
  simpa only [terms _] using h
end GyreHelped.Own
