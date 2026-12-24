import Gyre.Own.Proof
import Gyre.Engine.Main
import Gyre.Adaptive.Main
import Gyre.Standard.Main
/-! # Short masks at their own width: the theorems -/
namespace Gyre.Own.Main

theorem reads : Reads := Own.reads
theorem terms : Terms := Own.terms
theorem static : Static := fun p H E 𝒜 NG N qG a L ok h hL => by
  simpa only [below, (terms _).1] using Engine.Main.unforgeable p H E 𝒜 NG N qG a L ok h hL
theorem strong : Strong := fun p H E 𝒜 NG N qG a L ok h hL => by
  simpa only [(terms _).1, (terms _).2] using Engine.Main.strongUnforgeable p H E 𝒜 NG N qG a L ok h hL
theorem resharing : Resharing := fun p H E 𝒜 NG N qG a L h hL => by
  simpa only [below, (terms _).1] using Reshare.Main.unforgeable p H E 𝒜 NG N qG a L h hL
theorem falls : Falls := fun p H E 𝒜 NG N qG a L ok hC h hL => by
  simpa only [below, (terms _).1] using Adaptive.Main.unforgeable p H E 𝒜 NG N qG a L ok hC h hL
theorem toStandard : ToStandard := fun p X b 𝒜 NG N qG a n pre S h hL hb => by
  simpa only [(terms _).1] using (Standard.Main.short p X b 𝒜 NG N qG a n pre S h hL hb).1
end Gyre.Own.Main
