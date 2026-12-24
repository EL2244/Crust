import Flurry.Proof.Base.RingCode
import Common.Prog
import Common.Dist
import Common.Tools.RoundingCount
import Common.MLDSA

/-! # A rotation keeps the distribution of Gaussian pieces and nonces

rot g is a bijection that moves each value of a vector to another place of the same element, with its sign flipped or
kept. Independent draws from a distribution that is symmetric about 0 keep their distribution under such a map. -/

noncomputable section
open Common
namespace Flurry
namespace Ring
open Classical Finset Function
open scoped ENNReal

variable {n : ℕ} {α : Type}

end Ring
open Flurry.Ring

theorem rotLaw : RotLaw := by
  intro s1 s2 g
  show PMF.map _ ((each (5 * 256) fun _ => gauss s1).bind fun a => (each (6 * 256) fun _ => gauss s2).bind
      fun b => PMF.pure (a, b)) =
    ((each (5 * 256) fun _ => gauss s1).bind fun a => (each (6 * 256) fun _ => gauss s2).bind
      fun b => PMF.pure (a, b))
  have e5 := each_rot (n := 5) g s1
  have e6 := each_rot (n := 6) g s2
  calc _ = ((each (5 * 256) fun _ => gauss s1).map (rot g)).bind fun a =>
        ((each (6 * 256) fun _ => gauss s2).map (rot g)).bind fun b => PMF.pure (a, b) := by
          simp only [PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
    _ = _ := by rw [e5, e6]

end Flurry
