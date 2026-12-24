import Rime.BoundSessions.Proof.Game.Sessions.Spec
import Rime.Witness.Game.Key
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (F : Prf)
export Rime.Witness (Wt Gt p0 e1 sig0 e2 e3 parcel0 e4 pub0 cert0 rec0 group0 held0 in1 in2 in3 got0 in4 m3)
variable {C h F}
theorem idx' {G : Setting} {i j : Party G} (l : j < i) : (List.replicate (above j).length (0 : Dig))[(above j).idxOf i]? = some 0 :=
  get_idx (mem_above.2 l) 0
variable (hy : (rowToy ρ C h F).Fit)
include hy
theorem image' (D : PieceSet (Gt C h F)) : (do
    let j ← dealer D; let k := (dealtBy j).idxOf D
    Wide.read (Wide.xor (← (← (e3 C h F j).images).2[k]?)
      (← (← ((parties (Gt C h F)).map fun j => List.replicate (dealtBy j).length (1 : Wide))[j.val]?)[k]?))) = some (0 : Vec 6 Fq) := by
  obtain ⟨j, hj⟩ := lead_some (G := Gt C h F) hy.one hy.le D
  have := mem_led hj
  simp [hj, e3, List.ne_nil_of_mem this, parties, get_idx this]
end Rime.BoundSessions.Model.Wit
