import Rime.BoundSessions.Proof.Game.Sessions.MoveBase
noncomputable section
namespace Rime.BoundSessions.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n)

theorem under_log (l : Log ρ W) (gid : Dig) :
    under (G := setting ρ (counting W h)) (mvLog h l) gid = (under (G := setting ρ W) l gid).map fun y => (y.1, mvNote h y.2) := by
  simp only [under, mvLog, List.filter_map, List.map_map]; rfl
theorem note_inj : Injective (mvNote (W := W) h) := fun a b e => by
  cases a <;> cases b <;> simp_all [mvNote]
theorem mem_mv {l : List (Fin ρ.n × Note (setting ρ W))} {j} {y : Note (setting ρ W)} :
    (j, mvNote h y) ∈ l.map (fun y => (y.1, mvNote h y.2)) ↔ (j, y) ∈ l :=
  List.mem_map_of_injective (f := Prod.map id (mvNote h)) (a := (j, y)) (injective_id.prodMap (note_inj h))
end Rime.BoundSessions.Model.Moves
