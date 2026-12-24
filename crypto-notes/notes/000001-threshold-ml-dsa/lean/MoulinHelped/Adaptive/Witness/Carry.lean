import MoulinHelped.Adaptive.Witness.Same
import MoulinHelped.Adaptive.Witness.Tie.Game
import MoulinHelped.Witness.Runs.MoreSigWaves
/-! # Paths of the static game, carried to the copy -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
variable {G : Setup} {C : Finset (Party G)} {g : Tables}

theorem still_of_path {z z' : MoulinHelped.Witness.Play (G.static C)} {xs : List (MoulinHelped.Move (G.static C))}
    (h : MoulinHelped.Witness.Path MoulinHelped.Task.plan g z xs z') :
    @Still G (Bad.of C) g (upGame (z.1, z.2.1)) (xs.map (·.up)) (upGame (z'.1, z'.2.1)) := by
  letI := Bad.of C
  induction h with
  | nil => exact .nil _
  | cons x z r y xs z' hx _ ih =>
    refine .cons x.up _ (upReply x r) (upGame (y.1, y.2.1)) _ _ ?_ ih
    rw [tie_host]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, MoulinHelped.Witness.More.does_of_step hx, rfl⟩
end MoulinHelped.Adaptive.Witness
