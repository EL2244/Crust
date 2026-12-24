import MoulinMajority.Adaptive.Witness.Same
import MoulinMajority.Adaptive.Witness.Tie.Game
import MoulinMajority.Witness.Runs.MoreSigWaves
/-! # Paths of the static game, carried to the copy -/
noncomputable section
namespace MoulinMajority.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Correct (Tables)
variable {G : Setup} {C : Finset (Party G)} {g : Tables}

theorem still_of_path {z z' : MoulinMajority.Witness.Play (G.static C)} {xs : List (MoulinMajority.Move (G.static C))}
    (h : MoulinMajority.Witness.Path MoulinMajority.Task.plan g z xs z') :
    @Still G (Bad.of C) g (upGame (z.1, z.2.1)) (xs.map (·.up)) (upGame (z'.1, z'.2.1)) := by
  letI := Bad.of C
  induction h with
  | nil => exact .nil _
  | cons x z r y xs z' hx _ ih =>
    refine .cons x.up _ (upReply x r) (upGame (y.1, y.2.1)) _ _ ?_ ih
    rw [tie_host]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, MoulinMajority.Witness.More.does_of_step hx, rfl⟩
/-- A state that the static game reaches, where no resharing is valid, is reached in the game with falls from the falls l at the start. -/
theorem path_of_reached (hno : ∀ S key ρ, ¬ (Task.reshare S key ρ : Task G).Ok) (l : List (Party G)) (hl : l.toFinset = C)
    {xs} {z : MoulinMajority.Witness.Play (G.static C)} (h : MoulinMajority.Witness.Path MoulinMajority.Task.plan g MoulinMajority.Witness.Play.init xs z) :
    ∃ (ys : List (Move G)) (y : Stand G), ys.length ≤ xs.length ∧ Path g { Stand.init with falls := l } (ys.map .move) y ∧ y.falls = l ∧
      static y = upGame (z.1, z.2.1) ∧ Calm y := by
  subst hl
  obtain ⟨ys, y, a, b, c, d, e⟩ := path_of_still hno (calm_start l) (g := g) (still_of_path h)
  exact ⟨ys, y, by simpa using a.length_le, b, c, d, e⟩
end MoulinMajority.Adaptive.Witness
