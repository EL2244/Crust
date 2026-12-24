import Moulin.Proof.Majority.Roster.LoneJoin
import MoulinUnaided.Proof.Whole.Crs.Plan
open Common
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Finset
open MoulinUnaided.Whole.LatticeCommit (comKeys)
open MoulinUnaided.Whole.KeyStore (store upTo join_numbers learning_nonneg)

attribute [local irreducible] Moulin.Engine.learning stage Game.chance text upTo
theorem committed_of (h1 : Starts) (h2 : Fixes) (h3 : Moves) (h4 : Fills) (h5 : Lands) : Committed :=
  fun G F α D name gate K ρ o A v M hG hρ hN hL hP hv hM => by
  have a1 := h1 G F α D name gate K ρ o A v M hG hρ hN hL hP hv hM
  have a2 := h2 G F α D name gate K ρ o A v M hG hρ hN hL hP hv hM
  have a3 := h3 G F α D name gate K ρ o A v M hG hρ hN hL hP hv hM
  have a4 := h4 G F α D name gate K ρ o A v M hG hρ hN hL hP hv hM
  have a5 := h5 G F α D name gate K ρ o A v M hG hρ hN hL hP hv hM
  beta_reduce at a1 a2 a3 a4 a5
  have last : upTo (G := G) D G.R (comKeys 0) = KeyStore.withTrapdoors D := by
    unfold upTo; exact congrArg (store D _) (funext fun i => if_pos i.2)
  rw [← last] at a5
  have h := join_numbers (f := fun n => stage D name gate K ρ A n (upTo D n (comKeys 0)))
    (g := fun n => stage D name gate K ρ A (n + 1) (upTo D n (comKeys 0)))
    (fun n => by unfold stage Game.chance; exact ENNReal.toReal_nonneg)
    (fun n => add_nonneg (sum_nonneg fun _ _ => learning_nonneg) (by positivity))
    (add_nonneg (sum_nonneg fun _ _ => learning_nonneg) (by positivity))
    (by unfold Game.chance; exact ENNReal.toReal_nonneg) (le_max_left 0 _) (by positivity) (le_max_left 0 _) (by positivity)
    (a1.trans_le a2) a3 a4 a5
  rw [last] at h
  refine h.mono le_rfl (le_of_eq ?_)
  rw [trapdoorTerm, swapping]
  generalize (2 : ℝ) ^ 512 = a, (2 : ℝ) ^ 257 = b
  ring
end MoulinUnaided.Whole.CrsLayer
