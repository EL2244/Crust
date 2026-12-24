import MoulinHelped.Fallback.Witness.Statement
import MoulinHelped.Proof.Correct.Top
/-! A walk has a chance above 0. -/
open Common.Hop
noncomputable section
namespace MoulinHelped.Fallback.Witness
open Classical Finset Shared.Games Moulin.Proof Common Correct
open Moulin.Proof.Box (Ora)
open Moulin.Base.Four.Wit.Walk (Walk)

theorem walksHappen : WalksHappen := fun G B n L g y z h last hl => by
  rw [chance_eq]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
  refine Walk.lazy h.1 (a := true) ?_ _ nofun
  show Walk g (Game.play (Game.on Ora.law _ _ _) _) true
  rw [play_on]
  exact Walk.bind (a := ((), GameState.init)) (.ret _) (Walk.bind h.2.1 hl)
end MoulinHelped.Fallback.Witness
