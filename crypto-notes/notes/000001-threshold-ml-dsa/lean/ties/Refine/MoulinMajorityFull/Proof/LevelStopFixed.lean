import Refine.MoulinMajorityFull.Proof.ClaimCoordinatorPlay
import Refine.MoulinMajorityFull.Proof.LevelStopGame
import Refine.MoulinMajorityFull.Proof.LevelWhole
open Common.Hop MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup} (k : Kit G) (level : ℕ) (X : Tables)

theorem gameE_host : (gameE k).host = (whole k level).host := by
  show Law.nest _ _ = Law.nest _ _
  congr 1
  funext y t
  rcases y with y | z
  · show right ((onBytes k lastE).host y t) = right ((onBytes k (lostOn level)).host y t)
    rw [onBytes_host_eq k lastE (lostOn level)]
    rfl
  · rfl
theorem tabG_tabW : tabG k lastE X = tabW k level X := by
  funext z; rcases z with e | ((e | e | z) | f | e)
  · exact e.elim
  · exact e.elim
  · exact e.elim
  · rfl
  · rfl
  · exact e.elim

theorem fixed_endGame (K : ℕ) (P : (Party G → Bytes) → Prog (Call G) Approvals.Reply (EndE G)) :
    fixed (tabG k lastE X) (Game.play (endGame k K) P) =
      (fixed (tabAns (tabW k level X)) ((whole k level).first ())).bind fun y =>
        (distOn (hostAt k level X) (P y.1) y.2).bind fun r => fixed (ans1 (tabG k lastE X)) ((endGame k K).last r.1 r.2) := by
  show fixed _ ((raise ((endGame k K).first ())).bind fun y =>
    ((P y.1).serve (fun x s => raise ((endGame k K).host x s)) y.2).bind fun r => raise ((endGame k K).last r.1 r.2)) = _
  erw [fixed_bind', fixed_raise]
  refine congrArg _ (funext fun y => ?_)
  erw [fixed_bind', Common.fixed_serve, distOn_eq_distWith]
  refine congrArg₂ _ ?_ (funext fun r => fixed_raise _ _)
  congr 1
  funext x s
  erw [fixed_raise]
  show fixed _ ((gameE k).host x s) = fixed _ ((whole k level).host x s)
  rw [gameE_host k level, tabAns_eq, ← tabG_tabW k level X]
  rfl
end Refine.MoulinMajorityFull.Level
