import MoulinTables.Proof.Engine.Opened.Solvers
import MoulinTables.Proof.Engine.Layer.Three.Tallies
import MoulinTables.Proof.Two.Engine.Layer.CountsGame
import MoulinTables.Proof.Engine.Digest.Three.Counts
import MoulinTables.Proof.Two.Engine.Digest.Counts

/-! # The solvers of the set-up on layer keys and on digests -/
namespace MoulinTables
open Common

theorem Run.solversAfter : Run.SolversAfter := fun p F C C' X V L N c k t q σ few => by
  have z (n : ℕ) : n + 0 * p.N ^ 2 ≤ n := by simp
  refine ⟨fun P h => Opened.solverCalls _ V _ _ _ t q σ few (Run.tallies p F C C' V L N P c k fun w => (h w).1).1.2.2
      ((Run.Keyed.play_calls N 0 (fun w => (h w).2.1) ?_ ?_ ?_ ?_ ?_ ?_).mono (z _)) ((Run.Keyed.play_calls N 0 (fun w => (h w).2.2) ?_ ?_ ?_ ?_ ?_ ?_).mono (z _)),
    fun G r P h => Opened.solverCalls _ V _ _ _ t q σ few (Run.digestTallies N fun w => (h w).1).1.2.2
      ((Run.Hashing.play_calls N 0 (fun w => (h w).2.1) ?_ ?_ ?_ ?_ ?_ ?_).mono (z _)) ((Run.Hashing.play_calls N 0 (fun w => (h w).2.2) ?_ ?_ ?_ ?_ ?_ ?_).mono (z _))⟩
  all_goals first | exact fun _ _ _ _ => rfl | exact fun _ _ => rfl | exact fun _ _ _ => le_rfl | exact fun _ _ e => e | exact fun _ e => nomatch e | exact fun _ _ e => nomatch e
theorem Two.Run.solversAfter : Two.Run.SolversAfter := fun p F C C' X V L N c k t q σ few => by
  have z (n : ℕ) : n + p.N * 0 * p.N ≤ n := by simp
  refine ⟨fun P h => Opened.solverCalls _ V _ _ _ t q σ few (Two.Run.Keying.tallies p F C C' V L N P c k fun w => (h w).1).1.2.2
      ((Two.Run.Keying.play_calls (fun w => (h w).2.1) 0 ?_ ?_ ?_ ?_ ?_ ?_).mono (z _)) ((Two.Run.Keying.play_calls (fun w => (h w).2.2) 0 ?_ ?_ ?_ ?_ ?_ ?_).mono (z _)),
    fun G r P h => Opened.solverCalls _ V _ _ _ t q σ few (Two.Run.Hashing.tallies p F C C' V L G N P c k r fun w => (h w).1).1.2.2
      (Two.Run.Hashing.play_plain N ?_ ?_ ?_ ?_ ?_ ?_ fun w => (h w).2.1) (Two.Run.Hashing.play_plain N ?_ ?_ ?_ ?_ ?_ ?_ fun w => (h w).2.2)⟩
  all_goals first
    | exact fun _ _ _ _ => rfl | exact fun _ _ => rfl | exact fun _ _ _ => rfl | exact fun _ _ _ => le_rfl | exact fun _ _ e => e | exact fun _ e => nomatch e
    | exact fun _ _ e => nomatch e

end MoulinTables
