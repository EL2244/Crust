-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.BatchAll`.
import MoulinMajority.Adaptive.Static.Proof.Programs.BatchSem
import MoulinMajority.Adaptive.Static.Proof.Programs.BatchTop
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeB3
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Prog

theorem programsBatch (hs : Solves) (hl : LawSolved) (ht : Traced) : ProgramsBatch :=
  programsBatch_of hs hl ht (semBatch_of semCoins')
end MoulinMajority.Adaptive.Prog
