import MoulinMajority.Proof.Programs.BatchSem
import MoulinMajority.Proof.Programs.BatchTop
import MoulinMajority.Proof.Programs.MakeB3
namespace MoulinMajority.Prog

theorem programsBatch (hs : Solves) (hl : LawSolved) (ht : Traced) : ProgramsBatch :=
  programsBatch_of hs hl ht (semBatch_of semCoins')
end MoulinMajority.Prog
