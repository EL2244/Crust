import MoulinHelped.Proof.Programs.BatchSem
import MoulinHelped.Proof.Programs.BatchTop
import MoulinHelped.Proof.Programs.MakeB3
namespace MoulinHelped.Prog

theorem programsBatch (hs : Solves) (hl : LawSolved) (ht : Traced) : ProgramsBatch :=
  programsBatch_of hs hl ht (semBatch_of semCoins')
end MoulinHelped.Prog
