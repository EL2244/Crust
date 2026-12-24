-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.BatchAll`.
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchSem
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchTop
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeB3
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Prog

theorem programsBatch (hs : Solves) (hl : LawSolved) (ht : Traced) : ProgramsBatch :=
  programsBatch_of hs hl ht (semBatch_of semCoins')
end MoulinHelped.Adaptive.Prog
