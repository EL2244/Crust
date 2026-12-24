import Aggregate.Inner.Proof.FoldGame.Top
import Aggregate.Outer.Proof.Oracle.Main
open Aggregate.Iop.Oracle

namespace Aggregate.Iop.FoldGame

theorem fold_define : FoldDefineStmt := fold_define_of define_define

theorem fold_alone : FoldAloneStmt := fold_alone_of define_define

end Aggregate.Iop.FoldGame
