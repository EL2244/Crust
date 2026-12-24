import Aggregate.Inner.Proof.GameBase.Main
import Aggregate.Inner.Proof.GameBase.Shape
import Aggregate.Inner.Proof.GameBase.Tree
import Aggregate.Inner.Proof.WalkGame.Top

namespace Aggregate.Iop.InnerGame

theorem inner_rules : InnerRulesStmt := inner_rules_of WalkGame.walk_rules inner_tree inner_shape

theorem inner_end : InnerEndStmt := inner_end_of inner_rules

end Aggregate.Iop.InnerGame
