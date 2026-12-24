import Aggregate.Unregistered.Proof.Games.InnerHonest
import Aggregate.Unregistered.Proof.Games.InnerMain
import Aggregate.Unregistered.Proof.Inner.All
open Aggregate.Iop.Inner

namespace Aggregate.Iop.InnerGame.Any

theorem inner_rules : InnerRulesStmt := inner_rules_of Any.base_sound

theorem inner_game_all : WalkGame.Any.WalkRulesStmt ∧ InnerTreeStmt ∧ InnerShapeStmt ∧ InnerRulesStmt ∧ InnerHonestStmt ∧
    (Any.PinnedTablesStmt → InnerPinsStmt ∧ InnerEndStmt) :=
  ⟨WalkGame.Any.walk_rules, inner_tree, inner_shape, inner_rules, inner_honest,
    fun ht => ⟨inner_pins_of ht, inner_end_of inner_rules (inner_pins_of ht)⟩⟩

end Aggregate.Iop.InnerGame.Any
