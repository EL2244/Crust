import Refine.GyreHelpedBatch.Proof.LinkSecond
/-! # Top theorem on the links -/
namespace Refine.GyreHelpedBatch

theorem links : Links := fun _ _ _ _ _ hX =>
  ⟨fun me run keys key own seed priv hk => link_new hX me run keys key own seed priv hk,
    fun _ _ h => ⟨link_first hX h, fun b => ⟨link_second hX h b, link_third hX h b⟩⟩⟩
end Refine.GyreHelpedBatch
