import MoulinHelped.Witness.HelpersOnBytes.Deposit
import MoulinHelped.Witness.HelpersOnBytes.Duty
import MoulinHelped.Witness.HelpersOnBytes.Short
import MoulinHelped.Witness.HelpersOnBytes.Wire
namespace MoulinHelped.Fast.Witb
theorem all : RealW.All :=
  ⟨old_task, old_roster, old_opening, few_keepers, keeper_refuses, keeper_passes, helper_passes, helper_short, deposit,
    fun _ a p => by by_cases h : a.party ∈ a.transcript.task.signers <;> simp [OnlineRun.deposit, OnlineRun.ready, h]⟩
end MoulinHelped.Fast.Witb
