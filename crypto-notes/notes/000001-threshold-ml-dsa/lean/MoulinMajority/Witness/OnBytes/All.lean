import MoulinMajority.Witness.OnBytes.MachVTop
import MoulinMajority.Witness.OnBytes.RunBytesAll
import MoulinMajority.Witness.OnBytes.RunScriptAll
import MoulinMajority.Witness.OnBytes.RunWalkAll
import MoulinMajority.Witness.OnBytes.Starts
import MoulinMajority.Witness.OnBytes.Stop
import MoulinMajority.Witness.OnBytes.Uni
noncomputable section
namespace MoulinMajority.ByteMove.Wit

theorem dealt : Dealt := Run.dealt_of Run.walks Run.machv_machine Run.keyValues
theorem stores : Stores := Run.stores_of Run.walks Run.machv_machine Run.keyValues
theorem shows : Shows := Run.shows_of Run.walks Run.machv_machine Run.keyValues

theorem universal : Universal := universal'

theorem all : All := ⟨kits, takes, refuses, bars, starts, dealt, stores, shows, hides, universal, hides_past⟩
end MoulinMajority.ByteMove.Wit
