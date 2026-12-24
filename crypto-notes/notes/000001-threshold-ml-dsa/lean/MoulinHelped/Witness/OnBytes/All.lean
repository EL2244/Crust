import MoulinHelped.Witness.OnBytes.MachVTop
import MoulinHelped.Witness.OnBytes.RunBytesAll
import MoulinHelped.Witness.OnBytes.RunScriptAll
import MoulinHelped.Witness.OnBytes.RunWalkAll
import MoulinHelped.Witness.OnBytes.Starts
import MoulinHelped.Witness.OnBytes.Stop
import MoulinHelped.Witness.OnBytes.Uni
noncomputable section
namespace MoulinHelped.ByteMove.Wit

theorem dealt : Dealt := Run.dealt_of Run.walks Run.machv_machine Run.keyValues
theorem stores : Stores := Run.stores_of Run.walks Run.machv_machine Run.keyValues
theorem shows : Shows := Run.shows_of Run.walks Run.machv_machine Run.keyValues

theorem universal : Universal := universal'

theorem all : All := ⟨kits, takes, refuses, bars, starts, dealt, stores, shows, hides, universal, hides_past⟩
end MoulinHelped.ByteMove.Wit
