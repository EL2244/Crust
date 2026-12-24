import Gyre.Party.Many.Quantum.Proof.Total
import Gyre.Party.Many.Quantum.Proof.Stays
import Gyre.Party.Many.Main
import Gyre.Band.Records.Quantum.Main
/-! # The party on bytes with many records and resharing, against quantum queries: the theorems -/
namespace Gyre.Party.Many.Lifted.Main

theorem translatesBy : TranslatesBy := Lifted.translatesBy
theorem passes : Passes := Lifted.passes
theorem reads : Reads := Lifted.reads
theorem byRules : ByRules :=
  byRules_of Records.Typed.Lifted.Main.hides Records.Typed.Lifted.Main.byRules Band.Records.Lifted.Main.byRules Many.Main.seedsBy
theorem againstQuantum : AgainstQuantum := againstQuantum_of byRules
theorem tables : Tables := Lifted.tables
theorem staysQuantum : StaysQuantum := Lifted.staysQuantum
theorem joins : Joins := Lifted.joins
theorem byCircuits : ByCircuits := byCircuits_of Records.Typed.Lifted.Main.joins Band.Records.Lifted.Main.joins
theorem sized : Sized := Lifted.sized
theorem total : Total :=
  total_of Records.Typed.Lifted.Main.hides Records.Typed.Lifted.Main.byRules Band.Records.Lifted.Main.byRules againstQuantum
theorem large : Large := Lifted.large
theorem countSizes : CountSizes := Lifted.countSizes
end Gyre.Party.Many.Lifted.Main
