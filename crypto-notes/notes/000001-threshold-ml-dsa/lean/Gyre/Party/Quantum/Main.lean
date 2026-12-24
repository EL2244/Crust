import Gyre.Party.Quantum.Proof.Top
import Gyre.Party.Quantum.Proof.SeedAll
import Gyre.Party.Quantum.Proof.Stays
import Gyre.Party.Quantum.Proof.Sized
/-! # The party on bytes against quantum queries: the theorems -/
namespace Gyre.Party.Lifted.Main

theorem seedsBy : Drawn.SeedsBy := Seeds.Lifted.seedsBy
theorem translatesBy : TranslatesBy := Lifted.translatesBy
theorem passes : Passes := Lifted.passes
theorem byRules : ByRules := byRules_of seedsBy
theorem againstQuantum : AgainstQuantum := againstQuantum_of byRules
theorem tables : Tables := Lifted.tables
theorem staysQuantum : StaysQuantum := Lifted.staysQuantum
theorem joins : Joins := Lifted.joins
theorem sized : Sized := Lifted.sized
end Gyre.Party.Lifted.Main
