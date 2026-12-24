import NistP.Kernel.Points
import NistP.Kernel.Programs
import Isa.Sym.KernelCheck
import Isa.ReachTables
/-! # The places of a contract, for the kernel: by the tables of `Machine/ReachTables.lean` -/
namespace Isa
open NistP

def Contract.inPlacesBy (c : Contract) : List Place := placesOf c.inTable c.inCount
def Contract.outPlacesBy (c : Contract) (n : Nat) : List Place := placesOf c.outTable n
def Contract.tidyAll (c : Contract) (nD n : Nat) : Bool := c.tidyBy c.inTable c.outTable c.inCount nD n

kernelize Contract.inPlacesBy
kernelize Contract.outPlacesBy
kernelize Contract.tidyAll

noncomputable def Contract.inPlaces.k := @Contract.inPlacesBy.k
theorem Contract.inPlaces.k_eq : @Contract.inPlaces.k = @Contract.inPlaces :=
  Contract.inPlacesBy.k_eq.trans (funext fun c => c.inPlaces_eq.symm)

noncomputable def Contract.outPlaces.k := @Contract.outPlacesBy.k
theorem Contract.outPlaces.k_eq : @Contract.outPlaces.k = @Contract.outPlaces :=
  Contract.outPlacesBy.k_eq.trans (funext fun c => funext fun n => (c.outPlaces_eq n).symm)

noncomputable def Contract.tidy.k := @Contract.tidyAll.k
theorem Contract.tidy.k_eq : @Contract.tidy.k = @Contract.tidy :=
  Contract.tidyAll.k_eq.trans (funext fun c => funext fun nD => funext fun n => (c.tidy_eq nD n).symm)

end Isa
