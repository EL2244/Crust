import MoulinMajority.Model.Task
open Moulin
namespace MoulinMajority
open Finset Shared.Games Moulin.Proof

def halfP : Fp := 8238285127681
def psiP : Fp := 11602859195429
def psiInvP : Fp := 11917613721794
def inv256P : Fp := 16412208652801
def bitF (e : Fp) : Fp := halfP * (1 + e)

end MoulinMajority
