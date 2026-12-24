import MoulinMajority.Counted.Proof.Programs.Plan
namespace MoulinMajority.Counted.Forgery
open MoulinMajority.Counted.Programs
def relayPrices : Prices4 where
  move := ⟨2 ^ 46 + 2 ^ 11, 32, 1, 0, 0, 0⟩
  «show» := ⟨5916000000000, 0, 0, 0, 152, 0⟩
  sec := ⟨39171000000, 0, 0, 0, 1, 0⟩
  ora := ⟨33 * 2 ^ 28, 267, 0, 0, 0, 2⟩
def relayStart : Price := ⟨2 ^ 96 + 2 ^ 94, 4, 0, 0, 0, 0⟩
def relaySeat : Price := ⟨2 ^ 16, 4, 0, 0, 0, 0⟩
end MoulinMajority.Counted.Forgery
