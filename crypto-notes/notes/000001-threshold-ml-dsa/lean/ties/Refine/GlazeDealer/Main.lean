import Refine.GlazeDealer.Proof.Game
import Refine.GlazeDealer.Proof.Signs
/-! # The tops of the tie of Glaze's dealer -/
namespace Refine.Glaze.Dealer.Main
theorem groups : Groups := ⟨groupsPlain, groupsListed, publics⟩
theorem calls : Calls := ⟨entries_holds, assembles, deals, dealsListed⟩
theorem keys : Keys := ⟨assembledKeys, dealtKeys, sums, entriesLoad, listedLoad, feeds,
  fun _ _ _ R F k hk => ⟨R.own k hk, F.2 k hk⟩⟩
theorem signing : Signs := signs
theorem besideGame : InGame := inGame
end Refine.Glaze.Dealer.Main
