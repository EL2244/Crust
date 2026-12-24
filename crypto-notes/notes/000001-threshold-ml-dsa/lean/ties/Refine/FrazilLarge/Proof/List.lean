import Refine.FrazilLarge.Proof.List.Start
import Refine.FrazilLarge.Proof.List.Release
import Refine.FrazilLarge.Proof.List.Number
import Refine.FrazilLarge.Proof.Profile
import Refine.FrazilLarge.Proof.View
import Refine.FrazilLarge.Proof.Stock
import Refine.LargeEngine.Proof.Keys
import Refine.LargeEngine.Proof.Laws
import Refine.LargeEngine.Proof.Points
import Refine.LargeEngine.Proof.Copies
namespace Refine.FrazilLarge
open Refine.SeedEngine Refine.LargeEngine Refine.FrazilLarge.Lists

theorem Lists.given (W : Words64) : Given := ⟨W, rows_holds, parts_holds, sets_holds, digests_holds, weights_holds, points_holds, items_holds,
  stocks_holds, derives_holds, Proof.lawful_holds, Proof.onPoints_holds, Proof.copies_holds⟩

theorem signers_holds [X : frazil.Ext] : Signers := ⟨opened_inj, holds_eq, fun hX => have := given hX.words
  ⟨new_spec hX picks_holds, fun s => ⟨load_spec s, fun r a k hs => point_spec s hs r a k⟩⟩⟩
theorem starts_holds [X : frazil.Ext] : Starts := fun hX => have := given hX.words; start_spec hX
theorem numbers_holds [X : frazil.Ext] : Numbers := fun hX => have := given hX.words; number_spec picks_holds hX
theorem releases_holds [X : frazil.Ext] : Releases := fun hX s l b out hs hl ho => have := given hX.words
  ⟨release_spec s hs l b out hl ho, next_spec s hs l b out hl ho, fun i => shown_spec s l i b⟩
theorem turns_holds : Turns := turns

end Refine.FrazilLarge
