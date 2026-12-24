import Refine.LargeEngine.Proof.Side.Level
import Refine.LargeEngine.Proof.Side.Take
import Refine.LargeEngine.Proof.Side.Form
import Refine.LargeEngine.Proof.Side.End
import Refine.LargeEngine.Proof.Side.New
/-! # The check in one ring -/
namespace Refine.LargeEngine
open Sides

theorem onSide_holds : OnSide := fun C _ _ _ _ _ _ _ _ hP hd hs hm ht hr =>
  have c : Scene _ _ _ _ _ _ := ⟨hP, hd, hs, hm, ht, hr⟩
  ⟨side_new_spec C c, fun _ _ l _ h s => ⟨side_level_spec C c h l s,
    fun hl e a v g y => take_level_spec C c h l { s with kept := fun _ => s.kept e } hl a v g y, side_form_spec C c h,
    open_spec C h (s.entries.1 ▸ s.entries.2.1), blind_spec C c h s, fun a v b w => passes_spec C h a b v w⟩⟩

end Refine.LargeEngine
