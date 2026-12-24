import Frm.RunMore
import Frm.PubMapDef
import Frm.PubDef
namespace Frm
open Comp
variable {Pt Pb L X O A C : Type}

theorem tot_callMap {Q Y α : Type} (q : Q) (f : Y → α) : Tot any anyA ((call q).map f) fun _ => True :=
  (Tot.call (ok := any) (sh := anyA) trivial).map fun _ _ => trivial

namespace Pub
theorem tot_loadAll (i : Pt) : ∀ l, Tot any anyA (loadAll i l : LP Pt Pb L X O Unit) fun _ => True
  | [] => trivial
  | _ :: l => ⟨trivial, fun a _ => by dsimp only; split; exact tot_loadAll i l; trivial⟩
/-- **Input-free openings stop only where their MPC layer stops.** -/
theorem publish_live (Z : Par X O) (B : BoxPar Pt X O) {R : Res (BH Pt (L ⊕ Nat) X O) (BB Pb O) A C} {okA c n}
    (l : Live R any anyA okA c n) : Live ((publish Z B).on R) any anyA (Sum.elim any okA) (Sum.elim (fun _ => 0) c) n :=
  l.on (publish Z B) (fun t q _ => by
    cases q <;> simp only [publish]
    · split; exact tot_callMap _ _; trivial
    · split
      · exact tot_callMap _ _
      · split; exact (tot_loadAll _ _).map fun _ _ => trivial; trivial
    · exact tot_callMap _ _) fun t ⟨i, q⟩ _ => by
    cases q <;> simp only [publish] <;> split
    · exact tot_callMap _ _
    · trivial
    · exact tot_callMap _ _
    · trivial
end Pub

end Frm
