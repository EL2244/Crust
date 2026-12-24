import Frm.ConWit
import Frm.LssParity
import Frm.AdWallAllInst
namespace Frm
open Arith

/-- The points 1, 2, 3 of the field with seven elements meet each form of the premise on points. -/
theorem points_seven : let pt : Fin 3 → Zp 7 := fun i => Fin.ofNat 7 (i + 1)
    Con.Points pt ∧ Ad.Eng.All.Points pt ∧ Lss.Points pt (fun i => (pt i)⁻¹) [0, 1, 2] ∧ Distinct pt [0, 1, 2] := by
  intro pt
  have z : ∀ i, pt i ≠ 0 := show ∀ i : Fin 3, Fin.ofNat 7 (i + 1) ≠ (0 : Fin 7) by decide
  have j : ∀ i j, pt i = pt j → i = j := show ∀ i j : Fin 3, (Fin.ofNat 7 (i + 1) : Fin 7) = Fin.ofNat 7 (j + 1) → i = j by decide
  exact ⟨⟨z, j⟩, ⟨z, fun a b n e => n (j a b e)⟩, ⟨fun i => by have := z i; grind, by decide, fun a _ b _ => j a b⟩,
    show (List.map (fun i : Fin 3 => (Fin.ofNat 7 (i + 1) : Fin 7)) [0, 1, 2]).Nodup by decide⟩

end Frm
