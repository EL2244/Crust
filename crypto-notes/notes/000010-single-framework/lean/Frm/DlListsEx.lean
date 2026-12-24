import Frm.ArrWorld
import Frm.LssTagInst
namespace Frm.Dl
open Lean.Grind Frm.Arr
variable {F X O : Type} [Field F] [Mod F O] {uK : List F} {uX : List X} {uO : List O}
/-- **The lists that verified sums and tags from dealt keys need exist** for n parties, a finite field, finite values and a finite
nonzero module of opened values, for all lam and N. -/
theorem lists_exist (hK : Lists uK) (hX : Lists uX) (hO : Lists uO) {v : O} (hv : v ≠ 0) (n lam N : Nat) :
    (∃ U : Mac.Vs.Lists (Fin (n + 1)) F X O lam N, U.fld = uK ∧ ∃ w : List (Fin lam → Unit → O), Tag.Full F U.pts U.fld w) ∧
    ∃ w : List (Fin lam → Fin (n + 1) → O), Tag.Full F (List.finRange (n + 1)) uK w := by
  have p : (List.finRange (n + 1)).Nodup ∧ ∀ i, i ∈ List.finRange (n + 1) := ⟨List.nodup_finRange _, List.mem_finRange⟩
  obtain ⟨_, x1⟩ := lists_fun hX.2 lam
  obtain ⟨_, x2⟩ := lists_fun x1.2 (n + 1)
  obtain ⟨_, x3⟩ := lists_prod hX.2 x2.2
  obtain ⟨_, x4⟩ := lists_fun x2.2 N
  obtain ⟨_, o1⟩ := lists_fun hO.2 lam
  obtain ⟨_, o2⟩ := lists_fun o1.2 (n + 1)
  obtain ⟨_, o3⟩ := lists_prod hO.2 o2.2
  obtain ⟨_, o4⟩ := lists_fun hO.2 (n + 1)
  obtain ⟨_, o5⟩ := lists_fun o4.2 lam
  obtain ⟨u, a, b⟩ := Skel.exists_cover (uO.map fun y (_ : Unit) => y)
  obtain ⟨_, o6⟩ := lists_fun (u := u) (fun x => b x (List.mem_map.2 ⟨x (), hO.2 _, rfl⟩)) lam
  exact ⟨⟨⟨_, uK, _, _, _, p, hK, x3, x4, o3⟩, rfl, _, p, hK, o6, fun _ => v, fun e => hv (congrFun e ())⟩,
    _, p, hK, o5, fun _ => v, fun e => hv (congrFun e 0)⟩
end Frm.Dl
