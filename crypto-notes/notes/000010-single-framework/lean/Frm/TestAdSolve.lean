import Frm.TestBox
import Frm.AdField
import Frm.AdExtQuad
import Frm.AdPadSum
/-! Tests of the solver for linear systems, of uniform dealers and of the algebra under the theorems on adaptive corruption. -/
namespace Frm.Test.AdSolve
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Ad Frm.Ad.Eng

abbrev F := Zp 7

/-- Elimination modulo 7 solves a full system, sets a free unknown to 0 and reads a missing coefficient as 0. -/
theorem gauss_values : gauss 2 [([2, 1], (4 : F)), ([3, 3], 2)] = [1, 2] ∧ gauss 2 [([0, 2], (6 : F))] = [0, 3] ∧
    gauss 3 [([0, 1, 1], (5 : F)), ([2, 0, 1], 5), ([1, 1, 0], 3)] = [1, 2, 3] ∧ gauss 1 [([], (3 : F)), ([2], 4)] = [2] ∧
    clear ([2, 1], (3 : F)) ([4, 5], 1) = ([3], 2) ∧ clear ([2, 1], (3 : F)) ([], 5) = ([], 5) ∧ clear ([], (3 : F)) ([2], 5) = ([], 5) := by
  decide

/-- The solver finds records in F × F from two maps into F × F, and leaves the records above m at 0. -/
theorem solveK_values :
    let φ (v : Nat → F × F) : F × F := ((v 0).1 + (v 1).1, (v 0).2 + (v 1).2)
    let ψ (v : Nat → F × F) : F × F := ((v 0).1 + 2 * (v 1).1, (v 0).2 + 2 * (v 1).2)
    [0, 1, 2].map (solveK (K := F) [(1, 0), (0, 3)] [Prod.fst, Prod.snd] 2 [(φ, (4, 6)), (ψ, (0, 3))]) = [(1, 2), (3, 4), (0, 0)] := by
  decide +kernel

/-- Choice gives a common preimage if there is one, and the default otherwise. -/
theorem byChoice_values : [0, 1].map (byChoice 9 [((· 0), 5), ((· 1), 6)]) = [5, 6] ∧ byChoice 9 [((· 0), 5), ((· 0), 6)] 0 = 9 := by
  constructor <;> unfold byChoice <;> split
  · next h => have := Classical.choose_spec h; simp at this; simp [this]
  · next h => exact absurd ⟨(· + 5), by simp⟩ h
  · next h => obtain ⟨y, h⟩ := h; simp at h; omega
  · rfl

/-- The dealer draws d coefficients for each record below m and leaves the other records at 0. -/
theorem uniform_values : ((uniform [(0 : Int), 1] (fun i : Nat => (i : Int)) 1 2).map fun u => [u 0 3, u 1 3, u 2 3]).atoms =
      [([0, 0, 0], 1 / 4), ([0, 3, 0], 1 / 4), ([3, 0, 0], 1 / 4), ([3, 3, 0], 1 / 4)] ∧
    ((uniform [(0 : Int), 1] (fun i : Nat => (i : Int)) 2 1).map fun u => [u 0 3, u 1 3]).atoms =
      [([0, 0], 1 / 4), ([9, 0], 1 / 4), ([3, 0], 1 / 4), ([12, 0], 1 / 4)] := by
  decide +kernel

/-- A lifted source embeds the values and passes on the public data, the state and the calls of the adversary. -/
theorem lift_src : Says ((⟨(· + 1000), (2 * ·), (· / 2), fun φ v => 2 * φ (v · - 1000), by omega⟩ : Ext.Lift Nat Nat Nat Nat).src drift)
      [hon (1, 1) none, hon (2, 1) (some (2, 1011)), adv () 2] ∧
    ¬ ∃ E : Ext.Lift Nat Nat Nat Nat, E.ω = (· / 2) ∧ E.π = (2 * ·) := by
  refine ⟨by steps [drift], ?_⟩
  rintro ⟨⟨_, _, _, _, h⟩, rfl, rfl⟩; exact absurd (h 1) (by decide)

/-- The map and the matrices are those of a basis of F over itself. -/
def IsBasis (un : (Unit → F) → F) (c : F → Unit → Unit → F) : Prop := ∃ B : Ext.Basis F F Unit, B.un = un ∧ B.c = c

/-- Refused are a map that does not add, one that is not injective, and matrices that do not multiply. -/
theorem basis_sides : IsBasis (fun v => 3 * v ()) (fun r _ _ => r) ∧ ¬ IsBasis (fun v => v () * v () * v () * v () * v ()) (fun r _ _ => r * r * r * r * r) ∧
    ¬ IsBasis (fun _ => 0) (fun r _ _ => r) ∧ ¬ IsBasis (· ()) fun _ _ _ => 1 := by
  refine ⟨⟨⟨_, _, (), fun a b => by grind, fun a b h => funext fun () => ?_, fun r v => ?_⟩, rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact (by decide : ∀ x ∈ univ F, ∀ y ∈ univ F, 3 * x = 3 * y → x = y) _ (mem_univ _) _ (mem_univ _) h
  · show 3 * (r * v () + 0) = r * (3 * v ()); grind
  all_goals rintro ⟨⟨_, _, _, a, b, c⟩, rfl, rfl⟩
  · exact absurd (a (fun _ => 1) fun _ => 1) (by decide)
  · exact absurd (congrFun (b (fun _ => 0) (fun _ => 1) rfl) ()) (by decide)
  · exact absurd (c 2 fun _ => 1) (by decide)

/-- Over the field with t² = 3, the element 5 has the coordinates 5, 0, and (2 + t) (1 + 4 t) = 2 t. -/
theorem over_values :
    let B := Ext.Quad.basis (0 : F) 3
    let M := Ext.instModOver B (X := F)
    let x (k : Fin 2) : F := if k = 0 then 1 else 4
    (Ext.emb F B (5 : F) 0 = 5 ∧ Ext.emb F B (5 : F) 1 = 0) ∧
      [M.smul ⟨2, 1⟩ x, M.add x (M.smul ⟨0, 1⟩ x), M.zero].map (fun v => (v 0, v 1)) = [(0, 2), (6, 5), (0, 0)] :=
  ⟨⟨ite_eq_left rfl, ite_eq_right (by decide)⟩, by decide⟩

/-- A module is a group under addition with integer multiples, and so are functions into it. -/
theorem group_values :
    let M := @Sum.instIntModuleForall_frm Bool _ (Sum.ofMod F (F × F))
    let a (b : Bool) : F × F := if b then (1, 2) else (3, 4)
    let c (_ : Bool) : F × F := (5, 5)
    [M.add a c, M.sub a c, M.neg a, M.nsmul.smul 3 a, M.zsmul.smul (-2) a, M.zero].map (fun f => (f true, f false)) =
      [((6, 0), (1, 2)), ((3, 4), (5, 6)), ((6, 5), (4, 3)), ((3, 6), (2, 5)), ((5, 3), (1, 6)), ((0, 0), (0, 0))] := by
  decide

end Frm.Test.AdSolve
