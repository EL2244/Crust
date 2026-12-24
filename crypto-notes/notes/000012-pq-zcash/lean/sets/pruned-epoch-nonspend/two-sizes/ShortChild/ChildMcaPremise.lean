import TowerProofs.ChildMcaCertificate
import ShortChild.ShortChildShapes
namespace TowerProofs.HiddenFolds
theorem hcShort : cert 140 [s1Short, s2Short] s0Short ∧ s0Short.ring 140 := by simp only [cert, Sh.q, Sh.j, Sh.nx, Sh.ring]; decide +kernel
/-- the premise MCA at the short child's three levels -/
theorem mca_hcShort : ∀ u ∈ [s0Short, s1Short, s2Short], MCA ptE (u.t * 2 ^ u.d) u.k u.a u.B := by
  have i : ∀ n ≤ 2 ^ 32, Function.Injective fun x : Fin n => ptE x := fun n l x y e => Fin.ext (om_inj cantor 32 le_rfl _ (by omega) _ (by omega) e)
  simp only [List.forall_mem_cons]
  exact ⟨mca_of 6 46 200 (i _ (by decide)) (by decide +kernel), mca_of 7 118 827 (i _ (by decide)) (by decide +kernel), mca_of 4 172 796 (i _ (by decide)) (by decide +kernel), nofun⟩
#print axioms mca_hcShort
end TowerProofs.HiddenFolds
