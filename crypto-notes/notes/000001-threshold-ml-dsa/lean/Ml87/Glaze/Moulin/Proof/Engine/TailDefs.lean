import Ml87.Glaze.Moulin.Proof.Engine.FactsCo
-- A copy of `Moulin.Proof.Engine.TailDefs`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Tail
open Classical Finset Real
open scoped ENNReal
open Common (gauss)
variable {ι : Type}

def elems (x : ι × Fin 16384 → ℤ) (a : ι) : O := poly 1 (nth fun i => x (a, i))
theorem co_elems (x : ι × Fin 16384 → ℤ) (a : ι) (i : Fin 16384) : co (elems x a) i = x (a, i) := by
  rw [elems, co_poly, Nat.div_one, Nat.div_one, if_pos ⟨one_dvd _, i.2⟩, nth, dif_pos i.2]
theorem elems_eq (x : ι × Fin 16384 → ℤ) (a : ι) : elems x a = ∑ i : Fin 16384, x (a, i) • Z ^ i.val := by
  rw [elems, poly, Nat.div_one, ← Fin.sum_univ_eq_sum_range fun i => nth (fun i => x (a, i)) i • Z ^ (1 * i)]
  exact sum_congr rfl fun i _ => by rw [nth, dif_pos i.2, one_mul]
theorem elems_co (v : ι → O) : elems (fun j => co (v j.1) j.2) = v :=
  funext fun _ => ext_co fun i hi => co_elems _ _ ⟨i, hi⟩
theorem len2_co [Fintype ι] (v : ι → O) : len2 v = ∑ j : ι × Fin 16384, co (v j.1) j.2 ^ 2 := by
  rw [len2, Fintype.sum_prod_type]
  exact sum_congr rfl fun s _ => (Fin.sum_univ_eq_sum_range (fun i => co (v s) i ^ 2) 16384).symm
def Unit0 (x : O) : Prop := ∃ u, Cong π0 (x * u) 1
end Moulin.Engine.Tail
