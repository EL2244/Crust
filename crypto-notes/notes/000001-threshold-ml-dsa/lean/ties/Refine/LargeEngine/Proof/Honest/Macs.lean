import Refine.LargeEngine.Statement.Honest
import Refine.SeedEngine.Proof.Setup.Family
/-! # Honest MACs pass -/
noncomputable section
namespace Refine.LargeEngine.Proof.Ends
open Classical Rust Refine.SeedEngine
open large_engine.points (Terms)
open large_engine.keys (Keys)
open Common (Bytes)
open Refine.SeedEngine.Proof.Setup (part_flatMap mem_others flatMap_const_length others_length)
variable {t : Terms} {K : ℕ → Keys} {j v : ℕ}

theorem macOn_length (k : Keys) (use : ℕ) (g : Bytes) (a b : ℕ) : (macOn k use g a b).length = 32 := by
  simp [macOn, short, Refine.Mldsa.read]
theorem macsTo_length (A : Matched t K) (use : ℕ) (g : Bytes) (hj : j < t.n.val) : (macsTo (K j) use g).length = 32 * (t.n.val - 1) := by
  rw [macsTo, flatMap_const_length _ 32 _ fun l _ => macOn_length .., (A j hj).1, (A j hj).2.1, others_length, if_pos hj]
/-- The MAC that j sends toward v is the one that v expects. -/
theorem part_macsTo (A : Matched t K) (use : ℕ) (g : Bytes) (hj : j < t.n.val) (hv : v < t.n.val) (ne : j ≠ v) :
    part j (fun _ => 32) (macsTo (K j) use g) v = macOn (K v) use g j v := by
  rw [macsTo, (A j hj).1, (A j hj).2.1, part_flatMap (fun l _ => macOn_length ..) hv ne.symm]
  simp only [macOn, (A j hj).1, (A j hj).2.1, (A v hv).1, (A v hv).2.1]
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel, (A j hj).2.2 v hv]
theorem sum_toward (A : Matched t K) (use : ℕ) (g : Bytes) (hv : v < t.n.val) :
    sumToward ((List.range t.n.val).map fun j => macsTo (K j) use g) 0 v = macsFrom (K v) use g := by
  rw [sumToward, macsFrom, List.length_map, List.length_range, (A v hv).1, (A v hv).2.1]
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  obtain ⟨hj, ne⟩ := mem_others.1 hj
  rw [List.drop_zero, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range, part_macsTo A use g hj hv ne]

theorem macsPass : MacsPass := by
  intro t K use g _ A
  rw [macSums, if_pos, List.length_map, List.length_range]
  · exact congrArg _ (List.map_congr_left fun v hv => sum_toward A use g (List.mem_range.1 hv))
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    rw [macsTo_length A use g (List.mem_range.1 hj), List.length_map, List.length_range]

end Refine.LargeEngine.Proof.Ends
