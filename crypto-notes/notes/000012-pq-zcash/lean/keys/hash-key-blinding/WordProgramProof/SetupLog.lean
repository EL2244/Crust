import WordProgramProof.AbstractUnforgeability
import WordProgramProof.ProfileTest
/-! The set-up log of the three cids in the function world (stepT's premise on Z). -/
namespace TowerProofs.SlotPrograms
open SliceQuantum ByteImages ByteImages.FTwoLanes ByteImages.FTwoLanes.Im KeccakPrograms.ByteWires FamilyFormats
theorem setT_of {u : List (List TowerField.K × List TowerField.K)} {l : List (OP (List TowerField.K) (List TowerField.K) (List TowerField.K))} (c : ∀ y ∈ u, (y.1.getD 20 0).toNat / 2 ^ 32 % 2 ^ 8 = 0 ∨ 5 < (y.1.getD 20 0).toNat / 2 ^ 32 % 2 ^ 8) (n : u.length ≤ 2 ^ 32)
    (s : ∀ p ∈ l, ∀ y ∈ p.calls KeccakPerm.kL, y ∈ u) (π) (k : π.kf = false) : ∃ Z, (∃ ω, ω ∈ (ro π).con Z) ∧ Z.card ≤ 2 ^ 32 ∧ (∀ e ∈ Z, kind π e.1 = 0 ∨ 5 < kind π e.1) ∧ ∀ p ∈ l, p.Runs (onL (prim π (· ∈ Z))) (p.run KeccakPerm.kL) := by
  obtain ⟨Z, x1, x2, x3, x⟩ := setT (π := π) KeccakPerm.f (u.map fun y i => y.1.getD i 0) (List.forall_mem_map.mpr fun y m => by rw [kind, FamilyFormats.TL, k]; exact c y m)
  refine ⟨Z, x1, x2.trans (by rwa [List.length_map]), x3, fun p m => OP.runs_of_calls KeccakPerm.kL _ fun y a => ?_⟩
  have e : Bt.RealK (fun i => y.1.getD i 0, fun i => y.2.getD i 0) := by rw [OP.calls_fn _ _ y a]; exact KeccakPerm.kL_f _
  have := x _ (List.mem_map_of_mem (s p m y a)); rwa [← show _ = KeccakPerm.f _ from e] at this
attribute [local irreducible] cdP crP FTwoLanes.ky asc OP.calls KeccakPerm.kL in
theorem setR_T {b I} (h : setR b I = true) (π) (k : π.kf = false) : ∃ Z, (∃ ω, ω ∈ (ro π).con Z) ∧ Z.card ≤ 2 ^ 32 ∧ (∀ e ∈ Z, kind π e.1 = 0 ∨ 5 < kind π e.1) ∧ ∀ p ∈ [cdP I 0, cdP I 1, crP b], p.Runs (onL (prim π (· ∈ Z))) (p.run KeccakPerm.kL) := by
  simp only [setR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, OP.callT_eq, List.append_nil] at h
  refine setT_of h.1.1.1 h.2 (fun p l y m => ?_) π k
  simp only [List.mem_cons, List.not_mem_nil, or_false] at l; rcases l with rfl | rfl | rfl <;> simp [m]
#print axioms setR_T
end TowerProofs.SlotPrograms
