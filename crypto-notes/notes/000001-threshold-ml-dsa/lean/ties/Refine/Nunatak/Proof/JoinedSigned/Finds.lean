import Refine.Nunatak.Proof.JoinedSigned.Mean
/-! # The finder of collisions, and a bound under all signing keys -/
noncomputable section
namespace Refine.Nunatak.Joined.Signed
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function MeasureTheory
open Refine.Nunatak.Keygen (read64)
open Refine.Nunatak.Keygen.Bound (hashed)
open Refine.Nunatak.Wire (world)

theorem above_le {B : Keygen.Hashes} {f g : Keygen.Game.Tables B × Whole.Tables → ℝ} (h : ∀ T, f T ≤ g T) (one : ∀ T, g T ≤ 1) :
    above f ≤ above g := by
  unfold above
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ?_ (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le _ fun T => ?_)))) ?_
  · simp
  · simpa using one T
  · exact le_iInf fun u => le_iInf fun m => le_iInf fun b => iInf_le_of_le u (iInf_le_of_le m (iInf_le _ fun T =>
      (ENNReal.ofReal_le_ofReal (h T)).trans (b T)))
theorem finds : Finds := fun B Γ C D c enc J strong A => by
  refine above_le (fun T => ?_) fun _ => Env.pr_le_one _ _
  have e : collision world.env (fun x => pure (read64 (B.sha x))) (finder C D T c enc J strong A) =
      world.env.Pr ((fun r => (colliding B r).1 ≠ (colliding B r).2 ∧ read64 (B.sha (colliding B r).1) = read64 (B.sha (colliding B r).2)) <$>
        game C D T c enc J strong A) := by
    unfold collision finder
    congr 1
    generalize game C D T c enc J strong A = p
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
    | ask x k ih => exact x.elim
  rw [e]
  refine Env.pr_mono_map world.env _ ?_
  rintro r - ⟨x, hx, t, ht, i, -, ne, eq⟩
  unfold colliding
  generalize hf : List.find? _ _ = o
  cases o with
  | some y => simpa using List.find?_some hf
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    have := hf (x, hashed B r.2.1 t.note i)
      (List.mem_product.mpr ⟨hx, List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩⟩)
    simp [ne, eq] at this
theorem uniform : Uniform := fun B Γ C D c enc J strong A ε h0 h => by
  unfold unsigned
  refine ENNReal.toReal_le_of_le_ofReal h0 ?_
  unfold mean
  calc _ ≤ ∑' x, world.env.law (pairsOf Γ c) x * ENNReal.ofReal ε := by
        refine ENNReal.tsum_le_tsum fun ks => ?_
        by_cases m : ks ∈ (world.env.law (pairsOf Γ c)).support
        · gcongr
          dsimp only
          split
          · exact ENNReal.ofReal_le_ofReal (h ks m ‹_›)
          · exact zero_le
        · rw [not_not.1 (mt (PMF.mem_support_iff _ _).2 m), zero_mul, zero_mul]
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Refine.Nunatak.Joined.Signed
