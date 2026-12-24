import Ml87.Glaze.Centred.JointTest.Proof.CosetMoment
import Ml87.Glaze.Common.Tools.Norm
-- A copy of `Glaze.Centred.JointTest.Witness.ToyTools` at the constants of ML-DSA-87.
-- Facts from `Common.Smoothing.Proof.Image`, `Common.Tools.Norm` and `JointTest.Proof.CosetMoment`, at the constants of ML-DSA-87.
/-! # Small facts for the toy: wider widths, short keys and independent pairs -/
namespace Common
theorem Smoothing.Even.mono {ε s1 s2 t1 t2 : ℝ} {A : Mat} (h : Smoothing.Even ε s1 s2 A) (h1 : s1 ≤ t1) (h2 : s2 ≤ t2) :
    Smoothing.Even ε t1 t2 A := fun w u a b => h w u (fun i => h1.trans (a i)) fun i => h2.trans (b i)
/-- A key of ML-DSA-87 has no coefficient above 2 in size. -/
theorem Stock.key_short {s : Pair} (hs : s ∈ Stock.key.support) : size s.1 ≤ 2 ∧ size s.2 ≤ 2 := by
  have box n (v : Vec n ℤ) (hv : v ∈ (boxInt n (-2) 4).support) : size v ≤ 2 := by
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    exact size_le_iff_abs.2 fun i => by have := (x i).isLt; rw [abs_le]; constructor <;> push_cast <;> omega
  obtain ⟨u, hu, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
  obtain ⟨v, hv, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
  rw [(PMF.mem_support_pure_iff _ _).1 hs]
  exact ⟨box _ _ hu, box _ _ hv⟩
end Common

namespace JointTest.Proof
open Common Classical
open Finset hiding image
open scoped ENNReal
variable {β γ δ ι : Type} [Fintype ι]
theorem indep_map (p : ι → PMF β) (f : β → γ) : (indep p).map (fun d i => f (d i)) = indep fun i => (p i).map f := by
  ext x
  have e (d : ι → β) : ind ((fun i => f (d i)) = x) = ∏ i, ind (f (d i) = x i) := by
    by_cases h : (fun i => f (d i)) = x
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [ind_neg h, prod_eq_zero (mem_univ i) (ind_neg hi)]
  rw [← mean_ind_eq, mean_map, indep_apply]
  simp only [e]
  rw [mean_indep_prod p fun i b => ind (f b = x i)]
  exact prod_congr rfl fun i _ => by rw [← mean_ind_eq, mean_map]
/-- Independent pairs, read through their first parts and one function of their second parts. -/
theorem map_pairs (r : ι → PMF (β × γ)) (g : (ι → γ) → δ) (w : ι → β) (v : δ) :
    (indep r).map (fun d => (fun i => (d i).1, g fun i => (d i).2)) (w, v) = ∑' n : ι → γ, (∏ i, r i (w i, n i)) * ind (g n = v) := by
  rw [← mean_ind_eq, mean_map, mean, ← (Equiv.arrowProdEquivProdArrow ι (fun _ => β) fun _ => γ).symm.tsum_eq, ENNReal.tsum_prod',
    tsum_eq_single w]
  · exact tsum_congr fun n => by rw [indep_apply]; exact congrArg _ (ind_congr (by simp [Equiv.arrowProdEquivProdArrow]))
  · intro w' h
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    rw [ind_neg fun e => h (congrArg Prod.fst e), mul_zero]
end JointTest.Proof
