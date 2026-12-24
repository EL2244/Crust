import Fips204.Proof.Ring
import LowerBounds.Reductions.Statement.Rounding
/-! # Proofs of the facts on rounding, and the algebra of the flat model -/
noncomputable section
namespace LowerBounds.Reductions
open Common Finset Fips204.Ntt
open Fips204 (elt_scale ringMul_eq)
variable {n : ℕ}

theorem elt_ext {S : Type} {v w : Vec n S} (h : ∀ j, elt v j = elt w j) : v = w := funext fun i => by
  have := congrFun (h i.divNat) i.modNat
  simpa only [elt, pair_div_mod] using this
theorem ntt_add (a c : Fin 256 → Fq) : ntt (a + c) = ntt a + ntt c := funext fun k => by
  simp [ntt, add_mul, sum_add_distrib]
theorem ntt_scale (c : Fin 256 → ℤ) (v : Vec n Fq) (j : Fin n) :
    ntt (elt (scale c v) j) = ntt (fun k => (c k : Fq)) * ntt (elt v j) := by
  rw [elt_scale, ← ringMul_eq, carries]
theorem app_add (A : Mat) (v w : Vec 5 Fq) : A.app (v + w) = A.app v + A.app w := by
  funext i; simp [Mat.app, ringMul, mul_add, sum_add_distrib]
theorem app_smul (A : Mat) (a : Fq) (v : Vec 5 Fq) : A.app (a • v) = a • A.app v := by
  funext i; simp [Mat.app, ringMul, mul_sum, mul_left_comm]
theorem scale_add (c : Fin 256 → ℤ) (v w : Vec n Fq) : scale c (v + w) = scale c v + scale c w := by
  funext i; simp [scale, ringMul, mul_add, sum_add_distrib]
theorem scale_sub (c : Fin 256 → ℤ) (v w : Vec n Fq) : scale c (v - w) = scale c v - scale c w := by
  funext i; simp [scale, ringMul, mul_sub, sum_sub_distrib]
theorem app_scale (A : Mat) (c : Fin 256 → ℤ) (v : Vec 5 Fq) : A.app (scale c v) = scale c (A.app v) := by
  refine elt_ext fun r => ntt_injective ?_
  rw [ntt_app, ntt_scale, ntt_app, mul_sum]
  exact sum_congr rfl fun j _ => by rw [ntt_scale, mul_left_comm]

theorem openCommitmentShowsKey : OpenCommitmentShowsKey := fun A s y c => by
  unfold Common.image; rw [app_add, app_scale, scale_add]; abel

theorem carry_table : ∀ u v : ZMod 16, ∀ e : Fin 3,
    hb ((u.val * 523776 + e.val * 200000 : ℕ) - 200000 : Fq) = u ∧
    hb ((v.val * 523776 + e.val * 200000 : ℕ) - 200000 : Fq) = v ∧
    hb (((u.val * 523776 + e.val * 200000 : ℕ) - 200000 : Fq) + ((v.val * 523776 + e.val * 200000 : ℕ) - 200000 : Fq)) =
      u + v + ((e.val : ZMod 16) - 1) := by
  decide +kernel

theorem carryInEachCell : CarryInEachCell := fun u v e he => by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, ((k.val : ZMod 16) - 1) = e := by
    rcases he with rfl | rfl | rfl
    exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  have := carry_table u v k
  rw [hk] at this
  exact ⟨_, _, this⟩

theorem highBitsNotAdditive : HighBitsNotAdditive := fun ⟨f, hf⟩ => by
  obtain ⟨a, b, ha, hb', h⟩ := carryInEachCell 0 0 0 (by simp)
  obtain ⟨a', b', ha', hb'', h'⟩ := carryInEachCell 0 0 1 (by simp)
  rw [hf, ha, hb'] at h
  rw [hf, ha', hb'', h] at h'
  exact absurd h' (by decide)

end LowerBounds.Reductions
