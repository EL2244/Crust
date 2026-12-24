import Aggregate.Proof.Bounds
import Aggregate.Proof.Module
/-! # The bounds for ML-DSA-65 and the digest over a module -/
noncomputable section
namespace Aggregate
open Classical Common Finset Fips204 Digest Form

variable (X : Xof) (b : Bound) (U n : ℕ) (ε : ℕ → ℝ)

theorem flatBound_proof : FlatBound X b U n ε := by
  intro S sigs A hrel hext hA
  have h1 := (Proof.flat A.machine : Flat (mldsa65 X b) (flatForm X b S sigs) U A.machine)
    (flatForm_faithful X b S sigs hrel)
  have h2 := (Proof.extraction : Extraction (mldsa65 X b) Unit (noDigest Bytes) (flatForm X b S sigs) U) A n ε hext hA
  exact le_trans h1 (add_le_add h2 le_rfl)

variable (Addr : Type) [Fintype Addr]

theorem flatDigestBound_proof : FlatDigestBound Addr X b U n ε := by
  intro addr S A hrel hsnd hA
  have h1 := (Proof.flatDigest A.machine : FlatDigest (mldsa65 X b) Addr (moduleDigest Addr) (shownForm X b addr S) U
    A.machine) addr (fun _ _ => rfl) (fun _ _ _ _ => rfl) ⊤ moduleBinds_proof (shownForm_faithful X b addr S hrel)
  simp only [wide_top, add_zero] at h1 ⊢
  refine h1.trans ?_
  calc _ ≤ ∑ u : Fin U, (mlwe (tester A.machine (fun pk => addr (pk u)) (· = u) ⊤) +
          (mldsa65 X b).euf .closed (forger A.machine (fun pk => addr (pk u)) (· = u) u) + ε n) := by
        refine sum_le_sum fun u _ => ?_
        gcongr
        · exact moduleHides_proof _
        · exact (Proof.soundness : Soundness (mldsa65 X b) Addr (moduleDigest Addr) (shownForm X b addr S) U) A n ε _ hsnd hA
    _ = _ := by rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]; rfl

theorem twoLayerBound_proof : TwoLayerBound Addr X b U n ε := by
  intro addr F A hplace hext hA
  have h1 := (Proof.twoLayer A.machine : TwoLayer (mldsa65 X b) Addr (moduleDigest Addr) F U A.machine) addr hplace
  have h2 := (Proof.extraction : Extraction (mldsa65 X b) Addr (moduleDigest Addr) F U) A n ε hext hA
  dsimp only at h1 ⊢
  refine h1.trans (add_le_add h2 (sum_le_sum fun u _ => ?_))
  gcongr
  all_goals first | exact moduleHides_proof _ | exact le_rfl

theorem byPositionBound_proof : ByPositionBound Addr X b U n ε := by
  intro F A hext hA
  have h1 := (Proof.byPosition A.machine : ByPosition (mldsa65 X b) Addr (moduleDigest Addr) F U A.machine)
  have h2 := (Proof.extraction : Extraction (mldsa65 X b) Addr (moduleDigest Addr) F U) A n ε hext hA
  refine h1.trans (add_le_add h2 (sum_le_sum fun α _ => ?_))
  gcongr
  exact moduleHides_proof _

end Aggregate
