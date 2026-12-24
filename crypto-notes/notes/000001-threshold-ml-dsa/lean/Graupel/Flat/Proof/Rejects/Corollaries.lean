import Graupel.Flat.Proof.Rejects.Blocks
import Graupel.Witness.Bound
import Graupel.Ending.Main
/-! # Flat Graupel: the bound rises with each term, so upper bounds on the terms may be put in -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Threshold
variable {x : Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}

theorem bound_mono {n ε a b b' c c' : ℝ} (n0 : 0 ≤ n) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (hb : b ≤ b') (hc : c ≤ c') :
    bound n ε a b c ≤ bound n ε a b' c' := by
  obtain ⟨r0, r⟩ := Sizes.rejection_mono c0 hc
  unfold bound; gcongr
theorem unforgeableWith (u : Unforgeable) (f : ∀ B, World.rom.nma65 true B ≤ y B)
    (g : ∀ (E : Evaluator) (F : Primitives E) T N C A qH M, Bounded F T N A qH M →
      advGenerator F T N C A ≤ x ((Signer.toBlocks caps).run (tableless F T N C A) ())) :
    UnforgeableWith x y := fun E F T N C ε A qH M tn n c e ok b => by
  have pos : 0 ≤ advOpening F T N C A ∧ 0 ≤ advCircular F T N C A ∧ 0 ≤ advGenerator F T N C A ∧ 0 ≤ advLast F T N C A ∧
      0 ≤ advLock F T N C A ∧ 0 ≤ advUnlock F T N C A :=
    ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, sum_nonneg fun _ _ => abs_nonneg _, abs_nonneg _⟩
  have two : (0 : ℝ) ≤ 2 ^ (1.21 : ℝ) := by positivity
  have gen := g E F T N C A qH M b
  refine (u E F T N C ε A qH M tn n c e ok b).trans (bound_mono (by unfold calls; positivity) ?_
    (mul_nonneg two ENNReal.toReal_nonneg) ?_ (mul_le_mul_of_nonneg_left (f _) two))
  · obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pos
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg p1 p2) p3) p4) p5) (mul_nonneg (by norm_num) p6)
  · unfold machinery staying; linarith
theorem generator_le (c : Costs) (E : Evaluator) (F : Primitives E) (T N C A qH M) (b : Bounded F T N A qH M) :
    advGenerator F T N C A ≤ Blocks.advLwe ((Signer.toBlocks caps).run (tableless F T N C A) ()) :=
  Blocks.advantage_le (c E F T N C A qH M b).2.2.2.1
theorem fromLwe (u : Unforgeable) (c : Costs) : FromLwe := unforgeableWith u (fun _ => le_rfl) (generator_le c)
theorem fromLattices (u : Unforgeable) : FromLattices := unforgeableWith u Ending.toLattices fun _ _ _ _ _ _ _ _ _ => le_rfl
theorem fromLweAndLattices (u : Unforgeable) (c : Costs) : FromLweAndLattices :=
  unforgeableWith u Ending.toLattices (generator_le c)
end Graupel.Flat
