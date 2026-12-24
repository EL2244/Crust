import OutsideTables.Proof.Ideal.Vault
import OutsideTables.Proof.Ideal.Adapt

/-! # The theorem over the ideal steps, from the rules of use -/
noncomputable section
namespace OutsideTables.Ideal
open Common Common.KeyOnly
open MoulinCores (bits costs_iff)

theorem forger_eq {p : Profile} (C Cs Q) (A : Adversary p (Bytes × Sig)) :
    toNma (MoulinTables.bare p.helpers) (Prod.fst <$> adapted C Cs Q A) = forger C Cs Q A := by
  funext k; rw [forger, adapted, Functor.map_map]
theorem unforgeable_of (use : OneUse) (keeps : StepKeeps) : Unforgeable := by
  intro p C Cs Q A h m ok hQ calls
  obtain ⟨c1, c2⟩ := stepCounts p C Cs Q A h m calls
  have := stepVault p.helpers Q (adapted C Cs Q A) h m ok.1.base hQ (fun H k => keeps p C Cs Q A H k ok) (stepTells p C Cs Q A)
    (costs_iff.1 ((costs_iff.2 c1).le (by omega))) (costs_iff.1 ((costs_iff.2 c2).le (by omega)))
  rw [forger_eq] at this
  rw [add_assoc]
  exact (stepAdapt use p C Cs Q A h m ok calls).trans (add_le_add_right this _)
theorem inNumbers (h₀ : Unforgeable) : InNumbers := by
  intro p C Cs Q A h m a ok hQ calls
  refine (h₀ p C Cs Q A h m ok hQ calls).trans (add_le_add_right ?_ _)
  have y : 0 ≤ endTerm C Cs Q A h m := by
    have := MoulinCores.Join.bits_pos 512
    have : 0 ≤ World.rom.nma65 true (forger C Cs Q A) := ENNReal.toReal_nonneg
    unfold endTerm; positivity
  calc _ ≤ 2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max (endTerm C Cs Q A h m) (bits a)) :=
        mul_le_mul (MoulinTables.Join.factor_le hQ) (MoulinTables.Join.power_le y) (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add two_pos]

end OutsideTables.Ideal
