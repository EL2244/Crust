import ExactSeeds.Robust.Statement.JoinClaims
import ExactSeeds.Robust.Proof.TopFigures
import RobustTools.Proof.BatchFigures
/-! # The size of the terms -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Top
open Classical Finset Function Common

theorem residues_le (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] : SeedEngine.residues Λ ≤ Fintype.card Λ := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective _ (IsLocalRing.residue_surjective (R := Λ))

set_option exponentiation.threshold 600 in
theorem size : Size := by
  intro Γ G J l n valid P rings salt seed least sized m cap roots tries all latches _ usual summaries accounts answers
  have batch := RobustTools.Proof.batchBound J.E J.extra J.X l (.inr P) rings salt seed least n.batch 1 le_rfl cap roots tries all latches
  have runs := Robust.Proof.boundSize Γ G (J.runs n) valid sized usual
  obtain ⟨calls, -, -, salts, -⟩ := cap
  have two : 2 ^ 256 ≤ Fintype.card J.E.K.Λ := by
    refine le_trans ?_ (residues_le _)
    rw [P.two]
    rcases rings.1 with rfl | rfl <;> norm_num
  have both : (n.batch.engine J.E).hashes + (n.batch.engine J.E).steps ≤ 2 ^ 128 := by
    refine le_trans ?_ calls
    unfold SeedEngine.Setting.Counts.calls
    nlinarith [Nat.zero_le ((Fintype.card J.E.H + 1) * SeedEngine.parts J.E.deep * (n.batch.engine J.E).steps),
      Nat.zero_le (n.batch.engine J.E).steps]
  have offers : J.offers n ≤ 2 ^ 140 := usual.2.2.2.2.2.1
  have fresh : J.offers n + (n.batch.engine J.E).steps + (n.batch.engine J.E).salts ≤ 2 ^ 141 := by omega
  have asks : n.summaries + n.accounts + n.answers ≤ 2 ^ 129 := by omega
  have c₁ : ((n.summaries + n.accounts + n.answers : ℕ) : ℝ) ≤ 2 ^ 129 := by exact_mod_cast asks
  have c₂ : ((J.offers n + (n.batch.engine J.E).steps + (n.batch.engine J.E).salts : ℕ) : ℝ) ≤ 2 ^ 141 := by exact_mod_cast fresh
  have c₃ : (((n.batch.engine J.E).hashes + (n.batch.engine J.E).steps : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast both
  have c₄ : (2 : ℝ) ^ 256 ≤ Fintype.card J.E.K.Λ := by exact_mod_cast two
  have term : J.term n ≤ (2 ^ 129) ^ 2 / 2 ^ 512 + 1 / 2 ^ 120 + 3 * (2 ^ 141) ^ 2 / 2 ^ 512 + 2 ^ 128 / 2 ^ 256 := by
    unfold Setup.term
    simp only [P.digest, sized.dg, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  exact (add_le_add term runs.le).trans_lt (by norm_num)
end ExactSeeds.Robust.Join.Proof.Top
