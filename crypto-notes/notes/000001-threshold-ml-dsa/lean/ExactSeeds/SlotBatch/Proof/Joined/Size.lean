import ExactSeeds.SlotBatch.Statement.Joins
import ExactSeeds.SlotRuns.Proof.TopFigures
import SeedEngine.Main
/-! The sum of the terms at the rings of the design. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common

theorem residues_le (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] : SeedEngine.residues Λ ≤ Fintype.card Λ := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective _ (IsLocalRing.residue_surjective (R := Λ))

set_option exponentiation.threshold 600 in
theorem sizeAtJoins : SizeAtJoins := by
  intro Γ G J l n brief P rings sub sized ⟨⟨calls, _, tests, salts, width⟩, runCalls, runTests, approvals, few⟩ names
  replace calls : n.batch.calls J.E ≤ 2 ^ 128 := calls
  replace tests : n.batch.tests ≤ 2 ^ 80 := tests
  replace salts : n.batch.salts ≤ 2 ^ 128 := salts
  replace runCalls : n.runs.calls ≤ 2 ^ 128 := runCalls
  replace runTests : n.tests ≤ 2 ^ 80 := runTests
  replace approvals : n.approvals ≤ 2 ^ 80 := approvals
  replace few : brief → n.batch.tests ≤ 2 ^ 72 ∧ n.tests ≤ 7 * 2 ^ 70 := few
  obtain ⟨perCall, perLink⟩ := SeedEngine.pairedTerms J.E J.X l P (SeedEngine.Proof.rings_mono sub rings)
  have perCall' : J.X.perCall ≤ 142 / 2 ^ 256 + 1 / 2 ^ 256 :=
    perCall.le.trans (add_le_add (SeedEngine.Proof.callFigure_le ..) le_rfl)
  have perLink' : J.E.perLink ≤ 1 / 2 ^ 190 + 1 / 2 ^ 199 := perLink.le.trans (by split_ifs <;> norm_num)
  have two : 2 ^ 256 ≤ Fintype.card J.E.K.Λ := by
    refine le_trans ?_ (residues_le _)
    rw [P.two]
    rcases rings.1 with rfl | rfl <;> norm_num
  have both : n.batch.hashes + n.batch.steps ≤ 2 ^ 128 := by
    refine le_trans ?_ calls
    unfold SeedEngine.Setting.Counts.calls
    nlinarith [Nat.zero_le ((Fintype.card J.E.H + 1) * SeedEngine.parts J.E.deep * n.batch.steps), Nat.zero_le n.batch.steps]
  have offers : n.offers ≤ 2 ^ 133 := by unfold Counts.offers; omega
  have all : n.batch.all J.X ≤ (1 + 2 ^ 32) * 2 ^ 128 + 2 ^ 128 := by
    unfold SeedEngine.Setting.Counts.all
    gcongr
  have runAll : G.all n.runs ≤ (2 + 2 * 2 ^ 16) * 2 ^ 128 + 2 ^ 133 := by
    have := sized.most
    unfold SlotRuns.Engine.all
    gcongr
    exact offers
  have fresh : n.offers + n.batch.steps + n.batch.salts ≤ 2 ^ 134 := by omega
  have c₁ : (n.batch.all J.X : ℝ) ≤ (1 + 2 ^ 32) * 2 ^ 128 + 2 ^ 128 := by exact_mod_cast all
  have c₂ : (n.batch.tests : ℝ) ≤ 2 ^ 80 := by exact_mod_cast tests
  have c₃ : (n.batch.calls J.E : ℝ) ≤ 2 ^ 128 := by exact_mod_cast calls
  have c₄ : (n.batch.names : ℝ) ≤ 2 ^ 68 := by exact_mod_cast names
  have c₅ : ((n.offers + n.batch.steps + n.batch.salts : ℕ) : ℝ) ≤ 2 ^ 134 := by exact_mod_cast fresh
  have c₆ : ((n.batch.hashes + n.batch.steps : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast both
  have c₇ : (2 : ℝ) ^ 256 ≤ Fintype.card J.E.K.Λ := by exact_mod_cast two
  have d₁ : (G.all n.runs : ℝ) ≤ (2 + 2 * 2 ^ 16) * 2 ^ 128 + 2 ^ 133 := by exact_mod_cast runAll
  have d₂ : (n.runs.tests : ℝ) ≤ 2 ^ 80 := by exact_mod_cast runTests
  have d₃ : (n.runs.calls : ℝ) ≤ 2 ^ 128 := by exact_mod_cast runCalls
  have d₄ : (n.runs.approvals : ℝ) ≤ 2 ^ 80 := by exact_mod_cast approvals
  have per := SlotRuns.Proof.perCall_le sized
  have p₁ : 0 ≤ G.perCall := by unfold SlotRuns.Engine.perCall; positivity
  have p₂ : 0 ≤ J.X.perCall := by unfold SeedEngine.Setting.Profile.perCall; positivity
  have p₃ : 0 ≤ J.E.perLink := by unfold SeedEngine.Setting.perLink; positivity
  have batch (k : ℕ) {t : ℝ} (ht : (n.batch.tests : ℝ) ≤ t) : J.term n k ≤ 3 * ((1 + 2 ^ 32) * 2 ^ 128 + 2 ^ 128) ^ 2 / 2 ^ 512 +
      t * (1 / 2 ^ 256 + 1 / k) + 2 ^ 128 * (142 / 2 ^ 256 + 1 / 2 ^ 256) + 1 * 2 ^ 68 * (1 / 2 ^ 190 + 1 / 2 ^ 199) +
      3 * (2 ^ 134) ^ 2 / 2 ^ 512 + 2 ^ 128 / 2 ^ 256 := by
    unfold Setup.term SeedEngine.Setting.bound
    rw [P.digest, P.mac]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    gcongr
  have runs (k : ℕ) {t : ℝ} (ht : (n.runs.tests : ℝ) ≤ t) : G.bound n.runs k ≤
      3 * ((2 + 2 * 2 ^ 16) * 2 ^ 128 + 2 ^ 133) ^ 2 / 2 ^ 512 + t / k +
      2 ^ 128 * (14 / 2 ^ 256 + 14 / 1021 ^ 26 + 2 / 8380417 ^ 11) + 2 ^ 80 / 2 ^ 256 := by
    unfold SlotRuns.Engine.bound
    rw [sized.digest, sized.mac]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  cases brief
  · exact (add_le_add (batch _ c₂) (runs _ d₂)).trans_lt (by norm_num [SlotRuns.Engine.least, machinery, q])
  · have e₁ : (n.batch.tests : ℝ) ≤ 2 ^ 72 := by exact_mod_cast (few rfl).1
    have e₂ : (n.runs.tests : ℝ) ≤ 7 * 2 ^ 70 := by exact_mod_cast (few rfl).2
    exact (add_le_add (batch _ e₁) (runs _ e₂)).trans_lt (by norm_num [SlotRuns.Engine.least, machinery])
theorem size : Size := fun Γ G J l n brief P rings sub sized ⟨⟨calls, names, rest⟩, runs⟩ =>
  sizeAtJoins Γ G J l n brief P rings sub sized ⟨⟨calls, Nat.zero_le _, rest⟩, runs⟩ (names.trans (by norm_num))
end ExactSeeds.SlotBatch.Joined.Proof
