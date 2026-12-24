import ExactSeeds.SlotBatch.Statement.WrittenMore
import ExactSeeds.SlotBatch.Proof.Joined.WrittenDesign
import ExactSeeds.SlotBatch.Proof.Joined.Moved
import ExactSeeds.SlotBatch.Proof.Joined.Keys
import ExactSeeds.SlotBatch.Proof.Joined.KeyCounts
/-! # Further bounds for the reduction that runs the written draw -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Suite

theorem writtenKeys_of (hr : KeysReduce) : WrittenKeys := by
  intro H expandA Γ G S h C Q L k r B m n ε fits batches runs keeps names terms small
  have step (strong : Bool) := hr H expandA Γ G S C Q k r strong B m n fits runs keeps names
  have counts := keysCounted H Γ G S C r B m n keeps
  obtain ⟨B₀, e⟩ : ∃ B₀, guess H C r B = B₀ := ⟨_, rfl⟩
  rw [e] at step counts ⊢
  have u := writtenUnforgeable H expandA Γ G S.J h C Q L k B₀ n ε ⟨batches, runs, counts, terms⟩ small
  have pos : (0 : ℝ) ≤ r + 1 := by positivity
  have key {a e g t c : ℝ} (h : a ≤ e + g + t) : a + c ≤ c + e + g + t := by linarith
  exact ⟨(step false).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (key u.1) pos)),
    (step true).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (key u.2.1) pos)), u.2.2⟩
theorem writtenForAll_of (hu : WrittenUnforgeable) : WrittenForAll := fun H E Γ P Q L k n ε ok small d C U within =>
  let ⟨runs, batches, _⟩ := (deploys Γ P k ok).1 C U within
  ⟨fun A => Prep.Proof.deals _ _ (batches A).1.design, fun B keeps => hu H E Γ _ (P.under C U) _ C Q L k B n ε
    ⟨fun A => (batches A).1, runs, keeps, fun A => ((batches A).2.1 n).trans_le (small A)⟩ d⟩
theorem writtenWholeDeployed_of (hu : WrittenWhole) : WrittenWholeDeployed := by
  intro H e Γ I Q L k r pairs apart δ η ε m n fits names price small d D U within I' C
  obtain ⟨f, bound, -, terms, -⟩ := wholeDeploys e Γ I k apart δ fits D U within
  refine ⟨fun A => Prep.Proof.deals _ _ (f.batches A).design, fun B keeps => ?_⟩
  have u := hu H e Γ _ I'.S (fun A => Prep.Proof.deals _ _ (f.batches A).design) I'.Y I'.P I'.T I'.F I'.W C Q L k r pairs apart δ η ε
    B m n f.setUp f.key f.batches f.runs f.reads keeps names (fun A => (terms A n).2.trans (price A))
    (fun A => (terms A n).1.trans_le (small A)) d
  have first (strong : Bool) : once I'.Y I'.T I'.F I'.W H C Q strong B m pairs k δ apart =
      forKeys I'.Y I'.T I'.F I'.W H C Q strong B m pairs δ apart + SeedEngine.Setting.bound I.S.X m k 1 := by
    rw [← bound m]; unfold once forKeys; dsimp only; ring
  rw [first, first] at u
  exact u
theorem writtenWholeDeployedAtDesign_of (hd : WrittenWholeAtDesign) : WrittenWholeDeployedAtDesign := by
  intro X Γ I strong brief Q l l' r pairs apart δ η m n pre solver fits names price paired rings capped few sized hQ D U within I' C
  obtain ⟨f, -, -, terms, sizes, key⟩ := wholeDeploys _ Γ I _ apart δ fits D U within
  obtain ⟨p, g, c⟩ := key l m ⟨paired, rings, capped⟩
  exact ⟨fun A => Prep.Proof.deals _ _ (f.batches A).design, fun B keeps => hd X Γ _ I'.S _ I'.Y I'.P I'.T I'.F I'.W C strong brief Q l l' r
    pairs apart δ η B m n pre solver f.setUp f.key f.batches f.runs f.reads keeps names (fun A => (terms A n).2.trans (price A))
    p g c few (sizes l' n brief sized) hQ⟩
end ExactSeeds.SlotBatch.Joined.Proof
