import ExactSeeds.SlotBatch.Proof.Joined.MovedKey
import ExactSeeds.SlotBatch.Proof.Joined.MovedReads
/-! # One deployment of the whole protocol serves all corrupt sets -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Suite Moved

theorem wholeDeploys : WholeDeploys := by
  intro e Γ I k apart δ fits D U within I'
  obtain ⟨runs, batches, sizes⟩ := (deploys Γ ⟨I.G, I.S.J⟩ k ⟨fits.runs, fits.batches⟩).1 (I.holders D) U within
  refine ⟨⟨fits.setUp, fits_move fits.key within, fun A => (batches A).1, runs, reads_move U _ fits.reads⟩,
    fun m => bound_move m k, fun m c => ?_, fun A n => ⟨(batches A).2.1 n, add_le_add ?_ le_rfl⟩, sizes,
    fun l m ⟨p, r, c⟩ => ⟨⟨p.two, p.odd, p.star, p.digest, p.mac⟩, r, c⟩⟩
  · exact readCost_move (E := I.S.E) _ (fits.key.sets.2.1.trans (map_empty _)) _ fits.reads.key.pos ..
  · exact readCost_move (E := (I.S.J A).E) _ ((fits.batches A).sets.2.1.trans (map_empty _)) _ fits.reads.key.pos ..
theorem wholeDeployed_of (hu : WholeUnforgeable) : WholeDeployed := by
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
theorem wholeDeployedAtDesign_of (hd : WholeAtDesign) : WholeDeployedAtDesign := by
  intro X Γ I strong brief Q l l' r pairs apart δ η m n pre solver fits names price paired rings capped few sized hQ D U within I' C
  obtain ⟨f, -, -, terms, sizes, key⟩ := wholeDeploys _ Γ I _ apart δ fits D U within
  obtain ⟨p, g, c⟩ := key l m ⟨paired, rings, capped⟩
  exact ⟨fun A => Prep.Proof.deals _ _ (f.batches A).design, fun B keeps => hd X Γ _ I'.S _ I'.Y I'.P I'.T I'.F I'.W C strong brief Q l l' r
    pairs apart δ η B m n pre solver f.setUp f.key f.batches f.runs f.reads keeps names (fun A => (terms A n).2.trans (price A))
    p g c few (sizes l' n brief sized) hQ⟩
end ExactSeeds.SlotBatch.Joined.Proof
