import ExactSeeds.SlotBatch.Statement.Runs
import ExactSeeds.SlotBatch.Witness.JoinDeployed
/-! # The premises of the figure with a cap on started names hold together among 25 holders on nine slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Join
open Classical Finset Function Common Common.Regularity Joined Suite
open SlotRuns (Engine)
open SeedEngine.Setup.Setting (Serves)
set_option exponentiation.threshold 600

open Fips204 in
/-- **The premises of `WholeRunsAtDesign` hold together,** among 25 holders with up to eight corrupt, with and without lever (b) and short
verdicts, at counts of real size. The set-up serves on all its terms, and the price of reading under a key is under `2⁻¹²⁰`. No run is shown, and the KEM is a toy. -/
theorem started_met (X : Xof) (lever brief again : Bool) (C : Finset (Fin 25)) (few : #C ≤ 8) :
    ∃ (G : Engine (profile lever)) (S : Suite (profile lever) G) (Y : S.Keyring) (P : SeedEngine.Setup.Setting)
      (T : Serves S.E Y.keying P) (W : P.Wiring), P.Ok ∧ RunsMet G C lever brief ∧ S.Met (matrixOf X.G .least) C lever brief again ∧
      Y.Reads (1 / 2 ^ 300) 0 ∧ (∀ τ, T.fits τ) ∧ W.κ.failure ≤ 1 / 2 ^ 174 ∧
      (Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧ 25 ≤ Fintype.card P.Id ∧ Fintype.card P.Id ≤ 2 ^ 64 ∧
        Fintype.card P.H ≤ 32) ∧
      SeedEngine.Setting.Counts.Capped ⟨2 ^ 127, 2 ^ 100, 2 ^ 128, 2 ^ 72, 2 ^ 64⟩ S.X ∧
      (∀ A, reading (S.J A) ⟨⟨2 ^ 127, 2 ^ 100, 2 ^ 128, 2 ^ 72, 2 ^ 64⟩, 2 ^ 127, 2 ^ 100, 7 * 2 ^ 70, 2 ^ 80⟩ (1 / 2 ^ 300) 0 < 1 / 2 ^ 120) ∧
      Sized S.J 256 ⟨⟨2 ^ 127, 2 ^ 100, 2 ^ 128, 2 ^ 72, 2 ^ 64⟩, 2 ^ 127, 2 ^ 100, 7 * 2 ^ 70, 2 ^ 80⟩ brief := by
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 8) few (by decide : 8 ≤ Fintype.card (Fin 25))
  let κ : Eight := ⟨C, ⟨U, card⟩, sub⟩
  let S := suite κ lever brief again (matrixOf X.G .least)
  have met : S.Met _ C lever brief again := suite_met ..
  obtain ⟨Y, P, sizes, serves, -, reads, price⟩ : S.Served := by
    have runs := runs_met κ lever brief
    have spare := (runs.fits.engine.packs .two (.top 0 0) ((runs.packs ..).2 ⟨rfl, nofun⟩)).1
    refine Joined.Witness.setUpServes _ _ S (by decide : 8 + 2 ≤ 25) (by decide : 25 ≤ 32) runs.sized.most rfl (fun _ => rfl)
      ⟨fun _ => 0, nofun⟩ (fun _ => ⟨(0, none), nofun⟩) (fun B b => ?_) met.family.1 met.family.2
    rw [spare.keys B b, runs.slots.1]
    decide
  obtain ⟨ok, ⟨T, all⟩, W, sure⟩ := serves P.hashName P.hashKey P.hashList
  refine ⟨_, S, Y, P, T, W, ok, runs_met .., met, reads, all, sure.trans_le (by positivity), sizes, ⟨?_, le_rfl, by norm_num, le_rfl, met.rings.2.2⟩,
    fun A => price A _ (by norm_num) (by norm_num), fun A =>
    ⟨Full.setting_paired .., Full.rings .., (Full.bound_small κ A lever _ le_rfl le_rfl le_rfl (by norm_num) le_rfl).1, ?_, by norm_num,
      le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩, engine_sized .., rfl, (by decide : 8 ≤ 12)⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide :
      2 + (Fintype.card (Fin 25) + 1) * SeedEngine.parts 19 ≤ 2 ^ 27)) _).trans (by norm_num)
  · norm_num [Counts.runs, Engine.Counts.calls]
open Fips204 in
/-- **The premises of `RunsDeployedAtDesign` hold together,** for each keyed function. -/
theorem started_deployed (X : Xof) (lever brief again : Bool) : ∃ (I : Installation (profile lever)), Wide (profile lever) ∧
    RunsMet I.G ∅ lever brief ∧ I.S.Met (matrixOf X.G .least) ∅ lever brief again ∧
    let m : SeedEngine.Setting.Counts := ⟨2 ^ 127, 2 ^ 100, 2 ^ 128, 2 ^ 72, 2 ^ 64⟩
    let n : Counts := ⟨m, 2 ^ 127, 2 ^ 100, 7 * 2 ^ 70, 2 ^ 80⟩
    ∀ F, let I' : Installation (profile lever) := { I with F := F }
    I'.Fits (matrixOf X.G .least) ∅ (Engine.least brief) (1 / 2 ^ 300) 0 ∧ I'.S.E.Paired 256 ∧ I'.S.E.Rings 256 I'.S.X.used ∧ m.Capped I'.S.X ∧
    (brief → m.tests ≤ 2 ^ 72) ∧ Sized I'.S.J 256 n brief ∧ (∀ A, reading (I'.S.J A) n (1 / 2 ^ 300) 0 < 1 / 2 ^ 120) ∧
    Fintype.card I'.P.K = 2 ^ 256 ∧ Fintype.card I'.P.Dg = 2 ^ 512 ∧ Fintype.card I'.P.Id ≤ 2 ^ 64 ∧ Fintype.card I'.P.H ≤ 32 ∧
    I'.W.κ.failure ≤ 1 / 2 ^ 174 ∧ (∀ τ, I'.T.fits τ) := by
  obtain ⟨G, S, Y, P, T, W, ok, runs, met, reads, all, sure, ⟨a, b, -, c, d⟩, cap, price, sized⟩ :=
    started_met X lever brief again ∅ (Nat.zero_le _)
  exact ⟨⟨G, S, Y, P, T, fun _ _ => Classical.arbitrary _, W⟩, wide lever, runs, met, fun F =>
    ⟨⟨ok, met.fits, fun A => (met.batches A).fits.1, runs.fits, reads⟩, met.rings.1, met.rings.2.1, cap, fun _ => le_rfl, sized, price, a, b, c,
      d, sure, all⟩⟩
end ExactSeeds.SlotBatch.Witness.Join
