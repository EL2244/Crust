import ExactSeeds.Joined.Statement.Runs
import ExactSeeds.Joined.Witness.Whole
/-! # The premises of the figure with a cap on started names hold together -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Common.Regularity Suite
open Shares (Engine)
open SeedEngine.Setup.Setting (Serves)
set_option exponentiation.threshold 600

open SeedEngine.Setup.Witness Fips204 in
/-- **The premises of `WholeRunsAtDesign` hold together,** among nine holders with up to four corrupt, for some forger and counts. Each list of
salts names a run of key generation, and some input names a batch under each matrix. No run is shown. In the proof the forger asks
nothing, the KEM is a toy, and the hashes and the function under pair keys are constant. -/
theorem runs_met (X : Xof) (C : Finset (Fin 9)) (few : #C ≤ 4) : ∃ (G : Engine (nine true)) (S : Suite (nine true) G) (_ : ∀ A, (S.J A).D.Sound) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (W : P.Wiring) (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts),
    P.Ok ∧ S.Fits (matrixOf X.G .least) C (q ^ 11) ∧ (∀ A, (S.J A).Fits A C (q ^ 11)) ∧
    G.Fits C (q ^ 11) ∧ Y.Reads (1 / 2 ^ 300) 0 ∧ B.Keeps m n 0 ∧
    S.E.Paired 256 ∧ S.E.Rings 256 S.X.used ∧ m.Capped S.X ∧ Sized S.J 256 n ∧
    Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧ 9 ≤ Fintype.card P.Id ∧ Fintype.card P.Id ≤ 2 ^ 64 ∧ Fintype.card P.H ≤ 32 ∧
    W.κ.failure ≤ 1 / 2 ^ 174 ∧ (∀ τ, T.fits τ) ∧ (∀ ν, ∃ x z, S.X.parse x = some z ∧ z.salt = ν) ∧
    ∀ A, ∃ x, (S.J A).order x ≠ none := by
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 4) few (by decide : 4 ≤ Fintype.card (Fin 9))
  let S := suite true C ⟨U, card⟩ sub (matrixOf X.G .least)
  let Y := bitRing S ⟨rfl, fun _ => rfl⟩
  have key : Fintype.card GyreHelped.Links.Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have digest : Fintype.card GyreHelped.Links.Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨_, S, fun A => Prep.deals _ _ (setup_fits true C _ sub A).design, Y,
    Serving.under S.E Y.keying (0 : Fin 9) GyreHelped.Links.Key (fun _ => 0) (fun _ => 0) fun _ => 0,
    Serving.serves (E := S.E) (K := Y.keying) (h₁ := fun _ => 0) (h₂ := fun _ => 0) (h₃ := fun _ => 0) (Fintype.equivFinOfCardEq key),
    toy _ fun _ z => (SeedEngine.Setup.Setting.Label.some _ z).some, .ret (Classical.arbitrary _, [], ⟨[], 0, 0⟩), ⟨0, 0, 0, 0, 0⟩,
    ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩,
    Serving.under_ok (E := S.E) (K := Y.keying) (h₁ := fun _ => 0) (h₂ := fun _ => 0) (h₃ := fun _ => 0)
      (by decide : 4 + 2 ≤ Fintype.card (Fin 9)) fun _ h => (notMem_empty _ h).elim,
    suite_fits .., setup_fits true C _ sub, runs_fits ..,
    bitRing_reads _ _ (Prep.Key.Design.program (Keygen.order _ _)) (fun A => Prep.Design.program (order _ false 0)) ⟨rfl, fun _ => rfl⟩,
    ⟨trivial, trivial, trivial, trivial, trivial, le_rfl, trivial, trivial, trivial, trivial, le_rfl, trivial, trivial, trivial, trivial⟩,
    (suite_rings true C ⟨U, card⟩ sub _).1, (suite_rings true C ⟨U, card⟩ sub _).2,
    ⟨by simp [SeedEngine.Setting.Counts.calls], by simp, by simp, by simp, (by decide : 9 ≤ 2 ^ 32)⟩,
    ⟨fun A => ⟨(setup_rings ..).1, (setup_rings ..).2, by simp [SeedEngine.Setting.Counts.calls], by simp, by simp, by simp, (by decide : 10 ≤ 2 ^ 32)⟩,
      ⟨runs_sized .., ?_, by simp, by simp⟩, rfl, by decide⟩,
    key, digest, (Fintype.card_fin 9).ge, (Fintype.card_fin 9).trans_le (by norm_num), (Fintype.card_fin 9).trans_le (by norm_num), ?_, fun _ => trivial,
    fun ν => ⟨ν, _, rfl, rfl⟩, fun A => ⟨(0, none), (picker_first _).trans_ne nofun⟩⟩
  · simp [Counts.runs, Counts.offers, Shares.Engine.Counts.calls]
  · exact toy_failure.trans_le (by positivity)
end ExactSeeds.Joined.Witness
