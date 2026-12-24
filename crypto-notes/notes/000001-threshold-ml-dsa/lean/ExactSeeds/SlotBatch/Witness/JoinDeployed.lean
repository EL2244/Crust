import ExactSeeds.SlotBatch.Witness.JoinMet
import ExactSeeds.SlotBatch.Witness.JoinWhole
import ExactSeeds.SlotBatch.Witness.JoinSigns
import ExactSeeds.SlotBatch.Proof.Joined.Moved
/-! # One deployment among 25 holders on nine slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Join
open Classical Finset Function Common Joined
open SlotRuns (Engine)

/-- **One deployment meets the premises** for one key, with the caps of the figures at counts of real size. After the move it fits each pair of
sets. -/
theorem deployed_met (lever brief : Bool) : ∃ Γ : Profile, Wide Γ ∧ ∃ P : Deployment Γ, P.Ok (Engine.least brief) ∧
    RunsMet P.G ∅ lever brief ∧ (∀ A, (P.J A).Met A ∅ lever brief) ∧
    (∀ n : Counts, n.batch.hashes ≤ 2 ^ 127 → n.batch.steps ≤ 2 ^ 100 → n.batch.salts ≤ 2 ^ 128 → n.batch.tests ≤ 2 ^ 72 →
      n.batch.names ≤ 2 ^ 64 → n.hashes + n.steps ≤ 2 ^ 128 → n.tests ≤ 7 * 2 ^ 70 → n.approvals ≤ 2 ^ 80 → Sized P.J 256 n brief) ∧
    ∀ C U, C ⊆ U.1 → (toward P.G U).Fits C (Engine.least brief) ∧ ∀ A, (P.under C U A).Fits A C (Engine.least brief) := by
  let P : Deployment (profile lever) := ⟨_, setup nobody lever brief⟩
  have ok : P.Ok (Engine.least brief) := ⟨engine_fits nobody lever brief, setup_fits nobody lever brief⟩
  exact ⟨profile lever, wide lever, P, ok, runs_met nobody lever brief, setup_met nobody lever brief, fun n a b c d e f g h =>
    ⟨fun A => ⟨Full.setting_paired .., Full.rings .., (Full.bound_small nobody A lever _ a b c (by omega) e).1, f, by omega, h,
      fun _ => ⟨d, g⟩⟩, engine_sized .., rfl, (by decide : 8 ≤ 12)⟩, fun C U within =>
    let ⟨a, b, _⟩ := (Joined.Proof.deploys _ _ _ ok).1 C U within; ⟨a, fun A => (b A).1⟩⟩
/-- Each set of at most `f` holders is the set of holders among some parties of the set-up, and it lies in a set of `f`. -/
theorem each_set {Γ : Profile} (I : Installation Γ) (C : Finset I.G.H) (few : #C ≤ Γ.f) :
    ∃ (D : Finset I.P.H) (U : SeedEngine.Sets I.G.H Γ.f), I.holders D = C ∧ C ⊆ U.1 := by
  obtain ⟨V, sub, card⟩ := exists_superset_card_eq few (I.G.plus.2.symm.trans_le (card_le_univ _))
  refine ⟨C.map (I.S.holder.toEmbedding.trans I.T.same), ⟨V, card⟩, Finset.ext fun j => ?_, sub⟩
  exact (mem_filter.trans (and_iff_right (mem_univ _))).trans (mem_map' (I.S.holder.toEmbedding.trans I.T.same))
/-- **One deployment of the whole protocol meets the premises,** for each function in place of ExpandA, and after the move it fits each set of
at most eight corrupt holders. The set-up has the sizes of `Setup.AtSize` and serves on all its terms, and the price of reading under a key is
under `2⁻¹²⁰` at `2¹²⁸` steps. The KEM is a toy that hides nothing, the keyed function and the hashes of the set-up are constant, and no run is
shown. -/
theorem installed_met (lever brief again : Bool) (expandA : Rho → Mat) : ∃ Γ : Profile, Wide Γ ∧ ∃ I : Installation Γ,
    I.Fits expandA ∅ (Engine.least brief) (1 / 2 ^ 300) 0 ∧ RunsMet I.G ∅ lever brief ∧ I.S.Met expandA ∅ lever brief again ∧
    (Fintype.card I.P.K = 2 ^ 256 ∧ Fintype.card I.P.Dg = 2 ^ 512 ∧ Γ.N ≤ Fintype.card I.P.Id ∧ Fintype.card I.P.Id ≤ 2 ^ 64 ∧
      Fintype.card I.P.H ≤ 32) ∧ (∀ τ, I.T.fits τ) ∧ I.W.κ.failure = 0 ∧
    (∀ A (n : Counts), n.batch.steps + n.batch.tests ≤ 2 ^ 128 → n.steps + n.approvals ≤ 2 ^ 128 →
      Suite.reading (I.S.J A) n (1 / 2 ^ 300) 0 < 1 / 2 ^ 120) ∧
    Fintype.card I.Y.Key = 2 ^ 256 ∧ ∀ C : Finset I.G.H, #C ≤ Γ.f →
      ∃ D U, I.holders D = C ∧ (I.under D U).Fits expandA C (Engine.least brief) (1 / 2 ^ 300) 0 := by
  obtain ⟨Γ, wide, h⟩ := Joined.Witness.wholeMet_of keysMet lever brief again
  obtain ⟨G, S, runs, met, Y, P, sizes, serves, key, reads, price⟩ := h expandA ∅ (Nat.zero_le _)
  obtain ⟨ok, ⟨T, all⟩, W, sure⟩ := serves P.hashName P.hashKey P.hashList
  let I : Installation Γ := ⟨G, S, Y, P, T, fun _ _ => Classical.arbitrary _, W⟩
  have fits : I.Fits expandA ∅ (Engine.least brief) (1 / 2 ^ 300) 0 := ⟨ok, met.fits, fun A => (met.batches A).fits.1, runs.fits, reads⟩
  refine ⟨Γ, wide, I, fits, runs, met, sizes, all, sure, price, key, fun C few => ?_⟩
  obtain ⟨D, U, rfl, sub⟩ := each_set I C few
  exact ⟨D, U, rfl, (Joined.Proof.wholeDeploys expandA _ I _ _ _ fits D U sub).1⟩
end ExactSeeds.SlotBatch.Witness.Join
