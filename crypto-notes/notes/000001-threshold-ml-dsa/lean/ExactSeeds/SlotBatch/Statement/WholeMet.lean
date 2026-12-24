import ExactSeeds.SlotBatch.Statement.Met
/-! # The premises on keys and on the set-up can be met -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Engine)
open SeedEngine.Setup.Setting (Serves)

/-- Keys of 256 bits, streams that are read within `2⁻³⁰⁰` of uniform, and a set-up that makes the seeds and the keys for covers of the suite.
The set-up has the sizes of `Setup.AtSize` and a name of a run for each party, and it serves on all its terms with any three functions as
its hashes. The KEM that is shown to exist is a toy that hides nothing. The price of reading under a key is under `2⁻¹²⁰` at `2¹²⁸` steps.
The claim does not fix the form of streams. Its proof takes strings with 300 spare bits, which is not the layout of the specification. -/
def Suite.Served {Γ : Profile} {G : Engine Γ} (S : Suite Γ G) : Prop := ∃ (Y : S.Keyring) (P : SeedEngine.Setup.Setting),
  (Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧ Γ.N ≤ Fintype.card P.Id ∧ Fintype.card P.Id ≤ 2 ^ 64 ∧
    Fintype.card P.H ≤ 32) ∧
  (∀ h₁ h₂ h₃, let P' : SeedEngine.Setup.Setting := { P with hashName := h₁, hashKey := h₂, hashList := h₃ }
    P'.Ok ∧ (∃ T : Serves S.E Y.keying P', ∀ τ, T.fits τ) ∧ ∃ W : P'.Wiring, W.κ.failure = 0) ∧
  Fintype.card Y.Key = 2 ^ 256 ∧ Y.Reads (1 / 2 ^ 300) 0 ∧
  ∀ A (n : Counts), n.batch.steps + n.batch.tests ≤ 2 ^ 128 → n.steps + n.approvals ≤ 2 ^ 128 →
    Suite.reading (S.J A) n (1 / 2 ^ 300) 0 < 1 / 2 ^ 120

/-- **A set-up serves each suite** among at most 32 holders, `f + 2` or more, in which key generation, batches and runs take one family of sets
of two or more holders for covers. -/
def SetUpServes : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G), Γ.f + 2 ≤ Γ.N → Γ.N ≤ 32 → G.most ≤ 2 ^ 16 →
  S.E.f = Γ.f → (∀ A, (S.J A).E.f = Γ.f) → (∃ x, S.X.parse x ≠ none) → (∀ A, ∃ x, (S.J A).X.parse x ≠ none) →
  (∀ B ∈ G.family, 2 ≤ #B) → (∀ B, B ∈ G.family ↔ B.map S.holder.toEmbedding ∈ S.E.family) →
  (∀ A B, B ∈ (S.J A).E.family ↔ B.map ((S.J A).holder.symm.trans S.holder).toEmbedding ∈ S.E.family) → S.Served
/-- **The premises on the whole protocol can be met** among 25 holders on nine slots, with and without lever (b), with whole and with short
verdicts, in both ways to give out the key, for each function in place of ExpandA and each corrupt set. No premise reads the KEM or the
keyed functions, and no run of the game is shown. -/
def WholeMet : Prop := ∀ lever brief again : Bool, ∃ Γ : Profile, Wide Γ ∧ ∀ (expandA : Rho → Mat) (C : Finset (Fin Γ.N)), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (S : Suite Γ G), RunsMet G C lever brief ∧ S.Met expandA C lever brief again ∧ S.Served
end ExactSeeds.SlotBatch.Joined
