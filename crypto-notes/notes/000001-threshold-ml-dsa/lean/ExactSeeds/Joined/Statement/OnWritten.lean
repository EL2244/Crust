import ExactSeeds.Joined.Statement.WholeCalls
import ExactSeeds.Joined.Statement.Completes
import ExactSeeds.Prep.Statement.Written
import ExactSeeds.Prep.Statement.KeyWritten
import ExactSeeds.Statement.Usual
/-! # The premises on written circuits, and a signature under a stock key

`PremisesMet`, `KeysMet` and `WholeMet` take circuits that are shown to exist. Here key generation and batches run the programs of `Prep.Statement.KeyWritten` and
`Prep.Statement.Written`, on plans that are fixed before the function in place of ExpandA, the matrix and the corrupt set. `CanSign` has one matrix and keys with
`s₁ = 0`. Here the matrix and the key are any usual ones, and the hash is a uniform table.

**Limits.** Dealers and panels do not turn, no product is joined for the check, and these are not the programs of the specification. The numberings
of leaves and rows and the strings for replies come by choice. The KEM is a toy and streams have 300 spare bits, as in `WholeMet`. The rate of a pass is the one that
`Common.LowBits` proves for all usual keys, a tenth of the true one. The run names all attempts of its batch. Nothing is said of SHAKE. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Common.Regularity
open Shares (Engine)
open SeedEngine.Setup.Setting (Serves)
open LowBits.Mean (tables)

variable {Γ : Profile} {G : Engine Γ}
/-- Batches run the written program of the plan `p`. -/
def Setup.Written (J : Setup Γ G) (p : Prep.Plan Γ.N) : Prop := ∃ (D : Prep.Design Γ.N) (b : Prep.Stock → ℕ), J.D = D.written b ∧ D.plan b = p
/-- The set-up fits at the design's ring sizes, with at most `2³⁰` places and 153 rounds before Verdict. Each list of salts names each mix of at most 32 attempts and
32 gates on new and carried kept parts, and no input names more. For each message a session of 32 attempts fits as if no holder were corrupt, and all its attempts give output but for
`7 · 2⁻⁷⁰`. -/
structure Setup.Serves (J : Setup Γ G) (A : Mat) (C : Finset G.H) : Prop where
  fits : J.D.Sound ∧ J.Fits A C (q ^ 11)
  rings : J.E.Paired 256 ∧ J.E.Rings 256 J.X.used ∧ J.X.width ≤ 2 ^ 32
  size : Fintype.card J.E.Place ≤ 2 ^ 30 ∧ ∀ x z, J.X.parse x = some z → z.prog.last ≤ 153
  mixes : ∀ ν new carried gates, new + carried ≤ 32 → gates ≤ 32 → ∃ x z, J.X.parse x = some z ∧ z.salt = ν ∧ ∃ y ∈ J.order x,
    y.r.kept = new ∧ y.r.attempts.length = new + carried ∧ y.r.gates = gates ∧ (y.r.attempts.countP (·.1.1 ≠ 0)) = carried
  few : ∀ x, ∀ y ∈ J.order x, y.r.attempts.length ≤ 32
  session : ∀ msg, ∃ x : J.Session, x.msg = msg ∧ x.Fits ∅ 32 ∧ Setup.short x.y 32 ≤ 7 / 2 ^ 70
  reading : ∀ n : Counts, n.batch.steps + n.batch.tests ≤ 2 ^ 128 → n.steps + n.approvals ≤ 2 ^ 128 →
    Suite.reading J n (1 / 2 ^ 300) 0 < 1 / 2 ^ 120
/-- All `N` holders prepare and are online, and `n` approve in a round of their own, at the design's slots. -/
def Among (Γ : Profile) (N f n : ℕ) (fast : Bool) : Prop := (Γ.N = N ∧ Γ.M = N ∧ Γ.T = N ∧ Γ.f = f ∧ Γ.approvers = n) ∧ Γ.σ = design ∧
  Γ.σ.delta < 1 ∧ Γ.carry = true ∧ Γ.fixed = true ∧ Γ.approval = true ∧ Γ.fast = fast
/-- The claim holds for 4 corrupt of 9 holders, 8 of 17, and 8 or 12 of 25, for each number of approvers above `f`, and with the early check if `3 f < N`. -/
def OnCodes (claim : ℕ → ℕ → ℕ → Bool → Prop) : Prop := ∀ x ∈ [(9, 4), (17, 8), (25, 8), (25, 12)], ∀ (n : ℕ) (fast : Bool),
  x.2 < n → n ≤ x.1 → (fast → 3 * x.2 < x.1) → claim x.1 x.2 n fast
/-- **The premises of `WholeUnforgeable` on engines, set-ups and keys hold together on written programs,** with at most 374,200 gates for key generation and
16,758,558 for a batch. -/
def WrittenMet : Prop := OnCodes fun N f n fast => ∃ (Γ : Profile) (p₀ : Prep.Key.Plan) (p : Prep.Plan Γ.N), Among Γ N f n fast ∧
  p₀.run.2.length ≤ 374200 ∧ p.run.2.length ≤ 16758558 ∧ ∀ (expandA : Rho → Mat) (C : Finset (Fin Γ.N)), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (P : SeedEngine.Setup.Setting),
    ((∃ D : Prep.Key.Design, S.K = D.written ∧ D.plan = p₀) ∧ ∀ A, (S.J A).Written p) ∧
    (Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧ Γ.N ≤ Fintype.card P.Id ∧ Fintype.card P.Id ≤ 2 ^ 64 ∧
      Fintype.card P.H ≤ 32) ∧
    (∀ h₁ h₂ h₃, let P' : SeedEngine.Setup.Setting := { P with hashName := h₁, hashKey := h₂, hashList := h₃ }
      P'.Ok ∧ (∃ T : Serves S.E Y.keying P', ∀ τ, T.fits τ) ∧ ∃ W : P'.Wiring, W.κ.failure = 0) ∧
    Fintype.card Y.Key = 2 ^ 256 ∧ Y.Reads (1 / 2 ^ 300) 0 ∧ G.Fits C (q ^ 11) ∧ G.Sized ∧
    (S.Fits expandA C (q ^ 11) ∧ S.E.Paired 256 ∧ S.E.Rings 256 S.X.used ∧ S.X.width ≤ 2 ^ 32 ∧ S.K.c = 6308 ∧ S.K.g = 630 ∧
      Fintype.card S.E.Place ≤ 2 ^ 21 ∧ (∀ ν, ∃ x z, S.X.parse x = some z ∧ z.salt = ν) ∧
      ∀ x z, S.X.parse x = some z → z.prog.last ≤ 80) ∧
    ∀ A, (S.J A).Serves A C
/-- **A signature comes out under a stock key.** Among honest holders, each matrix has a set-up on the written program. Let the matrix meet the premise on its terms, and let the key
be short and not `LowBits.Unusual`. For each message, one batch of 32 attempts and one run give a signature that the stock verifier accepts and the game counts as given, with chance at least
0.018, at all tables of the hash but a set of measure `2⁻²⁵⁶`. -/
def SignsStock : Prop := OnCodes fun N f n fast => ∃ (Γ : Profile) (p : Prep.Plan Γ.N) (G : Engine Γ) (J : Mat → Setup Γ G), Among Γ N f n fast ∧
  G.Fits ∅ (q ^ 11) ∧ ∀ A, (J A).Written p ∧ (J A).Serves A ∅ ∧ ∀ msg, ∃ x : (J A).Session, x.msg = msg ∧ x.Fits ∅ 32 ∧
    ∀ (rho : Rho) (s : Pair), Further.Regular Γ.setting.B A → size s.1 ≤ 4 → size s.2 ≤ 4 → ¬ LowBits.Unusual (rho, A) s →
      tables {H | x.delivers H ∅ (rho, A) s < 0.018} ≤ 1 / 2 ^ 256
end ExactSeeds.Joined
