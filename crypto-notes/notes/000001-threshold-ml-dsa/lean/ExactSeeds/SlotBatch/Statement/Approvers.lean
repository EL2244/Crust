import ExactSeeds.SlotBatch.Statement.WholeMet
import ExactSeeds.Statement.Usual
/-! # An instance with 17 approvers among 25 holders, and a signature under a stock key

The instance of `Statement.Met` has nine approvers, so one honest approval beside eight corrupt holders signs there. Here 17 of the 25 approve, and by
`Statement.Votes` the bound on forgery covers each message with fewer than nine honest approvals. The limits of `Statement.Met` and `Statement.WholeMet` stand, and circuits
are not written. `CanSign` has one matrix and keys with `s₁ = 0`. `SignsStock` has all usual matrices and keys, under a uniform table of the hash and at the rate of
`ExactSeeds.Statement.Usual`. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Engine)
open LowBits.Mean (tables)

/-- The profile of `Wide`, with `n` approvers. -/
def Approving (Γ : Profile) (n : ℕ) : Prop := (Γ.N = 25 ∧ Γ.M = 25 ∧ Γ.T = 25 ∧ Γ.f = 8 ∧ Γ.approvers = n) ∧ Γ.σ = design ∧ Γ.σ.delta < 1 ∧
  Γ.carry = true ∧ Γ.approval = true ∧ Γ.fast = true ∧ Γ.late = true
/-- **The premises on the whole protocol can be met with 17 approvers,** as in `WholeMet`. -/
def ApprovingMet : Prop := ∀ lever brief again : Bool, ∃ Γ : Profile, Approving Γ 17 ∧
  ∀ (expandA : Rho → Mat) (C : Finset (Fin Γ.N)), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (S : Suite Γ G), RunsMet G C lever brief ∧ S.Met expandA C lever brief again ∧ S.Served
/-- **A signature comes out under a stock key.** Among 25 honest holders of whom 17 approve, take a matrix that meets the premise on its terms and a short key that is not
`LowBits.Unusual`. For each message, one batch of 36 attempts and one run give a signature that the stock verifier accepts with chance at least 0.018, at all tables of
the hash but a set of measure `2⁻²⁵⁶`. -/
def SignsStock : Prop := ∀ lever brief : Bool, ∃ (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G), Approving Γ 17 ∧ RunsMet G ∅ lever brief ∧
  ∀ A, (J A).Met A ∅ lever brief ∧ ∀ msg, ∃ x : (J A).Session, x.msg = msg ∧ x.Fits ∅ 36 ∧
    ∀ (rho : Rho) (s : Pair), Further.Regular Γ.setting.B A → size s.1 ≤ 4 → size s.2 ≤ 4 → ¬ LowBits.Unusual (rho, A) s →
      tables {H | x.delivers H ∅ (rho, A) s < 0.018} ≤ 1 / 2 ^ 256
end ExactSeeds.SlotBatch.Joined
