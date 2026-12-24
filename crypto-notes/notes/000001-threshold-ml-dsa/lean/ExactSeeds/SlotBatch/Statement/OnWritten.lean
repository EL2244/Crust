import ExactSeeds.SlotBatch.Statement.Approvers
import ExactSeeds.SlotBatch.Statement.Wired
import ExactSeeds.Prep.Statement.KeyWritten
/-! # The premises on written circuits, and a signature under a stock key on them

`WholeMet`, `ApprovingMet` and `SignsStock` take circuits that are shown to exist. Here key generation and batches run the programs of
`Prep.Statement.KeyWritten` and `Statement.Wired`, on plans that are fixed before the function in place of ExpandA, the matrix and the corrupt set.

**Limits.** All other limits of `Statement.Met`, `Statement.WholeMet` and `Statement.Approvers` stand: the batch is larger than the priced one, dealers do not turn, gates of
key generation read bits of other slots, the KEM is a toy, and these are not the programs of the specification. The numberings of leaves, rows, places and uses and the
strings for replies come by choice. Nothing is said of SHAKE. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Engine)
open LowBits.Mean (tables)

variable {Γ : Profile} {G : Engine Γ}
/-- Batches run the written program of the plan `p`, under a rule with drops by stock, and each order places the gates of a list in the slot of this list. -/
def Setup.Written (J : Setup Γ G) (p : Prep.Plan Γ.N) : Prop := ∃ (D : Prep.Design Γ.N) (Λ : D.Pattern) (b : Prep.Stock → ℕ) (r : BatchReq Γ.N),
  J.D = D.written Λ b r ∧ D.plan Λ b r = p ∧ Λ.Drops ∧ Λ.Steady ∧
  ∃ node : J.D.Node → J.D.base.σ, HEq node (fun z : p.Nodes => z.1) ∧ ∀ x, ∀ y ∈ J.order x, ∀ z, y.slots.place (.node z) = node z
/-- **The premises on the whole protocol hold together on written programs,** as in `WholeMet`, for each number of approvers from 9 to 25, with at most 312,550 gates for
key generation and 1,803,711 in each slot of a batch. -/
def WrittenMet : Prop := ∀ n, 9 ≤ n → n ≤ 25 → ∀ lever brief again : Bool,
  ∃ (Γ : Profile) (p₀ : ExactSeeds.Prep.Key.Plan) (p : Prep.Plan Γ.N), Approving Γ n ∧
  p₀.run.2.length ≤ 312550 ∧ (∀ s, (p.run s).2.length ≤ 1803711) ∧ ∀ (expandA : Rho → Mat) (C : Finset (Fin Γ.N)), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (S : Suite Γ G), ((∃ D : ExactSeeds.Prep.Key.Design, S.K.toDesign = D.written ∧ D.plan = p₀) ∧ ∀ A, (S.J A).Written p) ∧
    RunsMet G C lever brief ∧ S.Met expandA C lever brief again ∧ S.Served
/-- **A signature comes out under a stock key,** as in `SignsStock`, for each number of approvers from 9 to 25, with the batch on a written program of the same size. -/
def SignsWritten : Prop := ∀ n, 9 ≤ n → n ≤ 25 → ∀ lever brief : Bool,
  ∃ (Γ : Profile) (p : Prep.Plan Γ.N) (G : Engine Γ) (J : Mat → Setup Γ G), Approving Γ n ∧
  (∀ s, (p.run s).2.length ≤ 1803711) ∧ RunsMet G ∅ lever brief ∧
  ∀ A, (J A).Written p ∧ (J A).Met A ∅ lever brief ∧ ∀ msg, ∃ x : (J A).Session, x.msg = msg ∧ x.Fits ∅ 36 ∧
    ∀ (rho : Rho) (s : Pair), Further.Regular Γ.setting.B A → size s.1 ≤ 4 → size s.2 ≤ 4 → ¬ LowBits.Unusual (rho, A) s →
      tables {H | x.delivers H ∅ (rho, A) s < 0.018} ≤ 1 / 2 ^ 256
end ExactSeeds.SlotBatch.Joined
