import ExactSeeds.SlotBatch.Statement.OnWritten
import ExactSeeds.SlotBatch.Statement.Part
/-! # A signature under a stock key within the cap on runs, on slots

The run of `SignsStock` and `SignsWritten` names all 36 attempts of its batch, and a party with the cap 16 of the specification refuses it (`OverCap`). Here
the parties have this cap, and the run names the first `m` attempts and the first `g` gates of the batch, for each pair with `1 ≤ g ≤ m ≤ 16`.

**Limits.** The rate is that of one pass. The limits of `Statement.OnWritten` and those of `Statement.Part` on batches and tests stand. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Engine)
open LowBits.Mean (tables)

/-- **A signature comes out under a stock key at the cap 16.** Among 25 honest holders, of whom any number from 9 to 25 approve, take a matrix that meets the
premise on its terms and a short key that is not `LowBits.Unusual`. For each message, one batch of 36 attempts and gates on a written program and one run on `m` attempts
and `g` gates give a signature that the stock verifier accepts and the game counts as given, with chance at least 0.018, at all tables of the hash but a set of
measure `2⁻²⁵⁶`. -/
def SignsStockPart : Prop := ∀ n, 9 ≤ n → n ≤ 25 → ∀ lever brief : Bool,
  ∃ (Γ : Profile) (p : Prep.Plan Γ.N) (G : Engine Γ) (J : Mat → Setup Γ G), Approving Γ n ∧ (∀ s, (p.run s).2.length ≤ 1803711) ∧
  ∀ A, (J A).Written p ∧ (J A).AtCap A ∅ lever brief ∧ ∀ msg, ∃ x : ((J A).lowered 16).Session, x.msg = msg ∧ x.y.r.gates = 36 ∧
    ∀ m g, 1 ≤ g → g ≤ m → m ≤ 16 → x.Takes ∅ 36 m g ∧
      ∀ (rho : Rho) (s : Pair), Further.Regular Γ.setting.B A → size s.1 ≤ 4 → size s.2 ≤ 4 → ¬ LowBits.Unusual (rho, A) s →
        tables {H | x.gets H ∅ (rho, A) s (x.signPart H ((rho, A), image A s) m g) < 0.018} ≤ 1 / 2 ^ 256
end ExactSeeds.SlotBatch.Joined
