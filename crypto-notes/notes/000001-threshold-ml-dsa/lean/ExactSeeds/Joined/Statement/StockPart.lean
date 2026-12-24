import ExactSeeds.Joined.Statement.OnWritten
import ExactSeeds.Joined.Statement.Part
/-! # A signature under a stock key within the cap on runs

The run of `SignsStock` names all 32 attempts of its batch, and a party with the cap 16 of the specification refuses it (`OverCap`). Here the parties have this
cap, and the run names the first `m` attempts and the first `g` gates of the batch, for each pair with `1 ≤ g ≤ m ≤ 16`.

**Limits.** The rate is that of one pass. The limits of `Statement.OnWritten` on programs and those of `Statement.Part` on batches and tests stand. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common
open Shares (Engine)
open LowBits.Mean (tables)

/-- The parts of `Setup.Serves` on the set-up and its batches: it fits at the design's ring sizes, with at most `2³⁰` places and 153 rounds before Verdict, and no input
names more than 32 attempts. -/
def Setup.Small {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) (A : Mat) : Prop :=
  (J.D.Sound ∧ J.Fits A ∅ (q ^ 11)) ∧ (J.E.Paired 256 ∧ J.E.Rings 256 J.X.used ∧ J.X.width ≤ 2 ^ 32) ∧
  (Fintype.card J.E.Place ≤ 2 ^ 30 ∧ ∀ x z, J.X.parse x = some z → z.prog.last ≤ 153) ∧ ∀ x, ∀ y ∈ J.order x, y.r.attempts.length ≤ 32
/-- **A signature comes out under a stock key at the cap 16.** Among honest holders, each matrix has such a set-up on the written program, over an engine with this cap.
Let the matrix meet the premise on its terms, and let the key be short and not `LowBits.Unusual`. For each message, one batch of 32 attempts, new parts and gates and one run on `m`
attempts and `g` gates give a signature that the stock verifier accepts and the game counts as given, with chance at least 0.018, at all tables of the hash but a
set of measure `2⁻²⁵⁶`. -/
def SignsStockPart : Prop := OnCodes fun N f n fast => ∃ (Γ : Profile) (p : Prep.Plan Γ.N) (G : Engine Γ) (J : Mat → Setup Γ G),
  Among Γ N f n fast ∧ G.most = 16 ∧ G.Fits ∅ (q ^ 11) ∧ G.Sized ∧
  ∀ A, (J A).Written p ∧ (J A).Small A ∧ ∀ msg, ∃ x : (J A).Session, x.msg = msg ∧ (x.y.r.kept = 32 ∧ x.y.r.fresh = 32 ∧ x.y.r.gates = 32) ∧
    ∀ m g, 1 ≤ g → g ≤ m → m ≤ 16 → x.Takes ∅ 32 m g ∧
      ∀ (rho : Rho) (s : Pair), Further.Regular Γ.setting.B A → size s.1 ≤ 4 → size s.2 ≤ 4 → ¬ LowBits.Unusual (rho, A) s →
        tables {H | x.gets H ∅ (rho, A) s (x.signPart H ((rho, A), image A s) m g) < 0.018} ≤ 1 / 2 ^ 256
end ExactSeeds.Joined
