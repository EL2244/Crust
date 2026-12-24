import LargeTables.Statement.Programs.Ends
import Fips204.ReadsOn.Statement
/-! # Frazil for large groups where SampleInBall reads on

The bound holds for every game on the real engine that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace LargeTables.ReadsOn
open Common Common.KeyOnly SeedEngine _root_.ReadsOn LargeTables.Setting Run Run.Frame
open MoulinTables (ChainsFit Shares)
open MoulinCores (bits)

/-- The step, for each sampler. The game makes at most 544 calls of H for a move, and four to verify. -/
def Step : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (Q : ℕ) (dealer : Bool) (ν : Shares → PMF Pair) (P : F.Forger)
  (h h' n m : ℕ), P.Calls h h' n m → WithinHosted (real C C' X.profile) alone (Frame.play C C' Q F.mailPorts dealer ν P)
    (onMessages C C' Q X dealer ν P + (h + 544 * m + 4 : ℕ) / 2 ^ 425)
/-- The bound of `Run.ToStandard`. -/
def Lead : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (C C' : Finset p.Party) (Q : ℕ) (dealer : Bool) (P : F.Forger)
  (N : Setting.Counts) (h h' n m w L : ℕ) (a : ℝ) pre S, Setup F X C C' → F.Sized → ChainsFit d → p.dev = devs d → Q ≤ 2 ^ 65 → P.Counts N → P.Calls h h' n m →
  P.Asks w → N.calls ≤ 2 ^ 128 → N.salts ≤ 2 ^ 128 → N.names ≤ 2 ^ 128 → h ≤ 2 ^ 128 → h' ≤ 2 ^ 128 → n ≤ 2 ^ 128 → F.moves n m ≤ 2 ^ 128 →
  814 ≤ L → L ≤ 2 ^ 64 → let B := forger C Q (reduced X C C' Q dealer P)
  WithinHosted (real C C' X.profile) alone (Frame.play C C' Q F.mailPorts dealer (drawn d) P) (bits 120 + 1.0001 * Q * bits 165 +
    2 ^ (0.191 + a / 256) * max (lastTerm L pre S B h (17 * F.moves n m)) (bits a) + (h + 544 * m + 4 : ℕ) / 2 ^ 425)
end LargeTables.ReadsOn
