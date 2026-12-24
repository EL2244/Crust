import RobustTables.Statement.Requests
import Fips204.ReadsOn.Statement
/-! # Robust Frazil where SampleInBall reads on

The bound holds for every game that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace RobustTables.ReadsOn
open Common Common.KeyOnly _root_.ReadsOn MoulinTables MoulinTables.Wire Firm
open MoulinCores (bits)

/-- The step, for each sampler, h calls of H and r requests. The game makes at most 544 calls of H for a request, none for another move, and four to verify. -/
def Step : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (A : KeyShown → X.Player (Bytes × Sig)) (h r : ℕ),
  (∀ w, Law.Calls Sum.isLeft (A w) h) → (∀ w, Law.Calls (fun | .inr x => x.Requests | _ => false) (A w) r) →
  Within alone (game C C' Q ν A) (Pr (game C C' Q ν A) + (h + 544 * r + 4 : ℕ) / 2 ^ 425)
/-- The bound of `ByRequests`. -/
def Lead : Prop := ∀ (p : Profile) (X : Firm p) (d : MoulinTables.Chains) (C C' : Finset p.Party) (Q : ℕ) (a : ℝ)
  (A : KeyShown → X.Player (Bytes × Sig)), X.Fine C C' (bits 256) → p.N ≤ 25 → ChainsFit d → p.dev = devs 17 d → Q ≤ 2 ^ 65 →
  (∀ w, (A w).Calls (2 ^ 128) (2 ^ 128) (2 ^ 128)) → (∀ w, Law.Calls (fun | .inr x => x.Requests | _ => false) (A w) (2 ^ 100)) →
  let B := forger C C' Q (reduce C C' Q (drawn 17 d) (roundings 17) A)
  Within alone (game C C' Q (drawn 17 d) A) (1.003 * bits 94 + 1.002 * 2 ^ (0.19 + a / 256) *
    max (World.rom.mlwe65 (Ladder.toMlwe .rom true 55 B) + World.rom.stmsis65 (Ladder.toStmsis .rom true B) + bits 207) (bits a) +
    (2 ^ 128 + 544 * 2 ^ 100 + 4 : ℕ) / 2 ^ 425)
end RobustTables.ReadsOn
