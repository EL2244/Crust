import LargeTables.Statement.Programs.Ends
import Fips204.Statement.FromKeyOnly
/-! # Frazil for large groups: from the game to FIPS 204's own algorithms

`Unforgeable`, `Joined`, `Deployed` and `DeployedAll` end at key-only forgery with all of t shown, on ideal draws and a uniform matrix. The claims here carry the end on, by
`Fips204.FromKeyOnly`, to existential forgery against the standard's key generation and Algorithms 2 and 3 on bytes, under the standard's
public key, with bounded loops and the hedged signer. H and G are random functions, and adversaries are classical. The game counts a
forgery on any string M'. The forger against the standard signs and forges under the empty context, asks for 2^38 signatures and solves
linear inequalities, which is work that is not counted. The limits of the earlier statements stay. `EndAtStandard` fits each bound that holds `endTerm` and grows with it.
The join is written out for `Joined`, `Deployed` and `DeployedAll`, at the count of `ForgerWork`. -/
noncomputable section
namespace LargeTables
open Common Common.KeyOnly Finset
open MoulinCores (bits smoothFactor)
open Fips204 (Target)

/-- Forgery against the standard's algorithms, with the loss of the step at q calls and the term for collisions. -/
def standardTerm {p : Profile} (τ : Target) (C : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (q h m : ℕ) : ℝ :=
  τ.chance (forger C Q A) + τ.loss q + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512
/-- **The end term,** for each adversary of the ideal steps whose key-only forger makes at most q calls. `ForgerCalls` and `ForgerWork` give such counts. -/
def EndAtStandard : Prop := ∀ (τ : Target) (p : Profile) (C : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (q h m : ℕ),
  (∀ k, Law.Calls (fun _ => true) (forger C Q A k) q) → endTerm C Q A h m ≤ standardTerm τ C Q A q h m ∧ τ.Counts (forger C Q A) q
namespace Run
open SeedEngine LargeTables.Setting Run.Frame
open MoulinTables (ChainsFit)
/-- **One key, from the standard's own algorithms.** With w requests for Commit, List or Number, which are among the m moves by their definitions, the key-only forger makes at most h + 544 w calls. -/
def JoinedToStandard : Prop := ∀ (τ : Target) (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (C C' : Finset p.Party) (Q : ℕ) (dealer : Bool)
  (P : F.Forger) (N : Setting.Counts) (h h' n m w : ℕ), Setup F X C C' → ChainsFit d → p.dev = devs d → Q ≤ 2 ^ 65 → P.Counts N → P.Calls h h' n m →
  P.Asks w → let m' := F.moves n m; let B := reduced X C C' Q dealer P
  τ.Counts (forger C Q B) (h + 544 * w) ∧ onMessages C C' Q X dealer (drawn d) P ≤ F.setting.bound N F.load +
    (if dealer then 0 else F.keyTerm ((N.hashes + 2 * N.steps) * (F.top + 4) + n + m) m) + factor dealer * (2 * (h' + m') * p.luck +
      Real.exp (Q * p.N * bits 88.4) * (p.floor Q h (17 * m') m' +
        smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * standardTerm τ C Q B (h + 544 * w) h (17 * m') ^ (1 - 1 / 256 : ℝ)))
/-- The count q and the loss of the step, up to 2^100 and up to 2^128 requests. -/
def StepSize (τ : Target) (q w : ℕ) : Prop :=
  (w ≤ 2 ^ 100 → q ≤ 2 ^ 128 + 2 ^ 110 ∧ τ.loss q ≤ 1 / 2 ^ 126) ∧ (w ≤ 2 ^ 128 → q ≤ 545 * 2 ^ 128 ∧ τ.loss q ≤ 1 / 2 ^ 117)
/-- **In numbers, at 67 of 100** and the caps of `Deployed`. Up to 2^100 requests the key-only forger makes at most 2^128 + 2^110 calls, and the step loses at most 2^-126. At the cap
on moves these are 545 · 2^128 and 2^-117. Guesses of the challenge win with about 2^-98 and 2^-89 at these counts (two calls a guess among 2^225.3 challenges, argued and not proved), so the forger's chance leads. -/
def DeployedToStandard : Prop := ∀ (τ : Target) (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (C C' : Finset p.Party) (Q : ℕ) (dealer : Bool)
  (P : F.Forger) (N : Setting.Counts) (h h' n m w : ℕ) (a : ℝ), Setup F X C C' → F.Sized → ChainsFit d → p.dev = devs d → Q ≤ 2 ^ 65 → P.Counts N →
  P.Calls h h' n m → P.Asks w → N.calls ≤ 2 ^ 128 → N.salts ≤ 2 ^ 128 → N.names ≤ 2 ^ 128 → h ≤ 2 ^ 128 → h' ≤ 2 ^ 128 → n ≤ 2 ^ 128 → F.moves n m ≤ 2 ^ 128 →
  let B := reduced X C C' Q dealer P; let q := h + 544 * w
  onMessages C C' Q X dealer (drawn d) P ≤ bits 120 + 1.0001 * Q * bits 165 +
    2 ^ (0.191 + a / 256) * max (standardTerm τ C Q B q h (17 * F.moves n m)) (bits a) ∧
  τ.Counts (forger C Q B) q ∧ StepSize τ q w
/-- **The same for k runs of key generation,** at the caps of `DeployedAll`. Each end term holds the loss, which up to 2^100 requests over all runs adds at most 2^-106 to the sum for
k = 2^20. An assumed bound for such forgers lies over the 2^-98 of guesses, so it sums to 2^-78 or more for k = 2^20 and to 1 near k = 2^98. -/
def AllToTarget : Prop := ∀ (τ : Target) (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (C C' : Finset p.Party) (Q k : ℕ) (P : F.Forgers k)
  (N : Setting.Counts) (h h' n m w : ℕ) (a : ℝ), Setup F X C C' → F.Sized → ChainsFit d → p.dev = devs d → Q ≤ 2 ^ 65 → P.Counts N → P.plain.Calls h h' n m →
  P.plain.Asks w → N.calls ≤ 2 ^ 128 → N.salts ≤ 2 ^ 128 → N.names ≤ 2 ^ 128 → h ≤ 2 ^ 128 → h' ≤ 2 ^ 128 → F.moves n (m + n) ≤ 2 ^ 128 →
  let m' := F.moves n (m + n); let q := h + 544 * w
  allOnMessages C C' Q X (drawn d) P ≤ bits 120 + k * (bits 121 + 1.0001 * Q * bits 165) +
    2 ^ (0.191 + a / 256) * ∑ i, max (standardTerm τ C Q (reducedAt X d C C' Q P i) q (h + 544 * m) (17 * m')) (bits a) ∧
  (∀ i, τ.Counts (forger C Q (reducedAt X d C C' Q P i)) q) ∧ StepSize τ q w
end Run
end LargeTables
