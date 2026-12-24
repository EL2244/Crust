import RobustTables.Statement.Claims

/-! # Robust Frazil: the calls of the forger, counted by requests

`ToLattices` charges the key-only forger 36,992 calls of the hash for each move beside the oracles, calls of `H₊` and reads of known values among them, which need no honest party. Only three
moves make the reduction call the hash: Commit, List and the later requests on a list. Each is a message to an honest holder. This file counts them apart. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (bits)
/-- The calls of `Signers` that can reach the hash. -/
def Hashes {p : Profile} : Call p → Bool | .commit .. | .list .. | .step .. => true | _ => false
/-- Requests for Commit, for List and for the later messages of a list, refused ones among them. -/
def Firm.Move.Requests {p : Profile} {X : Firm p} : X.Move → Bool | .commit .. => true | .late (.call x _) => Hashes x | _ => false
open Firm

/-- **The forger calls the hash at most `h + 1,088 r` times,** for `h` calls of the adversary and `r` such requests, whatever its other moves number. -/
def RequestCalls : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (μ : PMF Shift)
  (A : KeyShown → X.Player (Bytes × Sig)) (h r : ℕ), (∀ w, Law.Calls Sum.isLeft (A w) h) → (∀ w, Law.Calls (fun | .inr x => x.Requests | _ => false) (A w) r) →
  ∀ k, Law.Calls (fun _ => true) (forger C C' Q (reduce C C' Q ν μ A) k) (h + 1088 * r)
/-- **The bound at `2^128` calls and moves of each kind,** among up to 25 holders, at `ε = 2^-256`, up to `2^65` attempts and `2^100` requests. A forgery has a chance of at most
`2^-93.99` and 1.002 times the advantages of the two solvers and `2^-207`, raised by `0.19 + a/256` bits from `2^-a` on. The forger under the solvers calls the hash at most
`2^128 + 2^111` times. -/
def ByRequests : Prop := ∀ (p : Profile) (X : Firm p) (d : MoulinTables.Chains) (C C' : Finset p.Party) (Q : ℕ) (a : ℝ)
  (A : KeyShown → X.Player (Bytes × Sig)), X.Fine C C' (bits 256) → p.N ≤ 25 → ChainsFit d → p.dev = devs 17 d → Q ≤ 2 ^ 65 →
  (∀ w, (A w).Calls (2 ^ 128) (2 ^ 128) (2 ^ 128)) → (∀ w, Law.Calls (fun | .inr x => x.Requests | _ => false) (A w) (2 ^ 100)) →
  let B := forger C C' Q (reduce C C' Q (drawn 17 d) (roundings 17) A)
  Pr (game C C' Q (drawn 17 d) A) ≤ 1.003 * bits 94 + 1.002 * 2 ^ (0.19 + a / 256) *
    max (World.rom.mlwe65 (Ladder.toMlwe .rom true 55 B) + World.rom.stmsis65 (Ladder.toStmsis .rom true B) + bits 207) (bits a) ∧
  ∀ k, Law.Calls (fun _ => true) (B k) (2 ^ 128 + 2 ^ 111)

end RobustTables
