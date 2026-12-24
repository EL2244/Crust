import Graupel.Keygen.Program.Statement.Fixed
import Graupel.Keygen.Whole.Statement.Corollaries
/-! # Graupel with no dealer, on the lattice engine

Games 3 to 8 of Theorem 1 in proofs/graupel-keygen.md, the trapdoors of Game 2 and, on real messages, a part of Game 1, in a
coarser form and on a game with an ideal joint.
One committee runs rounds 0 to 22 on the engine, in the models of Joined and Fixed. Rounds 23 to 32 and signing are the game
of Whole.Statement.Game. The limits of these three files and of Whole.Statement.Claim hold here. The adversary is classical and
corrupts fewer than T parties before the game. A message counts as signed once all honest signers have answered one attempt
on the same pad inputs, also if the attempt is rejected.

*The joint.* Only the rows cross it. In the specification rounds 23 to 32 go on with the session's name, the digest, the pair
keys and the coin keys of rounds 0 to 22. Here they have ideal ones of their own, round 1 makes no keys, and no claim of this file takes
these steps. So neither game is the real protocol as a whole.
*One session.* Only the first session that passes round 22 goes on. One false bit in the reply to round 23 stops a party for
good, so the coordinator can push a committee out of the claim, and 816 of 100,000 honest keys leave it too. Restarts inside
rounds 0 to 22 are covered, and each adds h to n for h honest parties.
*Figures* (computed, with all advantages 0, ε = 2 ^ -131, qH ≤ 2 ^ 100 and M ≤ 2 ^ 64). A session needs n ≥ h. At n = h, one session with no
restart, the bound is near 2 ^ -128.8 at h = 1, 2 ^ -128.5 at 2, 2 ^ -125.8 at 25 and 2 ^ -123.6 at 128, where proofs/graupel-keygen.md has 2 ^ -128.8. At 128 it has
37,632 terms of LWE on ideal channels and 41,728 on real messages, where that file has 4,357. On real messages the figures take tags
of 256 bits and leave out the calls of G.
*Content.* Each solver of the engine's terms runs the later rounds and signing, and each solver of the later bound runs the
engine's simulator. So the terms mean something only if loads, the evaluator, the PRFs and the hashes are feasible programs.
Work is not counted. No claim shows that the joined game reaches a store. -/
noncomputable section
namespace Graupel.Keygen.Program.Dealerless
open Classical Finset Common Whole MoulinUnaided.EngineWire
open Moulin.Engine (soundnessError)
open MoulinUnaided.Engine.Shared (trapdoorTerms hidingTerms)
/-- A bound for adversaries over the ideal engine, by the evaluator's error ε, the calls of oracles and the messages. -/
abbrev Bound := ∀ T N C loads {E : Evaluator} (F : Primitives E), ℝ → Whole.Adversary T N C loads F → ℕ → ℕ → ℝ
variable (b : Bound)
/-- **With the engine's channels, echoes, tosses and reference string ideal**, for qH calls of oracles and streams, and M messages of the
later rounds together with the moves that ask for a pass. -/
def OnNetwork : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (ε : ℝ) R n
  (A : Attacker (single (host T N C loads F)) T N C R) (qH M : ℕ), Sized T N C → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε →
  (∀ i, Law.Calls (netMark (fun x => isOracle T N F (.inl x)) false) (A i) qH) →
  (∀ i, Law.Calls (netMark (fun x => !isOracle T N F (.inl x)) true) (A i) M) →
  let H := single (host T N C loads F); let ρ := rules T N C R n; let P := (draw H T N C R).after layout
  (((rest H T N C R).after layout).real ρ).chance A ≤ P.trapdoorTerms ρ A + soundnessError n +
    Moulin.Engine.factor n * (P.hidingTerms ρ A + b T N C loads F ε (reduce H T N C R n A) qH M)
/-- **With real messages in rounds 0 to 22**, for m ≤ R messages to honest parties in these rounds and q calls of G, as Asks and
Fixed.OnWire count them. It has content for L.first = 0. -/
def OnWire : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (ε : ℝ) R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits)
  (A : Asker (rest (single (host T N C loads F)) T N C R).face Γ _) (qH M m q : ℕ), Sized T N C → 0 ≤ ε → IdealKeygen.Blind E →
  IdealKeygen.Correct E ε → MoulinUnaided.EngineWire.Asks A m q →
  (∀ i, Law.Calls (wireMark (fun x => isOracle T N F (.inl x)) false) (A i) qH) →
  (∀ i, Law.Calls (wireMark (fun x => !isOracle T N F (.inl x)) true) (A i) M) →
  let H := single (host T N C loads F); let ρ := rules T N C R n; let K := (rest H T N C R).after layout; let P := (draw H T N C R).after layout
  let ν := naming L (setup T N C R); let B := Fixed.compileParts L (drawingParts Φ A)
  Fixed.wholeChance Φ ρ L K A ≤ trapdoorTerms ν ρ P B + soundnessError n + Moulin.Engine.factor n *
    (hidingTerms ν ρ P B + b T N C loads F ε (Fixed.reduce H T N C R n Φ L A) qH M) + Fixed.wholeCost Φ ρ L K A m q

/-- The bound of Whole.Unforgeable. -/
def plain : Bound := fun T N C loads _ F ε A qH M => let B := untied T N C loads F A
  checks (qH + M) + price (bound (calls (qH + 3 * M) (M + 1)) ε (IdealKeygen.outer F T N C B)
    (IdealKeygen.machinery F T N C B) (IdealKeygen.core F T N C B))
/-- The bound of Whole.UnforgeableWith. -/
def replaced (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Bound := fun T N C loads _ F ε A qH M =>
  let B := untied T N C loads F A
  checks (qH + M) + price (bound (calls (qH + 3 * M) (M + 1)) ε (IdealKeygen.outer F T N C B)
    (IdealKeygen.staying F T N C B + x ((IdealKeygen.Solver.generator F T N C).run B ()))
    (2 ^ (1.21 : ℝ) * y ((IdealKeygen.Solver.forger F T N C).run B)))
/-- LWE modulo 769 for the generator, and MLWE with SelfTargetMSIS or EUF-CMA for key-only forgery. These terms stay: ε, circular
security, the lock's problem, ring-LWE under ok, the PRF and the hash of signing, and all terms of the engine. The caps of
2 ^ 64 blocks and 2 ^ 60 attempts are those of the signing game. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, OnNetwork (replaced x y) ∧ OnWire (replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 →
    OnNetwork (replaced x (advStock passes pre S)) ∧ OnWire (replaced x (advStock passes pre S))
/-- The adversaries over the ideal engine keep the counts qH and M, so Whole.Costs and Whole.Solvers count their solvers' calls. -/
def Counts : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) R n (qH M : ℕ), let H := single (host T N C loads F)
  (∀ A : Attacker H T N C R, (∀ i, Law.Calls (netMark (fun x => isOracle T N F (.inl x)) false) (A i) qH) →
    (∀ i, Law.Calls (netMark (fun x => !isOracle T N F (.inl x)) true) (A i) M) →
    Whole.Counted T N C loads F (reduce H T N C R n A) qH M) ∧
  ∀ (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits) (A : Asker (rest H T N C R).face Γ _),
    (∀ i, Law.Calls (wireMark (fun x => isOracle T N F (.inl x)) false) (A i) qH) →
    (∀ i, Law.Calls (wireMark (fun x => !isOracle T N F (.inl x)) true) (A i) M) →
    Whole.Counted T N C loads F (Fixed.reduce H T N C R n Φ L A) qH M
end Graupel.Keygen.Program.Dealerless
