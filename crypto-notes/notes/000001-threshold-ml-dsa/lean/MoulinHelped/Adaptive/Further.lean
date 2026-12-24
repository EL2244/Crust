import MoulinHelped.Adaptive.Statement
/-! # Helped Moulin under corruption during the game: further forms of the claims

The first bound of `Statement` from EUF-CMA of the stock signer and from ML-DSA-65's own lattice problems, the shape of the forger and of
the finder as algorithms, and the figure for the error of the checks and MACs. The second reduction is shown to be an algorithm up to its
finder: its last step, up to 2^17 passes of the signer, has no count here, and `Adaptive/Counted` counts it. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Common Finset Shared.Games Moulin.Proof MoulinMajority.Reduction

/-- From EUF-CMA of the stock signer with the standard's public key and at most L passes of its loop. The reduction first asks for 2^38
signatures and finds t₀ with any solver S of linear inequalities, which is polynomial work. It is not counted here,
and `Adaptive/Counted` counts the rest of the reduction and leaves the prices of the solver and of a signature free. -/
def UnforgeableFromStock : Prop := ∀ G A n M, CountedFalls G A n M → ∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 → (gameFalls (stock false false)).chance A ≤
  lossFalls G (fun κ => World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom (forgerFalls G false κ A))) +
    1 / 2 ^ 199 + fixedPoint n M) + collision n M
/-- From ML-DSA-65's own instances of MLWE and SelfTargetMSIS. -/
def UnforgeableFromLattices : Prop := ∀ G A n M, CountedFalls G A n M → (gameFalls (stock false false)).chance A ≤
  lossFalls G (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (forgerFalls G false κ A)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (forgerFalls G false κ A)) + fixedPoint n M) + collision n M
/-- The simulator, which first trims the adversary's output. -/
def trimmedFalls (G : Setup) (all : Bool) :=
  ({ simulatorFalls G with last := fun o z => (simulatorFalls G).last (trim all o) z } : Layer ..)
/-- The forger as one layer. -/
def forgingFalls (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (trimmedFalls G all).comp ((oneKey C κ).comp ((KeyOnly.coreFor C).comp (KeyOnly.solverFor C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩))))
/-- The finder of keys, which the second reduction runs, as one layer. -/
def findingFalls (G : Setup) (κ : ℕ) := let C := G.caps
  (trimmedFalls G true).comp ((oneKey C κ).comp ((keyFree C).comp (KeyOnly.solver C fun o s => (o.2.find? (Box.Finds s.A s.T ·)).getD 0)))
/-- The forger is the run of one layer, which answers an oracle call by a value or by one call and makes at most 4,522 (M + 2) calls of its
own for M moves and falls. One fall may make more than 4,522, since it closes rounds that earlier moves opened. So around a quantum
adversary it is a quantum algorithm with two calls in two layers for each of the adversary's, and with one where the adversary's register
codes the answers of all oracles. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) all κ, ∃ ans, Hop.Reduction (forgingFalls G all κ) Act.isOra (fun _ => true)
  (forgerFalls G all κ) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Chain.Written G.caps ·.2.2.2) ans KeyOnly.kinds 1 4522 1
/-- The same holds of the finder. -/
def FinderIsAlgorithm : Prop := ∀ (G : Setup) κ, ∃ ans, Hop.Reduction (findingFalls G κ) Act.isOra (fun _ => true)
  (fun A => KeyOnly.finder G.caps (seenFrom G true κ A)) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set))
  (Chain.Written G.caps ·.2.2.2) ans KeyOnly.kinds 1 4522 1
/-- All six bounds follow from the simulation. -/
def FromSimulation : Prop := SimulatedFalls →
  Unforgeable ∧ UnforgeableQuantum ∧ Secret ∧ SecretQuantum ∧ UnforgeableFromStock ∧ UnforgeableFromLattices
/-- The game answers an oracle call by one call at the same point, with no draw and no change of state. -/
def OraclesPassed : Prop := ∀ (G : Setup) (α : Type) (last : α → Stand G → Box.X Bool) z s,
  (gameFalls last).host (.move (.online (.ora z))) s = .ask (.inr z) fun o => .ret (o, s)
/-- A fit committee has at most 128 parties and at most 2^127 sets of at most f parties. So the error of the check and of the tag test
is at most 2^-202 for each party's part in a run that the setup's cap allows, beside 2^-168 for the MACs and verdicts of four rounds. -/
def Figure : Prop := ∀ G : Setup, G.Fit → G.sets ≤ 2 ^ 127 ∧ fallError G ≤ G.maxRuns / 2 ^ 202 + G.maxRuns / 2 ^ 168
end MoulinHelped.Adaptive
