import Ml87.Glaze.Centred.Game.Statement.Reductions
import Ml87.Glaze.Steps.Statement.Chain
-- A copy of `Glaze.Centred.Game.Statement` at the constants of ML-DSA-87.
/-! # Glaze as a game with parties: unforgeability over an ideal check of scores

The adversary is the network and the coordinator, and it corrupts fewer than `T` parties at the start. It starts pools and sessions
in any order. It wins with a signature that the stock verifier accepts on a message that no honest party approved. A command to move the key, which
the parties refuse, makes it count as lost, and no forgery counts after it. The games are those of proofs/glaze.md, and this file covers Games 4 and 6 to 9 with
the parts of Games 1, 2 and 5 that pads, contents, masks and
the key check need. The verifier is that of ML-DSA-87, and the rows are the 14 for this format in specs/glaze-centred.md.

Read in this order: `Statement/Row`, `Key`, `Attempt` and `Protocol` (the scheme), `Terms` (four figures on one attempt), `Reductions`, and
this file. The game on attempts, its simulator and the two last reductions are in `JointTest/Statement/Core`. `Statement/Grid` has the end
at `T < N`, `Continuous` links it to real errors, `Pool` and `Realize` replace the check, `Rotation` and `Figures` bound the four figures, `Whole` and `All` join the layers, and `Honest` and
`Controls` show runs that sign and rules that are needed. The claims also read copies of shared modules at this format under `Ml87/Glaze`
(among them `Gyre/Links/Statement/Provider` and `Held`, `Mix` and `Nonce` in `JointTest/Statement`), and modules that are no copies, which `Ml87/Glaze/Main` names.

Two limits hold for all layers. The part of the key that `T - 1` parties lack is, given all estimates, narrower than a key of ML-DSA-87, so its MLWE is not the standard's instance
and no claim reaches category 5. SelfTargetMSIS has the shape and the bound of ML-DSA-87 and calls the hash twice, as the verifier does. `JointTest/Statement/Published` takes it
to the published form with one oracle, given a count of the forger's calls. No bound includes the price of this step.

One key serves the sets and rows of its list (`Dealer.listed`). For each pool the adversary names an order: a count of blocks, a listed row with its own length of blocks, width of cells and
widths of the nonce, a steering name and a file for the rules of steering.

What stays ideal in this layer.
* The check of scores: coins in shares, the toss, and proofs of the relation (`Protocol`).
* The dealer draws pieces, noises and pair keys and hands them out. It checks each listed set at each listed row of its size, and honest parties refuse other sets and rows. The matrix
  is uniform and apart from its seed.
* Hashes are random oracles on typed inputs with classical calls. Each use is an oracle of its own.
* Honest parties draw exactly, in real arithmetic, and a step runs whole on the latest state.
* The figures `Z`, `tail`, `fail` and `long` enter as bounds on named probabilities (`Chances`). `R` is the inverse of the chance that a deal passes
  (`Dealer.Sound`).
* The reductions draw exactly: uniform values, discrete Gaussians, deals, twists, `total`, heavy draws, and the draws of the parties whose code
  they run. Their hash calls are counted, and their time is not. The claims hold for each sampler of heavy draws that covers the weights up
  to a remainder `spill`, and the bound pays `Qa · spill` beside the key-only term. The exact one leaves none (`ExactCovers`) and has no
  program. `Statement/Heavy` writes out a loop with a cap on its rounds, whose exact draws and masses have no program, and bounds what it leaves out.

The claims hold for each party `j`, which only names the view that the simulator follows.
Letters: `q` oracle calls of the adversary and `qM` steps that it starts, `Qa` attempts in pools, `Qs` answered blocks, `T' ≥ T` signers in a set, `m = N - T + 1`, and `L` rounds
of the simulator's loop. The cap on the loop is a factor. At `Qa = 2⁷²` it is under `1 + 2⁻¹⁸` for `L = 2¹⁶ - 2`, which keeps the forger within
`2²² Qa` further calls, and it voids the bound at `L = 2¹⁵`. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real

/-- The figures of one claim: `R` for the key check, the four figures of `Chances`, the order `α`, the counts, and the mass that the sampler for heavy
draws may leave out. -/
structure Numbers where (R Z tail fail long α : ℝ) (Qa Qs L q qM : ℕ) (spill : ℝ := 0)
variable (Γ : Setting) (n : Numbers)
/-- The rows are rows of the table, and the figures bound what they name at each row. -/
structure Setting.Fits : Prop where
  row : Γ.ρ ∈ rows
  sized : Γ.Δ.OnRows
  dealer : Γ.Δ.Sound n.R
  chances : ∀ t, Chances (Γ.row t) Γ.R n.Z n.tail n.fail n.long
  covers : Γ.Covered n.Z n.spill
  order : 2 ≤ n.α ∧ n.α ≤ 2 ^ 28 ∧ 0 < n.L
namespace Numbers
/-- All oracle calls, and all calls of the game on attempts. -/
def calls : ℕ := n.q + 2 ^ 16 * (n.qM + 1)
def moves : ℕ := 2 ^ 5 * n.Qa + 1
def counts : Test.Counts := ⟨n.Qa, n.Qs, n.L⟩
/-- `e_s`. -/
def es : ℝ := smoothFactor (2⁻¹ ^ 110)
/-- `Λ_r / Q_s`, the price of one release. -/
def price (m : ℕ) : ℝ := releasePrice n.α (2 ^ (-40.5 : ℝ)) m
/-- The figures of the core for at most `m` honest signers. -/
def figures (m : ℕ) : Figures := ⟨m, es, n.Z, n.α, exp (n.α * n.price m), n.tail, 2⁻¹ ^ 110⟩
/-- Collisions and late preimages, guessed seeds and pair keys, matrices that do not smooth, challenge inputs that are not fresh,
long entries, failed honest proofs and wraps modulo `P`. -/
def small (m : ℕ) : ℝ := 3 * n.calls ^ 2 / 2 ^ 513 + (m + 1 + m.choose 2) * n.calls / 2 ^ 256 +
  (m + 1) * (2⁻¹ ^ 290 + freshTerm (n.figures m) n.counts n.calls n.moves) +
  n.Qa * (m * (n.long + es ^ 2 * n.fail) + es ^ m * n.tail)
/-- The bound, where `x` is the advantage of the key-only forger. -/
def bound (m : ℕ) (x : ℝ) : ℝ := n.small m + (n.Z * es ^ m) ^ n.Qa * exp (n.Qs * n.price m) *
  (loopFactor (n.figures m) n.L ^ n.Qa * n.R * (x + n.Qa * n.spill + (n.calls + 2 ^ 8 * (n.L + 2) * n.moves + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α)
end Numbers
variable {Γ}
/-- The adversary makes at most `q` oracle calls and starts at most `qM` steps of honest parties on each path. Its calls of the check are
not counted. -/
def Counted {α : Type} (A : Adversary (scheme Γ) α) : Prop :=
  ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (· matches .step ..) (A x) n.qM
variable (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (j : Party Γ.ρ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
/-- The chance of a forgery. -/
def advantage : ℝ := let M := model Γ n.Qa n.Qs; M.adv (world Γ).env C (M.unapproved 0) A
/-- The key-only forger, which gets the public key with `t`, all pieces but that of `U` and all estimates. -/
def forger : Deal Γ.ρ → Public → P (Bytes × Sig) :=
  (Γ.test U n.Z).forger n.counts (simulate U n.Z j n.Qa n.Qs (fill (model Γ n.Qa n.Qs) C A))
/-- One deal with no check, as the forger sees it, beside the key. -/
def shownDeal : PMF (Deal Γ.ρ × Pair) := (keyed Γ.ρ).map fun d => ((Γ.test U 1).seen d.1, d.2)

/-- A claim for all settings, corrupt sets `C` inside a set `U` of `T - 1` parties, and adversaries within the counts. -/
def Each (claim : ∀ (Γ : Setting) (_ : Numbers) (_ : Finset (Party Γ.ρ)) (_ : PieceSet Γ.ρ) (_ : Party Γ.ρ)
    (_ : Adversary (scheme Γ) (Forgery (types Γ))), Prop) : Prop :=
  ∀ Γ n C U j A, Γ.Fits n → C ⊆ U.1 → Counted n A → claim Γ n C U j A
/-- **Forgery reduces to key-only forgery.** -/
def ToKeyOnly : Prop := Each fun Γ n C U j A => advantage n C A ≤ n.bound Γ.ρ.m (keyOnly (shownDeal U) (forger n C U j A))
/-- **At `T = N`, forgery reduces to MLWE and SelfTargetMSIS.** MLWE has the shape of ML-DSA-87 and a Gaussian secret with the widths of the row
as its deviations, which are 1 and 1, or 1 and 0.663, on the three rows with `T = N`. SelfTargetMSIS is that of ML-DSA-87, in the form with two calls of the hash. Both reductions draw the other pieces. -/
def ToLattices : Prop := Each fun Γ n C U j A => Γ.ρ.T = Γ.ρ.N →
  let known := (shownDeal U).map (·.1); let B := forger n C U j A
  advantage n C A ≤ n.bound Γ.ρ.m (World.rom.mlwe (gauss₂ Γ.ρ.width.1 Γ.ρ.width.2) (fun a t => do
    let o ← sample known; accepting B o a (t + image a.2 o.secret)) + World.rom.stmsis87 (solving known B))
/-- The forger makes at most `(64 (L + 1) + 2) Qa` hash calls beside those of the run. -/
def ForgerCounts : Prop := Each fun _ n C U j A =>
  ∀ o k, Law.Calls (fun _ => true) (forger n C U j A o k) (n.calls + (64 * (n.L + 1) + 2) * n.Qa)

end Glaze.Game
