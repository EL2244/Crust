import Ml87.Nilas.Statement.Bound
import Ml87.ShortLived.Statement.Rows
-- A copy of `Nilas.Statement.Rows` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas at the rows of the specification, with ML-DSA-87 identity keys

The claims of `Nilas.Statement.Bound` with every premise met and the small terms summed. Beside the two prices named at
the end of this header, what is left are ML-DSA-87's own problems: EUF-CMA once for each identity key, MSIS for the strong form, and MLWE and SelfTargetMSIS once for each Offer,
which at `2^40` Offers is a loss of about 40 bits against one key. Stock ML-DSA-87 here means FIPS 204's algorithms with ideal
draws, a uniform matrix and any bound `L` on the signer's passes. The rows are those of the appendix of `specs/nilas.md`, and the figures do not reach category
5 (`Ml87.Main`). Two prices stay outside ML-DSA-87's problems: against quantum adversaries the solvers read tables of up to
`U (cap + 1) + cap` entries and keep private random functions on infinite domains, which a quantum-secure pseudorandom
function (or a function that is independent on many points) and quantum-accessible memory stand for (`Nilas.Statement.Quantum`); and `toKey` draws exact Gaussians, about
15 million coordinates at the first row, with no term for finite precision. -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Finset Function

/-- The parameters of a row, for the threshold `T`. The bounds hold for every `T`; the row's most signers matter only for
sessions to give signatures. -/
def rowParams (w : Row) (T : ℕ) : Params := ⟨T, w.cap, w.B, w.b, w.R, w.share, w.nonce⟩
/-- Identity keys are stock ML-DSA-87, whose signer gives up after `L` passes. -/
abbrev stock (L : ℕ) : SigScheme Bytes fun _ => Out := World.rom.mldsa false Stock.key L 75
instance (L : ℕ) : Inhabited (stock L).Sig := ⟨(⟨[], 0, fun _ => false⟩ : Sig)⟩
variable (w : Row) (T L n U : ℕ) (𝒜 : Adversary (rowParams w T) (stock L))
/-- The forgeries of identity keys, and MSIS if two signatures may be output. -/
def outer (m : ℕ) : ℝ := ∑ p ∈ range n, World.rom.euf87 false L (toEuf _ _ n p 𝒜) +
  if 1 < m then World.rom.msis87 (toMsis _ _ n 𝒜) else 0
/-- MLWE and SelfTargetMSIS, once for each Offer. -/
def lattice : ℝ := ∑ u ∈ range U, (max 0 (World.rom.mlwe87 (toKey w.widths (toCore _ _ n U u 𝒜))) +
  World.rom.stmsis87 (toSis w.widths (toCore _ _ n U u 𝒜)))

/-- **Against classical adversaries**, for at most `2^128` calls of the oracles in all and `2^40` Offers. -/
def AtRows : Prop := ∀ w ∈ rows, ∀ (T L n q qS U m : ℕ) (𝒜 : Adversary (rowParams w T) (stock L)),
  Counted _ _ 𝒜 q qS U m → calls (rowParams w T) n q qS m (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  chance _ _ n 𝒜 ≤ outer w T L n 𝒜 m + 1.004 * lattice w T L n U 𝒜 + 1 / 2 ^ 203
/-- **Against quantum adversaries** with `q` calls in superposition, in `d` layers, and `h` classical calls, where `N` bounds all
calls of the oracles, the game's own included. At `U = 2^40` and `d = 2^64` the last two terms come to about `2^-159` for
`N = 2^96` and `2^-122` for `N = 2^128`. By estimate, a search among challenges puts each SelfTargetMSIS term near `d N / 2^257`, so the sum passes 1 once `U d N` nears `2^257`: at `U = 2^40` it is about `2^-57` at the first point and `2^-25` at the second. The game and the reductions run the adversary's classical shadow. That each reduction
is then a quantum program is a separate claim. -/
def AtRowsQuantum : Prop := ∀ w ∈ rows, ∀ (T L n q d h qS U m N : ℕ)
  (𝒜 : Quantum.Attacker ((Rho × Mat) × List (stock L).PK) (Move (rowParams w T) (stock L)) Move.Reply (Output (stock L))),
  𝒜.Caps Move.isOracle 1 q d h → Moves _ _ 𝒜.shadow qS U m →
  q + h + own (rowParams w T) n qS m (2 * L + 4) ≤ N → d ≤ q → U ≤ N → N ≤ 2 ^ 256 →
  chance _ _ n 𝒜.shadow ≤ outer w T L n 𝒜.shadow m + 1.006 * lattice w T L n U 𝒜.shadow +
    N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359

/-! ## A nonce serves once -/
variable {IK : Type} {b : ℕ}
/-- The run holds no nonce at a number that it has not yet made. -/
def Run.Tidy (r : Run IK b) : Prop := ∀ k, r.made ≤ k → r.nonces k = none
/-- The nonce number `k` was made and is gone. -/
def Run.Used (r : Run IK b) (k : ℕ) : Prop := k < r.made ∧ r.nonces k = none
/-- Each step of a run, with the run afterwards. -/
inductive Next (P : Params) (a : Rho × Mat) (r : Run IK P.b) : Code IK P.b (Run IK P.b) → Prop
  | «open» S ds salt sum terms : Next P a r ((·.2) <$> «open» P S ds salt sum terms r)
  | finish ops : Next P a r ((·.2) <$> finish P a ops r)
  | commit y op : Next P a r ((·.2) <$> commit P a y op r)
  | reveal k salt ds sum ctx M : Next P a r ((·.2) <$> reveal P a k salt ds sum ctx M r)
  | answer k ops : Next P a r ((·.2) <$> answer P a k ops r)
/-- **Single use.** Whatever the oracles answer: a run starts tidy and stays tidy, an answered nonce is used, a used nonce
stays used under every step, and Answer refuses a used nonce. A refusal at the openings or at the ledger uses the nonce up
too, as the step shows; the claim needs it for a reply alone. -/
def SingleUse : Prop := ∀ (IK : Type) (P : Params) (a : Rho × Mat),
  (∀ p (L : Committee IK) i s op, Leaves (·.1.Tidy) (offer P a p L i s op)) ∧
  ∀ r : Run IK P.b, (∀ c, Next P a r c → (r.Tidy → Leaves Run.Tidy c) ∧ ∀ k, r.Used k → Leaves (·.Used k) c) ∧
    ∀ k ops, (r.Tidy → Leaves (fun x => x.1.isOk → x.2.Used k) (answer P a k ops r)) ∧
      (r.Used k → answer P a k ops r = pure (.error .ownCommitment, r))
end Nilas
