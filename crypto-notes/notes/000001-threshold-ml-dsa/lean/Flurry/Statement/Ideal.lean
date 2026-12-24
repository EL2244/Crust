import Flurry.Statement.Simulator
import Common.Hops.Statement.Rules
/-! # The bound with ideal pair keys and vouches

This file bounds one forgery in the game with ideal set-up. `Strong` counts several signatures, and `Setup` has the full
game. The adversary's calls of the hashes enter through `Common.Rules` alone, which classical adversaries meet with
`Rules.counted` and quantum ones with `Rules.quantum` (`Setup.Adversaries`).

Units: loads and budgets count in `2^-32` at one root. `ShortLived.charge c j` bounds the load `|c(ζ_j)|²` of a challenge, and
`Flurry.charge e h` is one signer's part of a load.

What the reductions cost. Each one runs the adversary once, and `Hosts` counts its calls of `H`. Work is not counted. The
reductions draw exact Gaussians, the reduction for a key also continuous ones (`Machine.toMlwe`), which keeps the
distribution of its copy of the secret. `GridGame` puts a program that draws integers in its place, with a term for the cut.
Tables for the discrete distributions are left out. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
variable {G : Setting} {φ : Type}

/-- The group, the rows and the sampler: each row has `b` from 11 to 23 and widths of 128 or more, a piece has a first width of 64 or more,
and the sampler's
distributions are at most `1 + eS` times the exact Gaussians at each point. Only the rows for `T ≤ D ≤ N` are read, so a group
may repeat one of them elsewhere. -/
structure Setting.Fit (G : Setting) (eS : ℝ) : Prop where
  few : #G.C < G.T ∧ G.T ≤ G.N ∧ G.N < q
  row : ∀ D, 11 ≤ (G.row D).b ∧ (G.row D).b ≤ 23 ∧ 128 ≤ (G.row D).σ1 ∧ 128 ≤ (G.row D).σ2
  small : 0 ≤ eS ∧ 0 < G.P
  piece : ∀ x, G.piece x ≤ .ofReal (1 + eS) * gauss₂ G.π1 G.π2 x
  nonce : ∀ D x, (G.row D).nonce x ≤ .ofReal (1 + eS) * (G.row D).wide 1 x
  spread : 64 ≤ G.π1
/-- When a budget is spent, a piece keeps widths above `a₁` and `a₂`. -/
def Setting.Keeps (G : Setting) (a1 a2 : ℝ) : Prop := (G.machine a1 a2).Fits ∧ ∀ D,
  (G.row D).B / ((G.row D).σ1 ^ 2 - 4) < 1 / a1 ^ 2 - 1 / G.π1 ^ 2 ∧ (G.row D).B / ((G.row D).σ2 ^ 2 - 4) < 1 / a2 ^ 2 - 1 / G.π2 ^ 2
def Call.isHash : Call G → Bool | g _ | h _ => true | _ => false
def Call.isDraw : Call G → Bool | offer .. | commit _ | enter .. => true | _ => false
def Call.isReveal : Call G → Bool | reveal .. => true | _ => false
/-- `𝒜` makes at most `qS` calls that are no hash calls. At most `qD` of them ask for an offer, a token or an invitation, and at
most `v` for a Reveal. -/
def Sends (𝒜 : Player G φ) (qS qD v : ℕ) : Prop :=
  ∀ rho A, (𝒜 rho A).Calls (!·.isHash) qS ∧ (𝒜 rho A).Calls Call.isDraw qD ∧ (𝒜 rho A).Calls Call.isReveal v
/-- What the adversary gains from its hash calls in the five steps that touch the oracles: a collision of 64-byte digests,
hidden pair keys, hidden openings, pads that are functions of digests, and the points at which `H` is set. Fields in `X` stand
beside a root and fields in `E` under it. The rules give `factorX = 0`. -/
structure Losses where (collide pairX pairE seedX seedE factorX factorE point : NNReal)
/-- Their values under the rules `r`, for a game with `m` hash calls of its own, `n` parties, `qD` draws and `v` Reveals. -/
def Losses.of (r : Rules) (m n qD v : ℕ) : Losses :=
  ⟨(r.collide 1 m (1 / 2 ^ 512)).toNNReal, (r.hideX 1 m (1 / 2 ^ 256)).toNNReal, (r.hideE 1 m (1 / 2 ^ 256)).toNNReal,
    (r.hideX 1 m (qD / 2 ^ 384)).toNNReal, (r.hideE 1 m (qD / 2 ^ 384)).toNNReal, 0, (r.factor 1 m (2 ^ 512)).toNNReal,
    (r.set 2 m v (16 * (n + 1) * v / 2 ^ 1000)).toNNReal⟩
/-- The hash calls that the game makes itself, for `qS` requests and the last check. -/
def mine (G : Setting) (qS : ℕ) : ℕ := (2 * G.N + 8) * (qS + 1)
/-- The terms up to the guards: collisions, equal draws, and under the root the guessed tags and the rest. For a classical
adversary the terms beside the root are 0, and the root and the square cancel. -/
def guarded (G : Setting) (qS qD : ℕ) (b : Losses) (rest x : ℝ) : ℝ :=
  b.collide + (qD ^ 2 / 2 ^ 384 + G.N ^ 2 / 2 ^ 256) + (√(rest + G.N * qS / 2 ^ 256 + b.pairE) + x + b.pairX) ^ 2
/-- The lattice terms for keys: for each key, ML-DSA-65's MLWE, the term `last` of SelfTargetMSIS, and the chance that
another key has the same public key. -/
def keyTerms (a1 a2 : ℝ) (E : Event G) (𝒜 : Player G (Forgery G)) (v : ℕ) (last : ℕ → ℝ) : ℝ :=
  ∑ τ ∈ range G.U, rounding v * splitting a1 a2 *
    (World.rom.mlwe65 (toKey a1 a2 E 𝒜 τ) + rounding v * (last τ + G.U ^ 2 / 2 ^ 1000))
/-- The nonces of each row are wide enough for statistical deferral (`Pool.Smoothed`, `Pool.Wide`). -/
def Setting.Wide (G : Setting) : Prop := ∀ D, 9695 ≤ (G.row D).σ1 ∧ 1045.2 ≤ (G.row D).σ2
/-- The cost of deferring the nonces of `v` Reveals: a distance of `2^-220` for each on wide rows, and else one term of
ML-DSA-65's MLWE for each. -/
def deferred (E : Event G) (𝒜 : Player G (Forgery G)) (v : ℕ) : ℝ :=
  if G.Wide then v / 2 ^ 220 else ∑ ν ∈ range v, |World.rom.mlwe65 (toNonce E 𝒜 ν)|
/-- All terms, given those for keys: hidden openings, the sampler's factor, the set points and the deferred nonces. -/
def terms (eS : ℝ) (E : Event G) (𝒜 : Player G (Forgery G)) (qS qD v : ℕ) (b : Losses) (keys : ℝ) : ℝ :=
  guarded G qS qD b (qD ^ 2 / 2 ^ 385 + mine G qS * qS / 2 ^ 384 + b.seedE + b.factorE + (1 + eS) ^ (G.U + v) *
    (b.point + Real.exp (v / 2 ^ 97) * (deferred E 𝒜 v + keys))) (b.seedX + b.factorX)
/-- The adversary's hash calls obey the rules `r`. -/
abbrev Obeys (r : Rules) (𝒜 : Player G φ) : Prop := r.Bounds Call.isHash fun i : (Fin 32 → Fin 256) × Mat => 𝒜 i.1 i.2
/-- **Unforgeability with ideal set-up.** -/
def IdealBound : Prop := ∀ (G : Setting) eS a1 a2, G.Fit eS → G.Keeps a1 a2 →
  ∀ (𝒜 : Player G (Forgery G)) qS qD v r, Sends 𝒜 qS qD v → Obeys r 𝒜 →
  odds 𝒜 Forged ≤ terms eS Forged 𝒜 qS qD v (.of r (mine G qS) G.N qD v)
    (keyTerms a1 a2 Forged 𝒜 v fun τ => World.rom.stmsis65 (toSis 𝒜 τ))
/-- **Budgets hold in the game.** No Reveal runs under a key that lacks an honest maker's piece, and no key passes its
budget at any root, but by the small terms. -/
def Sure : Prop := ∀ (G : Setting), #G.C < G.T → 0 < G.P → ∀ (𝒜 : Player G (Forgery G)) qS qD v r, Sends 𝒜 qS qD v → Obeys r 𝒜 →
  odds 𝒜 (fun _ _ s => Broken s) ≤ guarded G qS qD (.of r (mine G qS) G.N qD v) 0 0
/-- **One key id, one set of makers.** Two honest keys with one key id have the same makers, and so the same row, but by the
same terms. -/
def OneRow : Prop := ∀ (G : Setting), #G.C < G.T → 0 < G.P → ∀ (𝒜 : Player G (Forgery G)) qS qD v r, Sends 𝒜 qS qD v → Obeys r 𝒜 →
  odds 𝒜 (fun _ _ s => ∃ κ κ' k k', s.keys κ = some k ∧ s.keys κ' = some k' ∧ k.kid = k'.kid ∧ k.D ≠ k'.D) ≤
    guarded G qS qD (.of r (mine G qS) G.N qD v) 0 0
/-- **The reductions' calls.** The simulator answers a hash call by at most two calls below and no change of state. For an
adversary with `q` hash calls on all paths of its program, each reduction calls `H` at most `q + 3 qS + 7` times. The bounds count hash calls only on the paths
whose draws can occur, and `IdealCalls` (in `Statement/Calls.lean`) gives the same count under that weaker premise. -/
def Hosts : Prop := ∀ G : Setting,
  (∀ (Z : Type) (V : Z → Type) A rho (core : Core G V), (∀ y, Law.Plain (fun _ => true) (core.h y) 1) →
    Law.Pointwise Call.isHash (fun _ => true) 2 fun x => (step (guard (sim A core)) rho A x).run) ∧
  ∀ (𝒜 : Player G (Forgery G)) (q qS qD v : ℕ), (∀ rho A, (𝒜 rho A).Calls Call.isHash q) → Sends 𝒜 qS qD v → ∀ E τ a t,
    let m := q + 3 * qS + 7
    Law.Calls (fun _ => true) (toNonce E 𝒜 τ a t) m ∧ (∀ a1 a2, Law.Calls (fun _ => true) (toKey a1 a2 E 𝒜 τ a t) m) ∧
    Law.Calls (fun _ => true) (toSis 𝒜 τ a t) m
end Flurry
