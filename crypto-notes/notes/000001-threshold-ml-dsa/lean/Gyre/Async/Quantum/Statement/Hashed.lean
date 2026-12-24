import Gyre.Async.Quantum.Statement.HashedSimulator
import Gyre.Async.Statement.Game.Ordinary
import Common.OracleGames.Statement.HashChain
import Common.OracleGames.Statement.HideStems
/-! # Gyre with real digests of slices, leaves, keys, totals, nodes, vectors and calls

This module states the claims for the game `Hashed.real` of Gyre.Async.Quantum.Statement.HashedGame. That game is the
game of Gyre.Async.Statement.Game.Digests with hashes as in bytes A3 of the specification, and it puts no bound on
calls of oracles. A root, the hash of a slice, a key hash and the hash of a vector are numbers that a hash h gives. A
corrupt party may open them late, in part or never. Each call of a chain names the call before it by its head, and no
host reads behind a digest.

Engine, Unforgeable, Hosts and Classical follow Gyre.Async.Quantum.Statement.Rule, with the simulator `Hashed.sim`.
The term `unbound` appears once. The count q of calls stays a premise. The premises on calls are two rules on the
adversary:
- `HashChain.Resists` covers two equal heads among honest calls and lucky passes, with the counts `sizes`.
- `Hide.ResistsOn` holds at μ = 2^-256 and covers hidden parts of streams, leaves, key hashes and vectors.

What stays ideal. A session, an output, a header, a DEAL and a proof stand for their own digests, and so does the
digest of rule K4 in frames. An adversary names such a digest only with its bytes. So the claims hold for a variant of
the protocol that hashes these objects whole. They do not hold for the specification itself against quantum
adversaries.

What differs. The action names paths and totals at the time of a test, where the frames of the specification carry
them. The act good also accepts the counted header. A forward tests the first leaf. An echo of an honest prover's
proof that comes before the proof counts as an empty proof. Each of these changes allows more runs. -/
open Gyre.Async.Game Gyre.Async.Ordinary Common Common.Coin Common.HashChain
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game
variable {L : Type} [Field L] [Algebra Fq L]
/-- Holds for every call except an action. These are the calls of oracles. -/
def oracle (x : Call (V L)) : Bool := !(x matches .act ..)
/-- Forgets the use of a call of a stream by setting its last field to the point `.a 0`. It leaves all other calls
unchanged. -/
def stem : Call (V L) → Call (V L)
  | .stream s b i l key _ => .stream s b i l key (.point (.a 0))
  | x => x
/-- For each value `u` of the public functions, the adversary `𝒜` makes at most `q` calls of oracles and at most `a`
actions. -/
def Bounded (𝒜 : Adv L) (q a : ℕ) : Prop := ∀ u, (𝒜 u).Calls oracle q ∧ (𝒜 u).Calls (· matches .act ..) a
/-- The counts of `HashChain` for Gyre. They are given in the order of the fields of `HashChain.Sizes`:
- 31 bounds the calls of chains or of rule K4 in one action.
- 3 * 128 * 64 * 385 + 1 covers at most 3 * 128 * 64 trees of 385 items each, plus one vector.
- 2^16 bounds the inputs that an action looks at.
- The next field is 1 / 2^512.
- For part r the bound is 28 * eps / (6 * q^16) when r = 30, and 7 * eps / (6 * q^16) otherwise. Part 30 also holds
the calls of rule K4. -/
def sizes (p : Game.Setup L) : Sizes := ⟨31, 3 * 128 * 64 * 385 + 1, 2 ^ 16, 1 / 2 ^ 512,
  fun r => (if r = 30 then 28 else 7) * p.eps / (6 * Common.q ^ 16)⟩
/-- The two rules on an adversary with `a` actions. `Hide.ResistsOn` holds at μ = 2^-256 with the terms `x` and `e`.
`HashChain.Resists` holds with the bound `g`, for at most 2^16 inputs and at most 31 calls of chains or of K4 per action.
The rules hold for each `u`, and all three terms are nonnegative. -/
def Resists (p : Game.Setup L) (𝒜 : Adv L) (a : ℕ) (x e g : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ e ∧ 0 ≤ g ∧ ∀ u,
  Hide.ResistsOn stem (Hide.player oracle (𝒜 u)) (1 / 2 ^ 256) x e ∧
    HashChain.Resists oracle (· matches .hash _) (ofCoins (𝒜 u)) (sizes p) (2 ^ 16 * a) (31 * a) g
/-- `Close x e g left right` holds when `right` is not negative. It also requires that the probability `left`, less
`unbound` and `g`, is near `right` with `x` and `e` in the sense of `Near`. Here `right` holds signed terms. -/
def Close (x e g left right : ℝ) : Prop := 0 ≤ right ∧ Near (left - unbound - g) right x e
variable (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (𝒮 : User)
/-- The sum, over the `p.NC` commitments, of the signed MLWE terms `hides H` for the simulator `𝒮` under the test `test`. -/
def commitments (test : Test) : ℝ := ∑ j ∈ Finset.range p.NC, hides H (toHide Ex 𝒮 test j)
variable (L) [Fintype L]
/-- For a valid setup and a bounded adversary that meets both rules, the real game is close to the game against `sim` for
large `S`, up to the terms `x`, `e` and `g`. In the second game the commitments are drawn uniformly and opened truly.
The claim holds for the forgery test and for each test `D` of a forgery. -/
def Engine : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L) (q a : ℕ) x e g (test : Test), p.Ok → Bounded 𝒜 q a →
  Resists p 𝒜 a x e g → (test = forged ∨ ∃ D : Forgery → Bool, test = fun _ _ f => pure (D f)) →
  ∀ᶠ S in Filter.atTop, Close x e g (Coin.Pr (real p H Ex S 𝒜 test))
    (Circuit.PrH H (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (sim p H S 𝒜) test B))
/-- Theorem (U) for this game, for at least 6 passes. For large `S`, the probability of a forgery in the real game is
close to the commitment term plus `Ordinary.terms`. The forger built from `sim` makes at most `p.N` calls that satisfy
`Sum.isRight`. -/
def Unforgeable : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L) (q a passes : ℕ) x e g, p.Ok → Bounded 𝒜 q a →
  6 ≤ passes → Resists p 𝒜 a x e g → (∀ᶠ S in Filter.atTop, Close x e g (Coin.Pr (real p H Ex S 𝒜 forged))
    (commitments p H Ex (sim p H S 𝒜) forged + terms p H Ex (sim p H S 𝒜) passes)) ∧
  ∀ S i pk, (Gyre.Online.toStock _ passes (forger H Ex (sim p H S 𝒜) i) pk).Calls Sum.isRight p.N
/-- The game keeps its state at a call of an oracle, and `answer` is pointwise. At a stream or at `h`, `answer` and
`reply` return the value of the table at the called input. `answer` passes a call of FIPS 204's hash on. `many` passes
a call `.hash x` on to `out` unchanged. -/
def Hosts : Prop := ∀ (p : Game.Setup L) u H h h' τ τ' ς π, (∀ x σ, oracle x → (reply p u H h τ ς π x σ).2 = σ) ∧
  Pointwise oracle (· matches .hash _) 1 (answer p u H h h' τ τ' ς π) ∧
  (∀ s b i l key v m σ, answer p u H h h' τ τ' ς π (.stream s b i l key v) m = pure (τ (.stream s b i l key v), m) ∧
    (reply p u H h τ ς π (.stream s b i l key v) σ).1 = τ (.stream s b i l key v)) ∧
  (∀ x m σ, answer p u H h h' τ τ' ς π (.hash x) m = pure (h x, m) ∧ (reply p u H h τ ς π (.hash x) σ).1 = h x) ∧
  (∀ x m, answer p u H h h' τ τ' ς π (.fips x) m = (·, m) <$> Coin.call (Ask.hash x)) ∧
  ∀ (Q : Type) (R : Q → Type) (out : (x : Arith.Call) → Coin.Prog Q R x.Reply) mix outer x g,
    many out u mix outer (.hash x) g = (·, g) <$> out (.hash x)
/-- A program with `q` calls of oracles, `qh` of them calls of `h`, meets both rules. It does so with `x = 0`, `e = q /
2^256`, and the bound `g` given in the statement. This bound is linear in `p.eps` and adds a term in the square of the
calls over 2^512. -/
def Classical : Prop := ∀ (p : Game.Setup L) (𝒜 : Adv L) (q qh a : ℕ), Bounded 𝒜 q a →
  (∀ u, (𝒜 u).Calls (· matches .hash _) qh) → Resists p 𝒜 a 0 (q / 2 ^ 256)
    ((qh + 31 * a) * (28 * p.eps / (6 * Common.q ^ 16)) + (2 ^ 16 + 1) * (qh + 2 ^ 16 * a) ^ 2 / 2 ^ 512)
end Gyre.Async.Hashed
