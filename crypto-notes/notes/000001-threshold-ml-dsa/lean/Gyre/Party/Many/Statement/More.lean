import Gyre.Party.Many.Statement.Claim
import Gyre.Standard.Statement
/-! # Many records on bytes: the numbers, the codes, the count of requests, `t₁` alone and FIPS 204 as written

The scope and the names are those of `Gyre.Party.Many.Statement.Claim`, and each claim holds for either width of masks. The step to `t₁` alone asks for
`n` more signatures, about `2 ^ 38` since the cone is void below `2 ^ 37.5`, and solves the linear programs of `Common.LowBits` for each key generation.
`pre` is the prefix of the probed messages and `R` the solver.

The step to FIPS 204 has the premises and terms in the header of `Gyre.Standard.Statement`: `X` holds two fixed functions in place of SHAKE256 and
SHAKE128, `b` bounds the standard's loops, and the term of each key generation holds `N + n + 3` distinguishers of SHAKE256. The adversary wins there
with bytes that Verify_internal accepts, and the forger below calls Sign_internal on any string. cSHAKE256 stays a random function that is independent of `X`. -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical
open Finset hiding image
open Gyre.Engine (Setup)
open Gyre.Records (Text)
open Gyre.Reshare (luck toOnline)
open Gyre.Party.Bridge (twins)
open Fips204 (ml65 verifyInternal decodeSig pkOf matrixOf)
open scoped BigOperators

/-- With at most 25 members in a record and `2 ^ 128` calls of the hash, the term for luck is at most `2 ^ -188`. All terms for the oracle are at most
`2 ^ -120` together, beside the chance of two equal link keys, and guesses of keys and seeds lead them. -/
def Small : Prop := ∀ (p : Setup) κ (K Q a F G : ℕ), p.T ≤ 25 → p.N ≤ 2 ^ 20 → p.rows ≤ 2 ^ 24 → K ≤ 2 ^ 40 → Q ≤ 2 ^ 128 → a ≤ 2 ^ 64 → F ≤ 2 ^ 64 → G ≤ 2 ^ 64 →
  let Q₀ := callsOf p Q a F; let a₀ := movesOf a G; let π := primitives p κ K
  ((p.T + 1) * (Q₀ + 3 * a₀) + (p.N + p.T) * (p.N + 5 * a₀)) * luck p ≤ 1 / 2 ^ 188 ∧
    Band.Records.Typed.oracle p π Q₀ a₀ + twins Q₀ + Drawn.guessed p K Q a ≤ 1 / 2 ^ 120 + K ^ 2 * π.clash
/-- The range of these numbers. Guesses of seeds cost at least `Q / 2 ^ 249` at each size, which is `2 ^ -121` at `2 ^ 128` calls of the hash. The term for
luck follows the caps on members and on bounds, and not the threshold. At `2 ^ 128` calls and `2 ^ 24` rows it lies between `2 ^ -85` and `2 ^ -84` for 128
members with a cap on bounds from 62 on, and passes `2 ^ -180` for 37 members with bound 12, where the threshold may be 25. At 128 members, `2 ^ 20` parties and
`2 ^ 40` link seeds the terms for the oracle pass 1 from `2 ^ 208` calls on. If one link key has chance at most `2 ^ -250`, `ahead` is at most `2 ^ -138`. -/
def Figures : Prop := ∀ (p : Setup) κ (K Q a F G : ℕ), let Q₀ := callsOf p Q a F; let a₀ := movesOf a G
  let z := ((p.T + 1) * (Q₀ + 3 * a₀) + (p.N + p.T) * (p.N + 5 * a₀)) * luck p
  Q / 2 ^ 249 ≤ Drawn.guessed p K Q a ∧
  (2 ^ 128 ≤ Q → p.rows = 2 ^ 24 → (p.T = 128 → 62 ≤ p.f → 1 / 2 ^ 85 ≤ z) ∧ (p.T = 37 → p.f = 12 → 1 / 2 ^ 180 ≤ z)) ∧
  (p.T ≤ 128 → p.N ≤ 2 ^ 20 → p.rows ≤ 2 ^ 24 → Q ≤ 2 ^ 128 → a ≤ 2 ^ 64 → F ≤ 2 ^ 64 → G ≤ 2 ^ 64 → z ≤ 1 / 2 ^ 84) ∧
  (p.T = 128 → p.N = 2 ^ 20 → K = 2 ^ 40 → 2 ^ 208 ≤ Q → 1 ≤ Band.Records.Typed.oracle p (primitives p κ K) Q₀ a₀) ∧
  (p.T ≤ 128 → K ≤ 2 ^ 40 → a ≤ 2 ^ 64 → kemSpread κ ≤ 1 / 2 ^ 250 → ahead p κ K a ≤ 1 / 2 ^ 138)

variable (p : Setup) (κ : Fixed) (K : ℕ) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (enc₀ : Text p (primitives p κ K).bare → Bytes)
  (𝒜 : Adversary p) (wide : Bool)
/-- The forger of the signer with `t` shown, for key generation `g`, as in `bound` and `wideBound`. -/
def forger (N L g : ℕ) : Fips204.Fixed.IdealForger := let W := World.plain H E; let S := ideal p κ K H E Ends enc₀ 𝒜 wide
  if wide then Band.toStock W L (Band.Reshare.toBand H E g N S) else Online.toStock W L (toOnline H E g N S)
/-- The other terms of these bounds: MLWE for short masks, ExpandA, the primitives and the oracle. -/
def others (NG N Q a F G L : ℕ) : ℝ := let W := World.plain H E; let S := ideal p κ K H E Ends enc₀ 𝒜 wide
  (if wide then NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) else
    ∑ g ∈ range NG, ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N S) τ) +
      NG * (N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) + N / 2 ^ 299)) + price p κ K H E Ends 𝒜 wide NG N Q a F G
/-- The bound against the signer on ideal draws with `t₁` alone. The share of atypical keys is a premise for fixed functions. -/
def highBound (NG N Q a F G L n : ℕ) (pre : Bytes) (R : LowBits.Solver) : ℝ := let W := World.plain H E
  ∑ g ∈ range NG, W.euf65 false L (LowBits.reduce W pre R n (forger p κ K H E Ends enc₀ 𝒜 wide N L g)) +
    NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) + others p κ K H E Ends enc₀ 𝒜 wide NG N Q a F G L
/-- The adversary of `game`, which gives the bytes of a signature. -/
abbrev Attacker (p : Setup) := (Fin p.N → Bytes) → Prog (Move p) Move.Reply (Bytes × Bytes × Bytes)
def decoded {p : Setup} (𝒜 : Attacker p) : Adversary p := fun ids => (fun r => (r.1, r.2.1, decodeSig r.2.2)) <$> 𝒜 ids
/-- `game` with the standard's verifier, under pkEncode of the seed and the high bits of `t`. -/
def onBytes (machine : Table → Machine) (wide : Bool) (X : Fips204.Xof) (b : Fips204.Bound) (NG N : ℕ) (𝒜 : Attacker p) : ℝ := Env.closed.Pr do
  let g ← sample (unif Table); let ids ← sample (unif (Fin p.N → Seed)); let links ← sample (unif (Fin K → Seed))
  let M := machine g
  let ((name, m, sig), s) ← (𝒜 (keys κ ids)).serve (answer κ K ids g M links wide) ⟨[], [], [], [], [], []⟩
  let some h := s.disk.find? fun x => (M.sharing x.held).name = name | pure False
  let k := M.sharing h.held
  pure (verifyInternal ml65 X b (pkOf false ((k.rho, matrixOf X.G b k.rho), k.t)).1 m sig = some true ∧
    s.Open κ ids (oracles κ g) M.sharing M.log NG N h m)

/-- No two typed inputs are absorbed as the same bytes, and no two signed texts have one encoding. -/
def OneToOne : Prop := (∀ p κ K wide (x y : Records.Typed.In p (primitives p κ K)) b, encode κ K wide x = some b → encode κ K wide y = some b → x = y) ∧
  enc.Injective
/-- Each forger of the stock signer asks for at most `N` signatures. -/
def Asks : Prop := ∀ p κ K H E Ends enc₀ 𝒜 wide (N L g : ℕ) pk, (forger p κ K H E Ends enc₀ 𝒜 wide N L g pk).Calls Sum.isRight N
/-- Against the signer with `t₁` alone, whose forgers ask for at most `N + n` signatures. -/
def HighBits : Prop := ∀ p κ K H E Ends dec enc₀ 𝒜 wide (NG N Q a F G L n : ℕ) pre R, Premises wide p κ K dec enc₀ 𝒜 Q a F G L →
  game p κ K (fun g => machine (oracles κ g) H E Ends dec) wide H E NG N 𝒜 ≤ highBound p κ K H E Ends enc₀ 𝒜 wide NG N Q a F G L n pre R ∧
  ∀ g pk, (LowBits.reduce (.plain H E) pre R n (forger p κ K H E Ends enc₀ 𝒜 wide N L g) pk).Calls Sum.isRight (N + n)
/-- Against FIPS 204 as written, with the terms of `Gyre.Standard`. -/
def ToStandard : Prop := ∀ p κ K Ends dec enc₀ (𝒜 : Attacker p) wide (NG N Q a F G n : ℕ) X b pre R, b.ball ≤ 256 →
  Premises wide p κ K dec enc₀ (decoded 𝒜) Q a F G b.tries →
  let H := X.out; let E := matrixOf X.G b; let B := forger p κ K H E Ends enc₀ (decoded 𝒜) wide N b.tries
  onBytes p κ K (fun g => machine (oracles κ g) H E Ends dec) wide X b NG N 𝒜 ≤
    ∑ g ∈ range NG, Standard.forging X b pre R n false (B g) N + others p κ K H E Ends enc₀ (decoded 𝒜) wide NG N Q a F G b.tries ∧
  ∀ g, Standard.Requests X b pre R n (B g) N
end Gyre.Party.Many
