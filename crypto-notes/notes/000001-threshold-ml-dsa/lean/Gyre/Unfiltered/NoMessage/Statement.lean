import Gyre.Unfiltered.NoMessage.Verifier
/-! # The unfiltered circuit reduces to a forgery with no signing oracle

The circuit, the game and `toMasks` are those of `Gyre.Unfiltered.Statement`, whose limits stand here. A win needs a
signature within the verifier's limit of 55 hints. The bound ends in a forgery under a stock key with no signing
query, in place of the two terms for the key. That forger gets all of t, and the matrix is drawn apart from the seed.
So the target is the no-message game with t given, not forgery from the encoded public key, and no theorem here ties
it to `Common.World.nma65`. The reductions to MLWE run `limited`, which replaces an output with too many hints. -/
open Common Common.Coin
noncomputable section
namespace Gyre.Unfiltered.NoMessage
open Classical Finset

/-- The success probability of a forger `B` against a stock key. The forger receives rho, A and t = A s1 + s2 in full, and
it calls only H. It must pass the stock verifier (Verify_internal), including its limit on hints. The game draws rho
and A uniformly, as in the base game. -/
def forges (B : Stock.Seed → Mat → Vec 6 Fq → Coin.P Forgery) : ℝ := Coin.Pr do
  let A ← Coin.unif Mat; let rho ← Coin.unif Stock.Seed; let s1 ← box 5 (-4) 8; let s2 ← box 6 (-4) 8
  let t := A.app s1 + s2
  Stock.verify rho A t (← B rho A t)
/-- The real game of the base model, in which a win also requires at most 55 hints. -/
def real (𝒜 : Attacker) : Coin.P Bool := do
  let A ← Coin.unif Mat
  game 𝒜 A (fun s1 t => (t, fun s r mu => pure (finish A t s1 r mu, s))) false fun rho t f s => do
    pure ((← wins A rho t f s) && decide (Stock.hints f.h ≤ 55))
/-- The adversary `𝒜`, changed so that each output with more than 55 hints becomes an output whose z is the constant
524092. The verifier rejects that z. -/
def limited (𝒜 : Attacker) : Attacker := fun rho A t v =>
  (fun f => if Stock.hints f.h ≤ 55 then f else { f with z := fun _ => 524092 }) <$> 𝒜 rho A t v
/-- The forger built from an adversary. It runs key generation (`setup`) only for its two openings, and it outputs an
empty forgery if setup fails. It gives the adversary the stock key's t. It keys its answers with the first 64 bytes of
H on the encoded public key. It draws each attempt from t, as `toKey` does. -/
def toForger (𝒜 : Attacker) (rho : Stock.Seed) (A : Mat) (t : Vec 6 Fq) : Coin.P Forgery := do
  let (opened, some _) ← Stock.setup A | pure ⟨[], [], 0, fun _ => false⟩
  let tr := take 64 (← Coin.call (pkEncode rho t))
  Prod.fst <$> (𝒜 rho A t opened).serve (respond tr (draw A 0 0 t (fun _ => none) fun _ => True))
    ⟨fun _ => prepare A, [], fun _ => none⟩
/-- The claim for an adversary that calls H at most qH times and submits at most N messages. The bound has four terms:

- the success of the forger `toForger 𝒜`;
- one MLWE term for each attempt τ < N and each value of `second`, taken on the masks of `limited 𝒜`;
- the term N(qH + 3N + 4)/2^1023, which pays for an input (mu, w1) of H that is queried before its attempt;
- the term (qH + 3N + 4)^2/2^512, which pays for an answer of H whose first 64 bytes equal those of another answer or
of the public key.

The probability that `real` succeeds is at most the sum of these terms. The claim also states that the forger makes at
most qH + 2N + 1 calls. -/
def Unforgeable : Prop := ∀ (𝒜 : Attacker) (qH N : ℕ),
  (∀ rho A t v, (𝒜 rho A t v).Calls (· matches .hash _) qH ∧ (𝒜 rho A t v).Calls (· matches .message ..) N) →
  Coin.Pr (real 𝒜) ≤ forges (toForger 𝒜)
         + ∑ τ ∈ range N, ∑ second, mlwe (box 5 (-16) 31) (box 6 (-64) 127) (toMasks (limited 𝒜) τ second)
         + N * (qH + 3 * N + 4) / 2 ^ 1023 + (qH + 3 * N + 4) ^ 2 / 2 ^ 512
  ∧ ∀ rho A t, (toForger 𝒜 rho A t).Calls (fun _ => true) (qH + 2 * N + 1)
end Gyre.Unfiltered.NoMessage
