import LowerBounds.Leak.Statement.Standard
/-! # Sums of open sessions

A coalition opens `k` sessions whose commitments $\mathbf{w}_i = \mathbf{A}\mathbf{y}_i + \mathbf{y}'_i$ it sees whole before it
names the messages. It holds a part $\mathbf{s}_C$ of $\mathbf{s}_1$, and the honest signers answer
$\mathbf{z}_i = \mathbf{y}_i + c_i\mathbf{s}_H$ for the rest. It picks short factors $a_i$ and a public shift $m$, and searches
for messages whose challenges meet $\sum_i a_i c_i + m = c^\ast$, where $c^\ast$ is the challenge of a new message at the high
bits of $\sum_i a_i\mathbf{w}_i - m\mathbf{t}_1 2^d$. This file states the algebra behind that search in four claims.

**Limits.** There is no game here: the `c i` are any integer polynomials and the message is any string, so `SumVerifies` is
the correctness of one signature with linearity, and shows no forgery by itself. The cost of the search and the chance that
the premises on sizes and hints hold are not treated. One $\mathbf{s}_H$ serves all sessions, so sums solved signer by signer
and signer sets that change are not stated. The verifier is that of `Common.MLDSA` for ML-DSA-65 under a fixed hash
function. `Fips204.Main.agrees` ties it to the standard for $\omega = 55$, a matrix from ExpandA and a SampleInBall that
ends within 256 bytes. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Finset Common LowerBounds.Leak

/-- The product of two elements of $\mathbb{Z}[X]/(X^{256} + 1)$. -/
def times (a c : Poly) : Poly := fun k => ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * c e
/-- The signed monomial $X^g$, for $g$ in $[0, 512)$. -/
def mono (g : ZMod 512) : Poly := fun k => if g.val = k then 1 else if g.val = k + 256 then -1 else 0

/-- **Parity.** If `k` challenges of weight `τ`, each times a signed monomial, sum to a challenge of weight `τ`, then
$(k + 1)\tau$ is even. So for odd $\tau$ an exact sum with signed monomials has odd `k`. Parity is no defence: it does not
bind a shifted target or other factors. -/
def SumParity : Prop :=
  ∀ (τ k : ℕ) (g : Fin k → ZMod 512) (c : Fin k → Poly) (c' : Poly), (∀ i, c i ∈ Leak.Ball τ) → c' ∈ Leak.Ball τ →
    ∑ i, times (mono (g i)) (c i) = c' → Even ((k + 1) * τ)

/-- A key whose first part is split between honest signers and the coalition, with the honest nonces `y i`, the challenges
`c i` and the coalition's factors `a i` of `k` sessions. -/
structure Sessions (k : ℕ) where
  A : Mat
  sH : Vec 5 ℤ
  sC : Vec 5 ℤ
  s2 : Vec 6 ℤ
  y : Fin k → Pair
  c : Fin k → Poly
  a : Fin k → Poly

namespace Sessions
variable {k : ℕ} (S : Sessions k)
/-- The public vector $\mathbf{t} = \mathbf{A}(\mathbf{s}_H + \mathbf{s}_C) + \mathbf{s}_2$. -/
def t : Vec 6 Fq := image S.A (S.sH + S.sC, S.s2)
/-- What session `i` shows: the honest response. -/
def shown (i : Fin k) : Vec 5 ℤ := (S.y i).1 + scale (S.c i) S.sH
/-- The forger's commitment $\sum_i a_i\mathbf{w}_i$, from the opened commitments alone. -/
def target : Vec 6 Fq := ∑ i, scale (S.a i) (image S.A (S.y i))
/-- The forger's response $\sum_i a_i\mathbf{z}_i + c^\ast\mathbf{s}_C$, from what the sessions show and its own part of the key. -/
def response (c' : Poly) : Vec 5 ℤ := ∑ i, scale (S.a i) (S.shown i) + scale c' S.sC
/-- The gap $\sum_i a_i\mathbf{y}'_i + c^\ast(\mathbf{s}_2 - \mathbf{t}_0)$ between the commitment and the verifier's point. -/
def gap (c' : Poly) : Vec 6 ℤ := ∑ i, scale (S.a i) (S.y i).2 + scale c' (S.s2 - low S.t)
/-- The amount by which the challenges miss $c^\ast$. -/
def miss (c' : Poly) : Poly := c' - ∑ i, times (S.a i) (S.c i)
end Sessions

/-- **The verifier's point.** It lies at the forger's commitment less the gap, and less the miss times
$\mathbf{A}\mathbf{s}_H$. -/
def SumPoint : Prop :=
  ∀ (k : ℕ) (S : Sessions k) (c' : Poly), S.A.app (modq (S.response c')) - scale c' (scaleUp (high S.t)) =
    S.target - modq (S.gap c') - scale (S.miss c') (S.A.app (modq S.sH))

/-- **The sum verifies.** Fix a public shift `m`, and let the challenges with `m` sum to the challenge of the message `msg` at
the high bits of the forger's commitment less $m\mathbf{t}_1 2^d$. The case `m = 0` is an exact sum. The marked hint has a one
where the high bits of the verifier's point differ from those of the shifted commitment, and public values give it.
Response, gap and miss are taken at $c^\ast - m$. If the response is within the verifier's bound, the gap is below $\gamma_2$,
and the marked hint has at most `ω` ones, then the verifier accepts the response with this hint. -/
def SumVerifies : Prop :=
  ∀ (H : Bytes → Out) (ω k : ℕ) (S : Sessions k) (m : Poly) (ρ : Rho) (msg : Bytes),
    let pk := PK.of (ρ, S.A) S.t
    let w1 := highBits (S.target - scale m (scaleUp (high S.t)))
    let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ msg)) ++ w1Encode w1))
    let c' := sampleInBall (H ct)
    let z := modq (S.response (c' - m))
    let h := markHint pk.A pk.t1 w1 c' z
    S.miss (c' - m) = 0 → size (S.response (c' - m)) < 524288 - 196 → size (S.gap (c' - m)) < 261888 → weight h ≤ ω →
    accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) ω pk msg ⟨ct, z, h⟩ = pure True

/-- **Sizes add over the sessions.** With signed monomials as factors, honest responses of size at most `B`, second nonces
of size at most `B'`, and $\lVert\mathbf{s}_C\rVert \le \eta$, $\lVert\mathbf{s}_2\rVert \le 4$, the response has size at most
$kB + 49\eta$ and the gap at most $kB' + 200{,}900$. These are worst cases for an exact sum, short shares and a stock
$\mathbf{s}_2$. At the widths of Gaussian pieces whose honest sum passes with chance 0.99 they certify a few sessions only,
and do not reach the 15 or 63 sessions of `proofs/lower-bounds/open-sessions.md`. -/
def SumSizes : Prop :=
  ∀ (k : ℕ) (S : Sessions k) (g : Fin k → ZMod 512) (o : Out) (B B' η : ℕ), (∀ i, S.a i = mono (g i)) →
    (∀ i, size (S.shown i) ≤ B) → (∀ i, size (S.y i).2 ≤ B') → size S.sC ≤ η → size S.s2 ≤ 4 →
    size (S.response (sampleInBall o)) ≤ k * B + 49 * η ∧ size (S.gap (sampleInBall o)) ≤ k * B' + 200900

end LowerBounds.Rounds
