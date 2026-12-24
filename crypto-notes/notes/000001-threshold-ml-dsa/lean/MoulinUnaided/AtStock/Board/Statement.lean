import MoulinUnaided.Refused.Late.Statement
import MoulinUnaided.Refused.Forms.Statement
/-! # Classical forgers over the board, at the standard's game

The quantum bounds over the board hold for a classical forger (the claims `Covers`), but their term for two messages with one `μ` is cubic in the classical
calls, as in quantum calls at free depth (`Cubic`). Here the endings in EUF-CMA of the stock signer are given for a forger with no quantum call, at the terms of `Composed`,
which are quadratic in its `h` calls and `M` moves (`Small`). The forgers against the stock signer are those of the quantum claims, so the claims `Programs` count
their calls. Each bound holds for the chance of the model and for the chance that commands to reshare do not void, with the limits that `Refused/Statement` and
`Refused/Late` list. An ending says nothing below about `N = 2^38` signatures, and the work to solve for `t₀` is not counted. -/
noncomputable section
namespace MoulinUnaided.AtStock.Board
open Common Common.Threshold Moulin
open IdealSigner (bound)

/-- **One attempt a request.** -/
def Single : Prop := ∀ Q C 𝒜 α h M pre S N L, Quantum.Inside Q 𝒜 α 0 0 h M → 814 ≤ L → L ≤ 2 ^ 64 →
  let x := bound Q.resharings Q.attempts α
    (IdealSigner.toStock Q.signer (Quantum.circuit Q C 𝒜 h M).shadow pre S N L + hashed h M / 2 ^ 512) + Q.extra h M
  forgery Q C 𝒜.shadow ≤ x ∧ Refused.forgery Q C 𝒜.shadow ≤ x
/-- **Requests with lists.** -/
def Listed : Prop := ∀ Q C (𝒜 : Lists.Forger Q) f α h M pre S N L, Q.names = 1 → IdealSigner.Range Q.signer α →
  𝒜.Caps Move.isOracle 1 0 0 h → Sends Move.isOracle 𝒜.shadow M → h + M + 558 * (64 * M) ≤ 2 ^ 256 → 814 ≤ L → L ≤ 2 ^ 64 →
  let B := (Quantum.circuit Q C (Lists.unlisted Q C 𝒜 f h M) (h + M) (64 * M)).shadow
  let x := bound Q.resharings Q.attempts α (IdealSigner.toStock Q.signer B pre S N L + hashed (h + M) (64 * M) / 2 ^ 512) + Q.extra (h + M) (64 * M)
  Lists.forgery' Q C 𝒜.shadow ≤ x ∧ Lists.Refused.forgery' Q C 𝒜.shadow ≤ x
open IdealSigner.Released (late toStock) in
/-- **Late approval.** -/
def Late : Prop := ∀ Q C 𝒜 α h M pre S N L, Released.Quantum.Inside Q 𝒜 α 0 0 h M → 814 ≤ L → L ≤ 2 ^ 64 →
  let x := bound Q.resharings Q.attempts α
    (late (toStock Q.signer (Released.Quantum.circuit Q C 𝒜 h M).shadow pre S N L + hashed h M / 2 ^ 512)) + Q.extra h M
  Released.forgery Q C 𝒜.shadow ≤ x ∧ Released.Refused.forgery Q C 𝒜.shadow ≤ x
/-- **The added terms** at `2^22` resharings, `2^55` batches, `2^60` attempts and `2^190` calls and moves, for single attempts and for lists. By estimate the forgers'
advantage reaches 1 below this count, at the level of a stock key. -/
def Small : Prop := ∀ (Q : Caps) h M, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 → h + M ≤ 2 ^ 190 →
  ∀ y ∈ [(h, M), (h + M, 64 * M)], Q.extra y.1 y.2 ≤ 1 / 2 ^ 71 ∧ hashed y.1 y.2 / 2 ^ 512 ≤ 1 / 2 ^ 300
/-- **A limit of the quantum bounds.** At free depth (`d = q`) their added terms are at least cubic in the calls, also with no quantum call (`q = 0`). They reach
`2^-71` at `2^146` calls and pass 1 at `2^170`, or at `2^163` in the sum over `2^22` keys. At any depth they pass 1 at `2^158` moves,
at `2^152` on lists, and at `2^150` in the sum over `2^22` keys. -/
def Cubic : Prop := ∀ (Q : Caps) (q h M : ℕ), let x := Quantum.added Q q q h M
  8 * (q + h : ℝ) ^ 3 / 2 ^ 512 ≤ x ∧ (2 ^ 146 ≤ q + h → 1 / 2 ^ 71 ≤ x) ∧ (2 ^ 170 ≤ q + h → 1 < x) ∧ (2 ^ 163 ≤ q + h → 1 < 2 ^ 22 * x) ∧
  ∀ d, (2 ^ 158 ≤ M → 1 < Quantum.added Q q d h M) ∧ (2 ^ 152 ≤ M → 1 < Quantum.added Q q d (h + M) (64 * M)) ∧
    (2 ^ 150 ≤ M → 1 < 2 ^ 22 * Quantum.added Q q d (h + 39 * M) (2 * M))
end MoulinUnaided.AtStock.Board
