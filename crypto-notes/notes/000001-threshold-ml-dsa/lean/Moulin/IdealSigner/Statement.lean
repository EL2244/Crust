import Quantum.Statement.Model
import Common.KeyOnly.Statement.Recovery
import Common.Hops.Statement.Reduction
import Moulin.IdealSigner.Statement.Reduction
/-! # Security of the ideal signer

An adversary that wins against the ideal signer gives a key-only forger against ML-DSA-65 that sees all of `t`, or a
finder of its key. It also gives solvers for ML-DSA-65's own MLWE and SelfTargetMSIS instances. The advantage `Y` of
these solvers enters at the power `(511/512)(1 - 1/α)` for a Rényi order `α` of the reader's choice. The first power pays
for rejection on the nearly Gaussian nonce, and the second for what share conversion opens.

The bound holds in the random oracle model, for classical adversaries and for quantum adversaries that call the
oracles in superposition and send classical messages.

What is left out, and where this differs from the proof in `proofs/moulin-signing.md`:
* One key and one honest party, fixed at the start. A win counts only on a key that key generation kept. A
  protocol that repeats a failed key generation plays this game once for each try, and its bound is the sum.
* A message counts as signed once it is committed to, also if the attempt is rejected or left. The simulator writes `H` at
  every commitment. `Statement/Released` states the sharper game, which counts a message at the release.
* The caller names the other parties' shares of all four nonces when a block starts, where the written functionality takes
  them at the opening of each attempt. The protocol names them at the final check of preprocessing, so it needs no more.
* The wide masks are exact Gaussians, and `Statement/Masks` charges the parties' sampler.
* The list of guessed keys may have any length.
* `H`, ExpandA and the hash of the weights are independent oracles. Signatures are decoded, and SampleInBall reads at most
  256 bytes.
* The solvers draw from exact distributions, among them the late seed given `ρ` and a coin of bias `p₀(v)`. Calls are
  counted, and running time is not. A quantum solver also simulates its two own oracles.
* Each share conversion is charged `α/10^12`, from the bound 250,040 on `‖s₁‖²`, which lies above the key test's cap of 181,888. Lemma 4 of `proofs/moulin-signing.md` charges a twelfth of
  that, from the range of the coefficients, which is worth 0.02 bit at the order `2^12`. The proof in that file is for classical adversaries, and
  `proofs/adaptive-quantum-moulin-unaided.md` treats quantum queries, which the claims here cover too.
* `Figure` is for the game on `μ`, before the steps of `Statement/Stock` and `Statement/Masks`. The game on messages adds the chance of a collision of `H` on 64 bytes, which exceeds 1 at
  `2^180` quantum calls, as it does for the standard signer. -/
noncomputable section
namespace Moulin.IdealSigner
open Common Classical

/-- The bound, for `Q_rs` resharings, `Q_s` attempts, the order `α` and the solvers' advantage `Y`. The term `(1 + Q_s)/2^198` is
the error of the rejection theorem, `2^-199` an attempt, with the share of matrices on which the dither does not smooth. -/
def bound (Qrs Qs : ℕ) (α Y : ℝ) : ℝ := Real.exp ((1 + Qrs) * α / 10 ^ 12) *
  ((1.0023 * (Y + 1 / 2 ^ 4000) ^ (511 / 512 : ℝ) + (1 + Qs) / 2 ^ 198) ^ (1 - 1 / α) + 1 / 2 ^ 1000)
variable (C : Caps) (A : Adversary)
/-- Key-only forgery with `t` in full, plus key recovery. -/
def toForgery : ℝ := World.rom.nma65 true ((forger C).run A) + KeyOnly.recovery World.rom Stock.key ((finder C).run A)
/-- MLWE plus SelfTargetMSIS, both at the parameters of ML-DSA-65's own proof. -/
def toLattices : ℝ := (World.rom.mlwe65 fun a t => (distinguisher C).run A (a, t)) +
  World.rom.stmsis65 fun a t => (solver C).run A (a, t)
/-- The claims for an adversary that sends `M` messages and gains at most `v` in the games on oracles. The term `search`
pays for a message whose `μ` equals `H(pk)`, and `collide` for two messages with one `μ`. -/
def Secure (α : ℝ) (v : Gains) (M : ℕ) : Prop :=
  (game C .mu).chance A ≤ bound C.resharings C.attempts α (toForgery C A + v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) ∧
  (game C .mu).chance A ≤ bound C.resharings C.attempts α (toLattices C A) ∧
  (game C .message).chance A ≤ (game C .mu).chance A + v.collide 1 (64 * (M + 2)) (1 / 2 ^ 512)
/-- At most `2^60` attempts and `2^64` blocks, and any order above 1 up to `2^16`. -/
def Range (α : ℝ) : Prop := C.attempts ≤ 2 ^ 60 ∧ C.blocks ≤ 2 ^ 64 ∧ 1 < α ∧ α ≤ 2 ^ 16
/-- **Classical adversaries** with `n` oracle calls. -/
def Classical : Prop := ∀ C α A n M, Range C α → (∀ i, Law.Calls Call.isOracle (A i) n) → Sends Call.isOracle A M →
  n + M ≤ 2 ^ 256 → Secure C A α (Gains.counted n) M
/-- **Quantum adversaries** with `n` calls in superposition in `d` layers and `h` classical calls. -/
def Quantum : Prop := ∀ C α (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M, Range C α →
  A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → n + h + M ≤ 2 ^ 256 →
  Secure C A.shadow α (Gains.quantum n d h) M
/-- The MLWE advantage is signed, yet the base of the power in the second bound is never negative. -/
def Positive : Prop := ∀ C A, 0 ≤ toLattices C A + 1 / 2 ^ 4000
/-- **In numbers**, for the game on `μ` at `2^22` resharings, `2^180` calls in all, with 64 counted for each message and 128 more, and the order `2^12`. The term
`2^-137` comes from `2^60` attempts and shrinks with their number. A search among the challenges forges here as under a stock key. By estimate its chance, and so the figure, passes 1/2 once `d n` reaches `2^225`, or `2^229` at three calls a try, which the caps admit (`Statement/Number`). -/
def Figure : Prop := ∀ C (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M, Range C 4096 → C.resharings ≤ 2 ^ 22 →
  A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → d ≤ n → n + h + 64 * (M + 2) ≤ 2 ^ 180 →
  let win := (game C .mu).chance A.shadow
  win ≤ 1.02 * (toForgery C A.shadow + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 137 ∧
    win ≤ 1.02 * (toLattices C A.shadow + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 137
/-- The simulator with the last step `last` answers an oracle call by at most one call, from the instance and at most 16
written values an attempt. It makes at most 64 calls for a message, and around a quantum adversary of the usual model with answers coded by type
it is a quantum algorithm with the adversary's number of quantum calls. -/
def Light {β : Type} (last : Output → Instance → State × Table → Code β) : Prop :=
  Hop.Reduction (reduction C last) Call.isOracle (fun _ => true) (reduction C last).run (fun u => (u.1, u.2.2))
    (fun d => {x | d.2 x ≠ none}.encard ≤ (16 * C.attempts : ℕ)) reading [Out, Mat, Weights] 1 64 1
/-- **The solvers are cheap.** -/
def Cheap : Prop := ∀ C, Light C lastForgery ∧ Light C lastKey ∧ Light C lastVerdict ∧ Light C lastTarget
end Moulin.IdealSigner
