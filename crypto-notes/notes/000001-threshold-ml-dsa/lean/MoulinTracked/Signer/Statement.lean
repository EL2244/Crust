import Moulin.IdealSigner.Statement.Stock
import MoulinTracked.Signer.Statement.Reduction
import MoulinTracked.Statement.Rejection
/-! # Security of the ideal signer, from the rejection theorem of its nonce

An adversary that wins against the ideal signer of a kit gives a key-only forger against ML-DSA-65 that sees all of `t`, or a
finder of its key, and it gives solvers for ML-DSA-65's own MLWE and SelfTargetMSIS instances. `General` takes the rejection theorem
of the kit's source as a premise, with facts on the test and on the dithers. `Lines18`, `Lines35` and `Four` have no premise left.
`Statement/Tie` shows that the game at the nonce of four attempts is that of `Moulin.IdealSigner` at one size.
The advantage `Y` of the solvers enters at the power `((a - 1)/a)(1 - 1/α)`, for the order `a` of the rejection theorem and an order `α` of
the reader's choice for share conversion.

This game is no protocol. Here one honest party adds the whole dither, and the pick reads the packed parts of `w`. In 18 directions
`Block.secure` joins it to sessions of one block over ideal preprocessing, and in 35 directions no specified protocol plays it.
The nonces on lines are also specified for majority Moulin, which rounds the summed `w` once and splits the
dither among several honest parties. No claim covers the signer of that form. The profile of 35 directions is meant for a
split dither alone.

What is left out is what the header of `Moulin.IdealSigner.Statement` lists, and more.
* All blocks under a key come from one kit and have one row. Majority Moulin opens a batch of four on its own nonce after a failed
  set, so a cheater can force two nonces under one key. That case is not covered.
* The public part of a block is a trusted uniform draw. The step to it from a hash of a committed coin is not covered.
* The game that counts a message at its release, strong unforgeability, the parties' sampler of wide masks and SHAKE128 under
  ExpandA are covered in `Moulin.IdealSigner` for the nonce of four attempts alone.
* At most `2^60` attempts are opened, about `2^59.2` signatures. The larger caps count the attempts that drawn blocks hold.
* Calls are counted, and running time is not. For each block the solvers draw both parts and evaluate the kit's nonce `m` times, which
  is arbitrary code for a general kit. -/
noncomputable section
namespace MoulinTracked.Signer
open Common Moulin Classical
open IdealSigner (Caps Output Table Code Instance)
open scoped ENNReal
variable [K : Kit]

/-- The order `a`, a factor `c` and an added term `e` of the rejection theorem over all blocks and attempts. -/
structure Loss where (a : ℕ) (c e : ℝ)
/-- The bound, for `Q_rs` resharings, the order `α` and the solvers' advantage `Y`. The factor `exp ((1 + Q_rs) α/10^12)` and `2^-1000` pay for share
conversion, `1.0001` for the samplers of the dithers, `2^-4000` for written points of `H` that were called before and for a
uniform `t` with a valid key, and `2^-198` for matrices on which
the dither does not smooth or two offsets meet. -/
def bound (l : Loss) (Qrs : ℕ) (α Y : ℝ) : ℝ := Real.exp ((1 + Qrs) * α / 10 ^ 12) *
  ((1.0001 * (l.c * (Y + 1 / 2 ^ 4000) ^ (((l.a : ℝ) - 1) / l.a) + l.e) + 1 / 2 ^ 198) ^ (1 - 1 / α) + 1 / 2 ^ 1000)
variable (C : Caps) (A : Adversary)
/-- Key-only forgery with `t` in full, plus key recovery. -/
def toForgery : ℝ := World.rom.nma65 true ((forger C).run A) + KeyOnly.recovery World.rom Stock.key ((finder C).run A)
/-- MLWE plus SelfTargetMSIS, both at the parameters of ML-DSA-65's own proof. -/
def toLattices : ℝ := (World.rom.mlwe65 fun a t => (distinguisher C).run A (a, t)) +
  World.rom.stmsis65 fun a t => (solver C).run A (a, t)
/-- The claims for an adversary that sends `M` messages and gains at most `v` in the games on oracles. -/
def Secure (l : Loss) (α : ℝ) (v : Gains) (M : ℕ) : Prop :=
  (game C .mu).chance A ≤ bound l C.resharings α (toForgery C A + v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) ∧
  (game C .mu).chance A ≤ bound l C.resharings α (toLattices C A) ∧
  (game C .message).chance A ≤ (game C .mu).chance A + v.collide 1 (64 * (M + 2)) (1 / 2 ^ 512)
/-- The claims under the caps `cap`, for each order above 1 up to `2^16`: for classical adversaries with `n` oracle calls, and for
quantum adversaries with `n` calls in superposition in `d` layers and `h` classical calls. -/
def Holds (cap : Caps → Prop) (l : Caps → Loss) : Prop := ∀ C α, cap C → 1 < α → α ≤ 2 ^ 16 →
  (∀ A n M, (∀ i, Law.Calls Call.isOracle (A i) n) → Sends Call.isOracle A M → n + M ≤ 2 ^ 256 → Secure C A (l C) α (Gains.counted n) M) ∧
  ∀ (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M, A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M →
    n + h + M ≤ 2 ^ 256 → Secure C A.shadow (l C) α (Gains.quantum n d h) M
/-- The MLWE advantage is signed, yet the base of the power in the second bound is never negative. -/
def Positive : Prop := ∀ [Kit] C A, 0 ≤ toLattices C A + 1 / 2 ^ 4000
open LowBits in
/-- The two forgers against a stock signer that makes at most `L` attempts, with the losses, as in `Moulin.IdealSigner.toStock`. Each asks
for `N` signatures and solves a linear program for the low part of `t`, and the term `cone N` vanishes from `N = 2^38` on. The second signs
with the key that it found in up to `2^17` passes. `Cheap` does not count the calls of this step. -/
def toStock (pre : Bytes) (S : Solver) (N L : ℕ) : ℝ :=
  World.rom.euf65 false L (LowBits.reduce .rom pre S N (silent .rom ((forger C).run A))) +
  World.rom.euf65 false L (LowBits.reduce .rom pre S N (silent .rom (KeyOnly.signWith .rom pre (2 ^ 17) ((finder C).run A)))) +
  2 * (1 / 2 ^ 200 + cone N + N / 2 ^ 512) + 1 / 2 ^ 171
/-- **The first ending, carried to EUF-CMA of the stock signer.** -/
def ToStock : Prop := ∀ [Kit] C A pre S N L, 814 ≤ L → L ≤ 2 ^ 64 → toForgery C A ≤ toStock C A pre S N L
/-- **The bound at the standard's game**, wherever the claims hold, for quantum adversaries and so for classical ones. -/
def AtStock : Prop := ∀ [Kit] cap (l : Caps → Loss), Holds cap l → ∀ C α (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M pre S N L,
  cap C → 1 ≤ (l C).a → 0 ≤ (l C).c → 0 ≤ (l C).e → 1 < α → α ≤ 2 ^ 16 → A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M →
  n + h + M ≤ 2 ^ 256 → 814 ≤ L → L ≤ 2 ^ 64 → (game C .mu).chance A.shadow ≤ bound (l C) C.resharings α
    (toStock C A.shadow pre S N L + (Gains.quantum n d h).search 1 (64 * (M + 2)) (1 / 2 ^ 512))

/-! ## The premises -/
/-- The test of an attempt under the key `s`. An action is a pair `(v, c)`, and the shift is read as `ν/(1 - 1/P)`. -/
def test (s : Pair) : Moulin.Rejection.Test (Fp × Challenge) 1 where
  ν a := (1 - 1 / (Moulin.P : ℝ))⁻¹ • Moulin.Rejection.real (shift row a.2.1 s)
  p₀ a _ := publicChance a.1
  p a _ x := ((unif Coin).toOuterMeasure {u | Accepts row a.1 (a.1 - (linearForm a.2.1 (cross row x s) (gram row s) + noise u))}).toReal
/-- For each valid key that passes the key test, the test is fair at a bound of at most `B0`, and flat at `D`. -/
def Tested (B0 : ℝ) (D : ℝ≥0∞) : Prop := ∀ s : Pair, size s.1 ≤ 4 ∧ size s.2 ≤ 4 → KeyTest s →
  ∃ B, 0 < B ∧ B ≤ B0 ∧ Rejection.Fair K.source (test s) B ∧ Rejection.Flat (test s) D
/-- The chain `d` has at most 21 weights that the sampler can draw, and leaves the width `f` once the normal part is split off. -/
def Roomy (d : ℕ × ℕ) (Λ f : ℕ) : Prop := 0 < f ∧ 1 ≤ d.1 ∧ d.2 ≤ Sampler.w (d.1 + 1) ∧ (Sampler.weights d.1 d.2).length ≤ 21 ∧
  (f : ℝ) ^ 2 + (q * Λ / Moulin.P * √(K.source.variance / K.source.split)) ^ 2 ≤ IdealSigner.width d ^ 2
/-- The dithers leave one of the three pairs of widths from which all matrices but a fraction `2^-200` are smooth. -/
def Dithered : Prop := ∃ f ∈ [(9182, 1193), (9716, 1050), (7127, 1391)], Roomy K.d₁ K.size.lift₁ f.1 ∧ Roomy K.d₂ K.size.lift₂ f.2
/-- **Any kit.** The rejection theorem charges `s` and `e` for each of `charged n Q` among `n` blocks, and `u` for each of `Q` uses. -/
def General : Prop := ∀ [K : Kit] (B0 : ℝ) (D : ℝ≥0∞) (a : ℕ) (s u e : ℝ) (charged : ℕ → ℕ → ℕ), 0 < K.source.variance →
  0 < K.source.split → 2 ≤ a → 0 ≤ s → 0 ≤ u → 0 ≤ e → (∀ n Q, charged n Q ≤ n) → Tested B0 D → Dithered →
  Rejection.Bounded K.source B0 D (fun n Q ε => .ofReal ((1 + s) ^ charged n Q * (1 + u) ^ Q) ^ (1 / (a : ℝ)) *
    ε ^ (((a : ℝ) - 1) / a) + charged n Q * .ofReal e) (fun _ _ => True) →
  Holds (fun C => K.m * C.blocks ≤ 2 ^ 69 ∧ C.attempts ≤ 2 ^ 60) fun C => let n := charged C.blocks C.attempts
    ⟨a, ((1 + s) ^ n * (1 + u) ^ C.attempts) ^ (1 / (a : ℝ)), n * e⟩

/-! ## In numbers -/
/-- The drawn blocks hold at most `N` attempts, and at most `2^60` are opened. -/
def Within (N : ℕ) (C : Caps) : Prop := K.m * C.blocks ≤ N ∧ C.attempts ≤ 2 ^ 60
/-- **18 directions.** The added term is that of all blocks that the cap allows. -/
def Lines18 : Prop := letI := lines18
  Holds (Within (2 ^ 60)) (fun _ => ⟨1680, 1.040, 1 / 2 ^ 130⟩) ∧ Holds (Within (2 ^ 64)) fun _ => ⟨672, 1.216, 1 / 2 ^ 131⟩
/-- **35 directions.** -/
def Lines35 : Prop := letI := lines35
  Holds (Within (2 ^ 60)) (fun _ => ⟨464, 1.037, 1 / 2 ^ 128⟩) ∧ Holds (Within (2 ^ 64)) fun _ => ⟨256, 1.355, 1 / 2 ^ 128⟩
/-- **The same rows with an added term for each block that may be drawn.** -/
def PerBlock : Prop :=
  (letI := lines18; Holds (Within (2 ^ 60)) (fun C => ⟨1680, 1.040, C.blocks * (59 / 2 ^ 188)⟩) ∧
    Holds (Within (2 ^ 64)) fun C => ⟨672, 1.216, C.blocks * (29 / 2 ^ 192)⟩) ∧
  letI := lines35; Holds (Within (2 ^ 60)) (fun C => ⟨464, 1.037, C.blocks * (29 / 2 ^ 185)⟩) ∧
    Holds (Within (2 ^ 64)) fun C => ⟨256, 1.355, C.blocks * (57 / 2 ^ 190)⟩
/-- The game on `μ` at `2^22` resharings, `2^180` calls in all, with 64 counted for each message and 128 more, and the order `2^12`: a factor `k`, a power `p` and `1.05 * 2^-E`. -/
def InNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ C (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M, Within N C →
  C.resharings ≤ 2 ^ 22 → A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → d ≤ n → n + h + 64 * (M + 2) ≤ 2 ^ 180 →
  let win := (game C .mu).chance A.shadow
  win ≤ k * (toForgery C A.shadow + 1 / 2 ^ 148) ^ p + 1.05 / 2 ^ E ∧ win ≤ k * (toLattices C A.shadow + 1 / 2 ^ 4000) ^ p + 1.05 / 2 ^ E
/-- **In numbers**, on lines. -/
def Figure : Prop := (@InNumbers lines18 (2 ^ 60) 1.06 0.9991 130 ∧ @InNumbers lines18 (2 ^ 64) 1.24 0.9982 131) ∧
  @InNumbers lines35 (2 ^ 60) 1.06 0.9975 128 ∧ @InNumbers lines35 (2 ^ 64) 1.38 0.9958 128
/-- **The nonce of four attempts**, with one size under the key, where `Moulin.IdealSigner` lets both sizes serve it. -/
def Four : Prop := ∀ k, letI := four k
  Holds (Within (2 ^ 66)) fun C => ⟨512, 1.0023, C.attempts / 2 ^ 199⟩
/-- The simulator with the last step `last` is light, as in `Moulin.IdealSigner.Light`. -/
def Light {β : Type} (last : Output → Instance → State × Table → Code β) : Prop :=
  Hop.Reduction (reduction C last) Call.isOracle (fun _ => true) (reduction C last).run (fun u => (u.1, u.2.2))
    (fun d => {x | d.2 x ≠ none}.encard ≤ (16 * C.attempts : ℕ)) reading [Out, Mat, Weights] 1 64 1
/-- **The solvers are cheap.** -/
def Cheap : Prop := ∀ [Kit] C, Light C lastForgery ∧ Light C lastKey ∧ Light C lastVerdict ∧ Light C lastTarget
end MoulinTracked.Signer
