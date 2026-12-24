import Graupel.Proof.TwoRealSpec
import Graupel.Statement.Circuit.LastStage
/-! # Graupel's circuit: what it means for an evaluator to run it

The file gives the test on a block's noise bounds and the relation `Follows`, which `Evaluator.RunsCircuit` reads. An
evaluator follows a program if it passes a block exactly when the block's 98 bounds pass the test, and if each block
that passes holds the outputs of some run of the program on the table's rows, with stored bounds at or above the exact
bounds of the run.

`Follows` is a premise on code. It takes in the derived keys and seed ciphertexts, each rounding, the last stage and
the floating-point arithmetic of the bounds. The program is a transcription of the reference code, and no proof here
shows that this code follows it. The last part of the file states steps of the proof that a key inside its bounds and
a block that passes give the phases of `Evaluator.Right`.

As fields of the structures, `x` is the nonce, `u` its correlation with the signing key, `l` the value v, and `b` the
reject bit, which is 1 less the accept bit. Elsewhere `b` names a bit pattern, a list of bounds or a block. The flag
`sub` marks a ciphertext under the opening key ok. The head of an attempt is the part of v that needs no challenge:
the noise E plus the mask r, less a constant. -/
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Graupel.Proof.Rows Mldsa.LawG.VG
open Common (Pair q)
open Graupel (chance)
open Graupel (RQ)
open Graupel (Streams)
open Graupel (Within)
open Graupel.Proof.Two.Actual (engine setup Host Promises KeptAll)
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Proof.Up.Held (added)

/-- The significand of the binary64 value with the bit pattern `b`, with its leading bit if the value is normal. -/
def mantissa (b : ℕ) : ℕ := b % 2 ^ 52 + if 0 < b / 2 ^ 52 then 2 ^ 52 else 0
/-- The real number that the bit pattern `b` stands for, if it is a finite binary64 value that is not negative. -/
def float (b : ℕ) : ℝ := mantissa b * 2 ^ ((max (b / 2 ^ 52) 1 : ℕ) - 1075 : ℤ)
/-- The value of `b` in units of 2 ^ (-170), rounded up, for values under 2 ^ (-117). -/
def steps (b : ℕ) : ℕ := let s := 905 - max (b / 2 ^ 52) 1; (mantissa b + 2 ^ s - 1) / 2 ^ s
/-- The 14 bounds of one attempt, as bit patterns of binary64 values: on 40 u, on the head, on the one-hot vector and on
the eleven polynomials of the nonce. Each bounds the error of one read-out, as a fraction of Q. -/
structure Bits where (u head hot : ℕ) (x : Fin 11 → ℕ)
/-- The test on the bounds of one attempt, which compares bit patterns as integers. The first three bounds are at most
their thresholds, and each bound on the nonce is at most the threshold of the head. When the eleven bounds on the
nonce are rounded up to multiples of 2 ^ (-170), their squares add up to at most 2 ^ (-243). -/
def Bits.Pass (b : Bits) : Prop := b.u ≤ 0x3969FDF8BCCE533D ∧ b.head ≤ 0x3866A09E667F3BCC ∧ b.hot ≤ 0x3840000000000000 ∧
  (∀ j, b.x j ≤ 0x3866A09E667F3BCC) ∧ ∑ j, steps (b.x j) ^ 2 ≤ 2 ^ 97
/-- Bounds that pass are at most 2 ^ (-104.3), 2 ^ (-120.5) and 2 ^ (-123), and those on the nonce have Euclidean norm at
most 2 ^ (-121.5). Used in the proof alone. -/
def Verdict : Prop := ∀ b : Bits, b.Pass → float b.u ≤ 2 ^ (-104.3 : ℝ) ∧ float b.head ≤ 2 ^ (-120.5 : ℝ) ∧
  float b.hot ≤ 2 ^ (-123 : ℝ) ∧ ∑ j, float (b.x j) ^ 2 ≤ (2 ^ (-121.5 : ℝ)) ^ 2

variable {K : ℕ} {Z : Band K} {dS : Fin K → ℂ}
/-- The dealt rows of `G` under the evaluation key sk, in the table's order: the digits of seven switching keys, the three
seed rows, the five key rows and the row of Γ. -/
def Ground.listed (G : Ground) : List (RingSk × RingSk) := ([0, 2, 3, 4, 5, 6, 7].flatMap fun i =>
  (List.range (Name.dealt i).rows.length).map (G.key (.dealt i))) ++ List.ofFn G.seed ++ List.ofFn G.sbar ++ [G.gamma]
/-- Both halves of each dealt row of `G` reduce to those of the table: the rows under sk, and the rows of the switching
key from sk to ok. -/
def Lifts (T : Up.Table (engine Z dS)) (G : Ground) : Prop :=
  (∀ i : Fin rowsUnderSk.length, RingSk.reduce _ (G.listed.getD i 0).1 = T.main i ∧ RingSk.reduce _ (G.listed.getD i 0).2 = T.a i) ∧
  ∀ i : Fin rowsUnderOk.length, RingSk.reduce _ (G.key .ks1 i).1 = T.sub.1 i ∧ RingSk.reduce _ (G.key .ks1 i).2 = T.a'.1 i
/-- The dealer's secrets as the noise analysis reads them: sk, ok, the values of the seed rows, the signing key and Γ. The
values of the 48 derived seed ciphertexts are set to 0 here. Used in the proof alone. -/
def hidden (κ : Up.Keys (engine Z dS)) : Hidden := ⟨RingSk.element κ.x.1, RingOk.element κ.x', κ.x.2, κ.k.s, κ.k.γ, 0⟩
/-- The key is inside its bounds. The inner product of Γ with the autocorrelation of each good challenge is at most 2 ^
26.9 in size. Each lift of the table's rows meets `Dealt`: sk, ok, the values of the seed rows and the signing key are
inside their bounds, and the rows have short errors. The table may carry added errors under ok that spare the
switching key to ok. Used in the proof alone. -/
def Fine (κ : Up.Keys (engine Z dS)) : Prop := (∀ c, GoodChallenge c → |((∑ i, autocorrelation c i * κ.k.γ i : ℤ) : ℝ)| ≤ 2 ^ (26.9 : ℝ)) ∧
  ∀ d G, d.1 = 0 → Lifts (added κ.table d) G → Dealt G (hidden κ)
/-- The dealer's key is outside these bounds with chance at most 2 ^ (-130.91). Used in the proof alone. -/
def Rare : Prop := ∀ K (Z : Band K) dS, chance (Two.Actual.keys (engine Z dS)) (¬ Fine ·) ≤ .ofReal (2 ^ (-130.91 : ℝ))

/-- The wires that hold a block's results: the two ciphertexts of the nonces under ok, u and the head of each attempt, and
`holder`, the second ciphertext of the nonces before its switch to ok, whose free rows hold the one-hot vectors. -/
structure Outputs where (x : ℕ → ℕ) (u heads : Fin 7 → ℕ) (holder : ℕ)
/-- Wire `i` is written by the program and stands at level 6 with the plaintext modulus π ^ 4. It has no special primes,
no open term of a key switch and no open part on the seed rows, and it is under ok exactly if `sub` holds. -/
def Final (P : Program) (ws : ℕ → Wire) (i : ℕ) (sub : Bool) : Prop :=
  i < P.length ∧ (ws i).level = 6 ∧ (ws i).Settled ∧ (ws i).e = 4 ∧ (ws i).sub = sub ∧ (ws i).claim.seeds = 0
/-- The weights that read polynomial `j` of the nonce of attempt `k`. -/
def xWeights (k : Fin 7) (j : Fin 11) : Weights := fun t => readWeights k j t
/-- The ciphertexts that an evaluator gives for one block: the eight of the nonces, that of v for each attempt and
challenge, and that of 1 - b for each attempt and range of v. -/
structure Answers where (x : Fin 8 → RQ × RQ) (l : Fin 7 → Challenge → RQ × RQ) (b : Fin 7 → Fin 32 → RQ × RQ)
/-- The answers come from a run of the program `P` on the rows `G`, with the wires `ws` and the key switches `sw` of the
last stage. The 17 derived keys and the 48 seed ciphertexts are made from the dealt rows, each step runs by its rule,
`sw` is a rounded key switch on each input for each key of the last stage, and the outputs are final. The eight
ciphertexts of the nonces are the parts of two output wires, and those of v and of 1 - b are formed by `ctL` and
`ctB`. The form of v is asked at each vector c, whether or not it is a good challenge. For each read-out, the claim of
its output wire gives a bound in exact arithmetic, at X ^ 0 for a head and in Euclidean norm for the others. This
bound, divided by Q, is at most the stored value. -/
structure Made (P : Program) (O : Outputs) (A : Answers) (G : Ground) (ws : ℕ → Wire) (sw : Switch) (bits : Fin 7 → Bits) :
    Prop where
  (derives : Derives G) (turned : Turned G) (runs : Runs G P ws) (rounds : Rounds G sw)
  final : (∀ g < 2, Final P ws (O.x g) true) ∧ (∀ k, Final P ws (O.u k) false ∧ Final P ws (O.heads k) false) ∧
    Final P ws O.holder false
  xs : ∀ g : Fin 8, ∃ v0 v1, (ws (O.x (g / 4))).c = (RingSk.element v0, RingSk.element v1) ∧ A.x g = (ringElement (v0 (.ofNat 4 g)), ringElement (v1 (.ofNat 4 g)))
  label : ∀ k c, A.l k c = ctL sw (fun k => (ws (O.heads k)).c) (ws (O.u k)).c G.gamma k c
  bit : ∀ k g, A.b k g = ctB sw (ws O.holder).c k g
  above : ∀ k, (ws (O.u k)).claim.norm (lam 1) / Q ≤ float (bits k).u ∧
    (ws (O.heads k)).claim.first (lam (headWeights k)) / Q ≤ float (bits k).head ∧
    (ws O.holder).claim.norm (lam (hotWeights k)) / Q ≤ float (bits k).hot ∧
    ∀ j, (ws (O.x (nonceSource k j).1)).claim.norm (lam (xWeights k j)) / Q ≤ float ((bits k).x j)
/-- The evaluator `H` passes a block exactly if the bounds of all seven attempts pass. On each table and value of the
streams whose block passes, some lift of the table's rows and some run of the program give the block's ciphertexts and
lie under its bounds. This is the premise on code and floating point. -/
def Follows (H : Host (engine Z dS)) (bounds : H.Block → Fin 7 → Bits) (P : Streams → Program) (O : Outputs) : Prop :=
  (∀ b, H.passes b ↔ ∀ k, (bounds b k).Pass) ∧ ∀ T α, let b := H.eval T α
    H.passes b → ∃ G ws sw, Lifts T G ∧ Made (P α) O ⟨H.xs b, H.ctL T b, H.ctB T b⟩ G ws sw (bounds b)
/-- Each run of the program in the clear shows the values of the block `b` at its outputs: the nonce times its scales, 40
u, the head at coefficient 0, and 769 ^ 3 at the cell of the mask with 0 at the other places. Used in the proof alone. -/
def Yields (P : Program) (O : Outputs) (w : Fin 3 → Parts) (s : Pair) (b : PlainBlock) : Prop := ∀ vs k, Clear P w s vs →
  (∀ j, Shows (xWeights k j) Q (vs (O.x (nonceSource k j).1)) .univ
    fun i => (32876 * if j.val < 5 then 6 else 1) * nonceCoefficient b k j i) ∧
  Shows 1 Q (vs (O.u k)) .univ (fun i => 40 * correlation 1 6 (nonce b k) s i) ∧
  Shows (headWeights k) Q (vs (O.heads k)) {0} (fun _ => exponentialNoise b k + mask (maskBits b k) - K0) ∧
  Shows (hotWeights k) Q (vs O.holder) .univ fun i => if i.val = maskBits b k / 128 then 769 ^ 3 else 0
/-- For all streams, seeds and signing keys, the program yields the block that the generator gives. Used in the proof
alone. -/
def Computes (Z : Band K) (dS : Fin K → ℂ) (P : Streams → Program) (O : Outputs) : Prop :=
  ∀ α (x : SkSecret) s, Yields (P α) O x.2 s ((engine Z dS).generate (seedOf x) α)

/-- The inner product of Γ with the autocorrelation of each good challenge is at most 2 ^ 26.9 in size. Used in the proof
alone. -/
def Tilted (γ : Gamma) : Prop := ∀ c, GoodChallenge c → |((∑ i, autocorrelation c i * γ i : ℤ) : ℝ)| ≤ 2 ^ (26.9 : ℝ)
/-- For a key inside its bounds, a run whose bounds pass and a program that yields the block, the phases under ok hold the
scaled nonce and, at each good challenge, v and 1 - b, within the errors of `Evaluator.Right`. Used in the proof
alone. -/
def Keeps : Prop := ∀ P O A G ws sw bits S y w s γ b, Dealt G ⟨S, RingOk.element y, w, s, γ, 0⟩ → Tilted γ → Made P O A G ws sw bits →
  (∀ k, (bits k).Pass) → Yields P O w s b → ∀ k, let r := scaledNonce (nonce b k)
    Within (readNonce k fun g => (A.x g).1 + (A.x g).2 * ringElement y) (Fin.append r.1 r.2 · / q) (2 ^ (-121.5 : ℝ)) ∧
    ∀ c, GoodChallenge c → let v := rejectionTest b k c s γ
      HoldsConstant ((A.l k c).1 + (A.l k c).2 * ringElement y) (v.1.val / P4) (2 ^ (-101.49 : ℝ) - 1 / realQ) (2 ^ (-118.55 : ℝ)) ∧
      ∀ g, HoldsConstant ((A.b k g).1 + (A.b k g).2 * ringElement y) ((if v.2 g then 0 else 1) / Graupel.P) (24 * 2 ^ (-123 : ℝ)) (2 ^ (-123.9 : ℝ))
/-- An evaluator that follows a program which computes the generator's block has these phases on each block that passes,
for each key inside its bounds and each added error that spares the switching key to ok. Used in the proof alone. -/
def Promised : Prop := ∀ K (Z : Band K) dS (H : Host (engine Z dS)) bounds P O κ d, Follows H bounds P O → Computes Z dS P O →
  Fine κ → d.1 = 0 → Promises H { κ with table := added κ.table d }

end Graupel.Proof.Noise
