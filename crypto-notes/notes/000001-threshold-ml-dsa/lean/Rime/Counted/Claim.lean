import Cost.Statement.Circuit
import Rime.Counted.Codes
import Rime.Counted.EmptyCode
import Rime.Counted.Writes
import Rime.Proof.Shake.LeastSpec
import Rime.Proof.Shake.PlainSpec
/-! # Rime: unforgeability with counted reductions

The game is the forgery game of the masked form with the identity scheme as code on both SHAKE functions
(Rime.Proof.Shake.Game), for the weak and the released win under static corruption. The bounds are those of
Rime.Proof.Shake.PlainSpec and LeastSpec, written again with the advantages as numbers. Here the reductions are
programs of the step machine (Cost.Statement.Machine and Circuit), and proofs/counted-reductions.md lists the general
premises of that count. The programs may depend on Caps and on the sampler, within a stated length. They are chosen
before the prices, the adversary, the orders a and b, the switches and the counts of the win, apart from qH in
Printed. The claims take the table c of numbers as a parameter, and say something only at the numbers of
Rime.Counted.Numbers. They cover every row of Rime.rows, each in the game of the masked form under the prefix
"rime/masked-65/". No advantage is bounded.

Not covered: the form with accept bits first, which is another game under "rime/flags-65/"; the strong win; and the
end of the uncounted bound in key-only forgery, since the chain here ends in SelfTargetMSIS. Adversaries that keep
states of a sponge between queries are counted in Rime.Counted.Kept.Claim.

What the claims add to the uncounted ones.
- The hypotheses Short, Samples and Brief, a distance ε of at least 2^-1000, counts and caps under 2^256, and gains
freshX that are not negative.
- In Printed, a cap Λ on the bits of all queries.
- The terms of ML-KEM and F gain 2^-1000, for streams that run out. Each lattice term gains 4 ε T, for the sampler,
coins and such streams, where T bounds the reduction's own steps.

Premises of this library.
- The prices are read at their true values on all inputs, so κ₁ and κ₂ with one step a bit cover long messages too. g
is the price of one permutation, in steps in tolls and in units in circuits. A permutation gives 1,344 bits of
SHAKE128 or 1,088 of SHAKE256, and a reduction absorbs at 1,088 bits for both. γ also pays for the sampler's coins,
and may grow as ε falls. ζ counts requests to the signer, to Decaps and to F, where one request gives up to 320
blocks.
- The term for identity keys is the game in which the forger names the signer's randomness and a refused message
counts as fresh. It asks more than EUF-CMA of the hedged signer, and Rime.Counted.Hedged.Claim counts the step to that
notion.
- MLWE is at the distribution of the pieces: the standard's at 20 rows, and a Gaussian one at the other ten.
- The term of F is read in a game that answers by zeros each use whose counter passes four bytes (fourBytes).
SelfTargetMSIS has the form with two hash calls. The hashes inside ML-KEM and F stay off the two oracles.
- The programs are said to exist and are not tied to the named reductions of the uncounted claims, so each term must
be read as the best advantage of any program of that length and time. They are chosen after F, ML-KEM, the scheme and
the sampler, so these premises are non-uniform: the text of a program may hold advice on them. With such advice the
term of F, whose key has 256 bits, cannot be read below about 2^-116, or 2^-110 after the sums at one run (by the
known trade-off, not proved here). A table on the map from the 32-byte seed of ML-KEM to the seed of its matrix keeps
each term of ML-KEM above about 2^-133 at 2^116 steps (estimated).
- Requests below are bounded only through ζ: the table allows N + 2 signatures under one key and 108 (N + 2)
decapsulations, which pass 2^64 at the example counts.
- The units of circuits assume memory that is read in superposition (QRACM), of up to room bits, and private oracles
made of a keyed sponge. The bound has no term for either.
- The text of the identity scheme, of ML-KEM, of F and of the sampler is not counted in the length c 0, so the claims
say something only where this text is short.
- A uniform number below any bound is drawn exactly, and a reduction stops on an input past the stated length.
- The circuits for the two functions run side by side. The form φ and the potential Φ may follow the prices and the
adversary, and change no output.

Limits of the count.
- No claim evaluates the bound, and the numbers of Rime.Statement are for another game and other programs. The lattice
terms count once for each run of the counted party, F also for each hidden key of a run (up to 16 at n = 5), and
ML-KEM also for each pair of parties and each run. Each counts at the full T, and the second bound sums again over the
honest parties. At 2^64 runs of both kinds, 2^72 moves and all advantages 0, the right side is about 2^-29 at 2 of 2
and 2^-20 at 4 of 5 for 2^81 queries, and 1 or more for 2^128 (computed, not proved). The advantages cannot be 0: at
the floor above, the terms of ML-KEM sum to about 2^-80 at n = 5 and 2^24 runs of both kinds, and to about 1 at 2^64.
- The ratios price a query by its circuit. A classical query is priced in steps by Quick, which pays whole streams:
tens of thousands of permutations for one block at the widest rows. That a classical query may be priced by its
circuit is Lemma 4 of proofs/counted-premises.md, under its premises (P1) to (P3).
- The adversary pays g for each block of a query and for each further block up to the last bit that it reads. An
adversary that shares classical first blocks among queries, or picks a part of an answer by an index in superposition,
pays less. There the reduction still pays the stated units, and no ratio is claimed.
- The walks over two states need a look-up that keeps equal values in one cell, which no number counts. It adds at most 9 bits to T on each path while T is at
  most 2^248, and nothing against classical adversaries (proofs/counted-premises.md, Lemmas 1 and 4, under premises (P1) to (P3) there).
- The units count one forward pass of the layout for each query. That four gates a unit also cover the forward pass and the laying at each query is premise (P2)
  of proofs/counted-premises.md. If laying takes one step of 72 gates for each unit in each pass, the ratios grow by a factor under 19 (Lemma 5 there).
- A reduction costs T, twice the upkeep of its copies of tables, and its answers to queries, and a circuit runs twice.
No claim sums these, and none counts the adversary's own work. In Printed no query is answered by a circuit, so no
copy is read, and Copies and upkeep say nothing there. -/
open Cost Rime.Bound Rime.Constants Rime.Encoding Rime.Keygen Rime.Model
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted
open Classical Finset Common Cost.Val Rime Rime.Keygen Cost.Circuit Cost.Circuit.Shape
open Common (Bytes Mat Vec Fq Out Prog unif gauss)
open Rime.Model (Keys)
open Rime.Shake (Hash Coded Player Output Move Signs Replies)
open Cost.Data (code)

/-- Fixed before the reductions: a row with its world, ML-KEM, the suite, the identity scheme, a set U of t - 1 parties
with its dealer, the notion of win, and the caps. The caps are N moves, B bits for each move and for the output, b
calls of lam bits for an algorithm of the scheme, the simulator's tries for one attempt, q counted queries, and the
distance ε of the sampler. -/
structure Caps where
  (ρ : Row) (W₀ : World ρ.n) (k : Kit) (suite : Fin 256) (S : Coded (reach (setting ρ W₀) ρ.K) (B 2592) Bytes)
  (U : PieceSet (setting ρ W₀)) (dl : Fin ρ.n) (weak : Bool) (N B b lam tries q : ℕ) (ε : NNReal)
variable (x : Caps)
abbrev Caps.W := world x.W₀ x.k
abbrev Caps.G := setting x.ρ x.W
/-- The bytes of a stream of SHAKE256. -/
abbrev Caps.L := reach (setting x.ρ x.W₀) x.ρ.K
abbrev Caps.C : Whole.Coding (signer x.ρ x.W) := Model.code (wire x.suite)
/-- The adversary's calls: queries of SHAKE128 and SHAKE256, and the moves of the game. -/
abbrev Call := Hash ⊕ Shake.Move x.ρ x.W Bytes
abbrev Adversary := Shake.Player x.ρ x.W Bytes x.L
/-- On a context and a message of at most 128 bytes together, each call of the scheme has at most lam bits. Signatures are
short. -/
def Short : Prop := let long (z : Hash) : Bool := x.lam < (Data.code z).size
  (∀ xi, Law.Calls long (x.S.key xi) 0) ∧ ∀ c m : Bytes, (∀ xi r, Leaves (fun s => (Data.code s).size ≤ 2 ^ 16) (x.S.sign xi c m r)) ∧
    (c.length + m.length ≤ 128 → (∀ vk s, Law.Calls long (x.S.verify vk c m s) 0) ∧ ∀ xi r, Law.Calls long (x.S.sign xi c m r) 0)
/-- The sampler lies within ε of the discrete Gaussian of a sum of h + 1 nonces around u / 4L, with values within 64
widths of it. -/
def Samples (D : Val → PMF ℤ) : Prop := ∀ (two : Bool) (h : Fin 5) (u : ℤ), |u| < 2 ^ 40 →
  let s := √((h + 1 : ℕ) * if two then (x.ρ.V : ℝ) else 32 * x.ρ.V); let m : ℝ := u / (4 * x.ρ.L)
  (∀ z ∈ (D (Data.code (two, h, u))).support, |z - m| ≤ 64 * s) ∧
    ∀ S, (gauss s m).toOuterMeasure S ≤ (D (Data.code (two, h, u))).toOuterMeasure S + x.ε
/-- At most N moves, each of at most B bits, and an output of at most B bits. -/
def Brief (A : Adversary x) : Prop := Sends Sum.isLeft A x.N ∧ ∀ i,
  Law.Calls (fun z => z.isRight ∧ x.B < (Data.code z).size) (A i) 0 ∧ Law.Spends (fun _ => false) (A i) 0 fun a _ => (Data.code a).size ≤ x.B

/-- The shapes of the answers of SHAKE128, of SHAKE256 and of the hash of SelfTargetMSIS. -/
def answer : ℕ → Circuit.Shape | 0 => Shape.bits 10753 | 1 => Shape.bits (8 * x.L + 1) | _ => Shape.bits 2049
/-- The permutations that give what d reads of an answer of kind j. -/
def perms (j : ℕ) (d : Need) : ℕ := let r := if j = 0 then 1344 else 1088; (d.cut (answer x j).width + r - 2) / r
/-- The prices, in steps: a draw of the sampler (γ), key generation, signing and verification of the identity scheme (κ₀,
κ₁, κ₂), an algorithm of ML-KEM (μ), a block of F (ψ), a permutation (g) and a request (ζ). They are chosen after the
reductions. -/
structure Prices where (γ κ₀ κ₁ κ₂ μ ψ g ζ : ℕ)
variable (D : Val → PMF ℤ) (y : Prices) (i : ℕ)
/-- A function as a subroutine on codes. -/
def lent {β γ : Type} [_root_.Cost.Data β] [_root_.Cost.Data γ] (f : β → γ) := _root_.Cost.boxed fun b => (pure (f b) : Closed γ)
/-- The library for forgery of the identity scheme, ML-KEM, F, MLWE and SelfTargetMSIS (i = 0 to 4). It lends uniform
numbers, bits and streams at one step a bit, the sampler at γ steps, and subroutines at their prices beside one step
for each bit of input. A call of a hash pays g for each permutation of its input and of its whole answer, and any
other call below pays ζ. -/
def library : Library where
  law
    | 0, v => (unif (Fin (v.snd.nat + 1))).map fun j => num j.val | 1, v => (unif (Fin (2 ^ v.snd.nat))).map fun j => num j.val
    | 2, _ => (unif Wide.Stream).map Data.code | 3, _ => (unif (B x.L)).map Data.code | 4, v => (D v).map Data.code | _, _ => pure (num 0)
  box
    | 5 => _root_.Cost.boxed x.S.key | 6 => _root_.Cost.boxed fun z : _ × _ × _ × _ => x.S.sign z.1 z.2.1 z.2.2.1 z.2.2.2
    | 7 => _root_.Cost.boxed fun z : _ × _ × _ × _ => x.S.verify z.1 z.2.1 z.2.2.1 z.2.2.2
    | 8 => lent x.k.gen | 9 => lent x.k.valid | 10 => lent fun z : _ × _ => x.k.enc z.1 z.2 | 11 => lent fun z : _ × _ => x.k.dec z.1 z.2
    | 12 => lent fun z : _ × _ × _ × _ => x.W₀.prf z.1 z.2.1 z.2.2.1 z.2.2.2 | _ => fun _ => pure (num 0)
  fee | 0, v => v.snd.size | 1, v => v.snd.nat | 2, _ => 10752 | 3, _ => 8 * x.L | 4, _ => y.γ
      | j, v => v.size + match j with | 5 => y.κ₀ | 6 => y.κ₁ | 7 => y.κ₂ | 12 => y.ψ | _ => y.μ
  toll
    | .inl v => if i = 4 ∨ i = 0 ∧ v.fst = num 0 then y.g * ((v.size - 1) / 1088 + perms x (if i = 4 then 2 else v.snd.fst.nat) .all) else y.ζ
    | .inr (j, v) => y.g * ((v.size - 1) / 1088 + match j with
      | 1 => v.snd.nat / 1088 + 1 | 2 => perms x 0 .all | 3 => perms x 1 .all | _ => v.size / 1088 + 1)
/-- A circuit may call private streams and the hashes below, and nothing else. -/
def lends : Lent :=
  let kind : Option ℕ → Circuit.Shape → Option ℕ
    | some 2, _ => some 0 | some 3, _ => some 1 | some _, _ => none
    | none, t => match i, t.left.value, t.right.left.value with
      | 4, _, _ => some 2 | 0, some (.num 0), some (.num j) => if j < 2 then some j else none | _, _, _ => none
  ⟨fun j t => (kind j t).map (answer x), fun j t _ => perms x ((kind j t).getD 0), fun _ _ u d => u.reads d⟩

/-- One entry for each term of the bound: forgery by its two uses and by key, and in each run ML-KEM by challenge and
instance, F by key, MLWE and SelfTargetMSIS. -/
structure Family (α : Type) where (forgery : Bool → Fin x.ρ.n → α) (kem : ℕ → ℕ → ℕ → α) (prf : ℕ → HiddenKey x.G → α) (mlwe sis : ℕ → α)
section
variable (H : Family x ℝ) (a : ℝ) (b r : ℕ) (v : Gains)
/-- The bound on the ideal box, from MLWE and SelfTargetMSIS in run r, at the Rényi order a. -/
def idealBound : ℝ := let F := Core.Many.frame x.ρ x.W x.tries; let φ := figMasked x.ρ a; let l := Core.loopFactor F φ ^ F.na
  let m := F.na * (F.tries + 1); let ε := φ.e * φ.cell; let z := |v.hideX 1 8 (2 * m * φ.e * φ.cell)|; let e := |v.hideE 1 8 (2 * m * φ.e * φ.cell)|
  let unset := (√(H.sis r + v.freshE 1 (8 * m + 8) m ε) + v.freshX 1 (8 * m + 8) m ε) ^ 2 + (e + 2 * z * √(1 + e) + z ^ 2)
  l * (H.mlwe r + φ.dA + φ.dE + if x.weak then unset else
    φ.e ^ (2 * F.na) * (F.least / (F.least - 1) * (l * unset) + 8 * F.na ^ 2 * φ.cell + 8 * F.na / 2 ^ 384))
/-- The bound on the box with real rejection. -/
def boxBound : ℝ := let φ := figMasked x.ρ a; let s := ofRow x.ρ; let m := x.W.qS * x.ρ.K; let ε := φ.e * φ.cell
  1 / Core.passRate x.G * (φ.dA + φ.dE + Real.exp (Core.Many.lamS x.ρ x.W φ) *
    ((√(Real.exp (Core.Many.lam x.ρ x.W φ (ec - 1) (fR s a s.bmax) / φ.a) *
        (φ.e ^ (Core.Many.most x.ρ x.W * m) * idealBound x H a r v) ^ (1 - 1 / φ.a)
      + v.freshE 1 (8 * m + 8) m ε) + v.freshX 1 (8 * m + 8) m ε) ^ 2) ^ (1 - 1 / 16384 : ℝ))
/-- The bound on sessions with masked responses, for N messages, at the order b. -/
def sessionBound (N : ℕ) : ℝ := let n := Share.mine x.ρ N; let μ : ℝ := x.W.qC / 2 ^ 384
  v.collide 1 n (1 / 2 ^ 512) + x.W.qOff ^ 2 / 2 ^ 385 + x.W.qC ^ 2 / 2 ^ 385 +
    (√(Real.exp (1280 * Share.drawn x.ρ x.W * b / 2 ^ 116) * boxBound x H a r (v.under (max · 2) n) ^ (1 - 1 / b : ℝ) +
      v.factor 1 n (2 ^ 512) + v.collide 1 n (1 / 2 ^ 512) + v.hideE 1 n μ) + v.hideX 1 n μ) ^ 2
/-- The terms of one run of key generation, around the bound z on its sessions. -/
def runBound (M n : ℕ) (z : ℝ) : ℝ := let G := x.G
  (√(z + ∑ j ∈ range (G.n ^ 2), ∑ i ∈ range G.W.qRun, H.kem r j i + ∑ i, H.prf r i + (#G.W.C + 1) * v.factor (Keygen.width G) n (2 ^ 512)
      + G.W.qRun ^ 2 / 2 ^ 257 + (G.W.qRun * M + 1 : ℕ) / 2 ^ 256
      + ((hops G).map fun z => v.hideE 1 n (z.1 / 2 ^ z.2.2) + z.2.1 ^ 2 / (2 * 2 ^ z.2.2)).sum)
    + ((hops G).map fun z => v.hideX 1 n (z.1 / 2 ^ z.2.2)).sum) ^ 2
/-- The bound on key generation, with e for the sum over identity keys. -/
def keygenBound (e : ℝ) : ℝ := let G := x.G; let w := Share.work x.ρ; let M := calls G w (2 * x.N); let u := v.under id M; let n := calls G w M
  (√(v.collide 1 M (1 / 2 ^ 512) + e
      + ∑ r ∈ range G.W.qG, runBound x H r u M n (sessionBound x H a b r (v.under (max · (Keygen.width G)) ((w + 1) * (2 * x.N + 2))) (2 * x.N + 2))
      + (√((G.W.qRun * M : ℕ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 + u.hideE 1 n (G.W.qRun / 2 ^ 512) + G.W.qRun ^ 2 / (2 * 2 ^ 512))
        + u.hideX 1 n (G.W.qRun / 2 ^ 512)) ^ 2
      + (v.hideE 1 M (G.n / 2 ^ 256) + G.n ^ 2 / (2 * 2 ^ 256))) + v.hideX 1 M (G.n / 2 ^ 256)) ^ 2
open Rime.Shake in
/-- The whole right side for one honest party, as in Rime.Shake.Plain.side, with the advantages H as numbers. -/
def bound : ℝ := let w := Share.work x.ρ; let v₀ := v.under id (own x.ρ x.b x.N)
  let v₁ := spotted v₀; let v₂ := v₁.under (· + 1) 0; let v₃ := v₂.under (Whole.weight true) 0
  let e (use : Bool) := ∑ i ∈ univ \ x.W.C, (H.forgery use i + Plain.gap (v₀.under id (Plain.mine x.W x.b (2 * x.N))) (x.b * (2 * x.N + 2)))
  stray x.W x.b v x.N + Wide.hidden v₁ (30 * calls x.G w x.N) (zero x.W v₂ x.N +
    (keygenBound x H a b v₃ (e false) + headed x.G v₃ (2 * calls x.G w (2 * x.N)) (e true)))
end

section
variable (c : ℕ → ℕ)
/-- Steps, and uses of each price, from place j of the table. -/
def priced (j : ℕ) : ℕ := c j + c (j + 1) * y.γ + c (j + 2) * y.κ₀ + c (j + 3) * y.κ₁ + c (j + 4) * y.κ₂ + c (j + 5) * y.μ +
  c (j + 6) * y.ψ + c (j + 7) * y.g + c (j + 8) * y.ζ
/-- The own steps and tolls: once; for the first step, each move and the last step, with the cap B and the calls of the
scheme; and for each try of each attempt. bit is the toll for one bit of input. -/
def ownSteps : ℕ := let bit := y.g / 1088 + 1
  priced y c 8 + (x.N + 2) * (priced y c 20 + x.B * (c 30 + c 31 * bit + c 32 * x.B) + x.b * (c 33 + c 34 * y.g + c 35 * x.lam * bit)) +
    x.W.qS * x.ρ.K * (x.tries + 1) * priced y c 36
/-- The bits that the copies of tables hold. -/
def room : ℕ := c 4 + c 5 * (x.N + 1) + c 7 * (x.W.qS * x.ρ.K)
/-- The bits that the copies take in over a run. -/
def upkeep : ℕ := room x c + x.N * c 6
/-- Queries of SHAKE128 are of kind 0, and queries of SHAKE256 of kind 1. -/
def kind : Call x → ℕ | .inl (.inl _) => 0 | _ => 1
/-- The steps and tolls for a classical query of kind j and ℓ bits. -/
def steps (j ℓ : ℕ) : ℕ := c (46 + 4 * j) + c (47 + 4 * j) * ℓ + y.g * (c (48 + 4 * j) + c (49 + 4 * j) * (ℓ / 1088))
/-- The units for a query of kind j on a string of at most w bits, of whose answer p permutations are read: bits, shifts
by a length in superposition, long inputs, and six tiers. A tier starts at c 0 bits and reads at most c 1 of them. It
pays for control, reads of tables, calls, and the parts of the answer after the first. -/
def units (a g j w p : ℕ) : ℕ := let c (n : ℕ) := c (60 + 80 * j + n)
  c 0 * w + c 1 * w * w.size + c 2 * g * ((w + c 3) / 1088) + ∑ t ∈ range 6, let c (n : ℕ) := c (4 + 12 * t + n); let m := min w (c 1)
    if w < c 0 then 0 else c 2 + c 3 * m + (c 4 + c 5 * m + c 6 * a) * a + c 7 * g + (c 8 + c 9 * a + c 10 * g) * (p - 1)
/-- The register of a query of kind j on a string of at most w bits. -/
def site (j w : ℕ) : Circuit.Shape := node (known (num 0)) (node (known (num j)) (Shape.cell w (known (num 0)) (known (num 0))))
variable (o : Call x → Bool) (T : ℕ) (A : Adversary x) (M : Reduction) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) [_root_.Cost.Data I']
  [_root_.Cost.Data Q'] [∀ z, _root_.Cost.Data (R' z)] [_root_.Cost.Data α'] [Nonempty α']
/-- The four programs of M as a layer around the adversary. -/
def layer : Layer (Keys x.ρ x.W) (Shake.Replies x.ρ x.W Bytes x.L) (Shake.Output x.ρ x.W Bytes) I' R' α' := M.layer (library x D y i) o
/-- Φ s bounds what the copies of tables hold. A move writes at most c 6 bits beside what Φ gains, so all writes sum to at
most the upkeep. -/
def Copies (φ : Circuit.Shape) (Φ : Val → ℕ) (s : Val) : Prop :=
  φ.Writes keyBits (num 0) s (Φ s) ∧ Φ s ≤ room x c ∧ ∀ z, ¬ o z → (Data.code z).size ≤ x.B → _root_.Cost.Ends R' (library x D y i) (2 ^ 23)
    (fun r _ => ∃ m, φ.Writes keyBits s r.1.snd m ∧ m + Φ s ≤ c 6 + Φ r.1.snd) (run (library x D y i) M.host (pair (Data.code z) s)) 0
/-- M has length at most c 0, with the form φ that marks the tables of its state. On inputs and replies of the stated
lengths it takes T steps outside the queries that o marks, and hands the adversary values of at most c 1 bits. It
answers each marked query in the stated steps, by the stated circuit at addresses that reach the room, and with no
draw by at most c 3 calls of oracles. -/
def Fast (below : Q' → Bool) : Prop := ∃ (φ : Circuit.Shape) (Φ : Val → ℕ), M.size + 16 * φ.text ≤ c 0 ∧
  M.Costs I' α' R' (library x D y i) o (2 ^ 23) (c 1) A (2 ^ 18) T (fun s =>
    M.Quick (Shake.Replies x.ρ x.W Bytes x.L) R' (library x D y i) o (2 ^ 23) (c 1) (fun z => steps y c (kind x z) (Data.code z).size) s ∧
    Copies x D y i c o M R' φ Φ s ∧ ∀ z, o z → ∀ a ≥ (room x c).size, ∀ g w, Circuit.Wired (lends x i) a g M φ (site (kind x z) w)
      (fun d => units c a g (kind x z) w (perms x (kind x z) d)) s) ∧
  Law.Pointwise o (Sum.elim below fun _ => true) (c 3) (layer x D y i o M I' R' α').host
end

/-- The replies of Decaps. -/
abbrev Decaps : B 1568 → Type := fun _ => Option Key
/-- A solution of SelfTargetMSIS. -/
abbrev Solution := Bytes × Vec 6 (ZMod 16) × Vec 5 Fq
/-- The counters of a use fit the four bytes that F reads. -/
def Counters : Use → Prop | .id c _ | .tag c _ => c < 2 ^ 32 | .mask m _ => m < 2 ^ 24 | _ => True
/-- The program P in the game of F that answers a use with a larger counter by zeros, under F and under the random
function alike. -/
def fourBytes (P : Prog Use Use.Ans Bool) : Prog Use Use.Ans Bool :=
  P.via fun u => if Counters u then Common.call u else pure (Prf.use (fun _ _ _ _ => 0) 0 u)
variable (c : Row → ℕ → ℕ → ℕ) (o : Call x → Bool) (T : ℕ → ℕ) (A : Adversary x) (F : Family x Reduction)
/-- All programs of the family meet their costs. The numbers c ρ i serve the problem i. -/
def AllFast : Prop := let c := c x.ρ
  (∀ use j, Fast x D y 0 (c 0) o (T 0) A (F.forgery use j) (B 2592) (Signs x.L Bytes) (Option (Signed × Bytes)) Sum.isLeft) ∧ ∀ r < x.W.qG,
  (∀ j < x.ρ.n ^ 2, ∀ m < x.W.qRun, Fast x D y 1 (c 1) o (T 1) A (F.kem r j m) (B 1568 × B 1568 × Key) Decaps Bool fun _ => false) ∧
  (∀ j, Fast x D y 2 (c 2) o (T 2) A (F.prf r j) Unit Use.Ans Bool fun _ => false) ∧
  Fast x D y 3 (c 3) o (T 3) A (F.mlwe r) (Mat × Vec 6 Fq) Nothing Bool (fun _ => false) ∧
  Fast x D y 4 (c 4) o (T 4) A (F.sis r) (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution fun _ => true
/-- The advantages of the programs around the adversary. MLWE is at the law of the row's pieces, which is the key law of
ML-DSA-65 for the rows with stock pieces. -/
def advantages : Family x ℝ where
  forgery use j := (Shake.Plain.plain x.S).chance ((layer x D y 0 o (F.forgery use j) _ _ _).run A)
  kem r j m := cca x.k.kem ((layer x D y 1 o (F.kem r j m) _ Decaps _).run A) + 1 / 2 ^ 1000
  prf r j := prf x.W₀.prf (fourBytes ((layer x D y 2 o (F.prf r j) _ _ _).run A ())) + 1 / 2 ^ 1000
  mlwe r := mlweAt x.ρ.dist.exact ((layer x D y 3 o (F.mlwe r) _ _ _).run A) + 4 * x.ε * T 3
  sis r := selfTarget ((layer x D y 4 o (F.sis r) _ _ _).run A) + 4 * x.ε * T 4
/-- The claim holds for the gains of A, for its count of queries, and for A the shadow of a quantum adversary. -/
def Against (claim : Gains → Prop) : Prop :=
  (∀ v : Gains, Pos v → (∀ k n m μ, 0 ≤ v.freshX k n m μ) → v.Bounds Sum.isLeft A → claim v) ∧
  (∀ n, (∀ i, Law.Calls Sum.isLeft (A i) n) → claim (Gains.counted n)) ∧
  ∀ (Q : Quantum.Attacker _ _ _ _) n d h, Q.Caps Sum.isLeft 1 n d h → A = Q.shadow → claim (Gains.quantum n d h)
/-- The hypotheses on the caps and the sampler. -/
def Given (claim : ∀ x : Caps, (Val → PMF ℤ) → Prop) : Prop := ∀ (x : Caps) D, x.ρ ∈ Rime.rows → x.S.Ok x.b → Short x →
  Bound.Fit (G := x.G) x.U x.dl → 1 / 2 ^ 1000 ≤ x.ε → Samples x D →
  x.W.qG + x.W.qRun + x.W.qOff + x.W.qC + x.W.qS + x.N + x.B + x.b + x.lam + x.tries + x.q < 2 ^ 256 → claim x D
/-- The choices and counts that come after the reductions. -/
def Later (claim : ℝ → ℕ → Tests → Model.Counts → Prop) : Prop :=
  ∀ a b (e : Tests) (k : Model.Counts), Choice.Ok ⟨a, b, x.tries⟩ → e.Ok x.ρ → k.Under x.W → claim a b e k
/-- **Unforgeability.** One family of programs for each party meets the costs, and bounds the win for the runs of the
party h, and for the honest party with the fewest runs at a sum over honest parties. All queries are marked. -/
def Unforgeable : Prop := Given fun x D => ∃ F : Fin x.ρ.n → Family x Reduction, ∀ y A, Brief x A →
  let T (i) := ownSteps x y (c x.ρ i); let H (h) := advantages x D y Sum.isLeft T A (F h)
  (∀ h, AllFast x D y c Sum.isLeft T A (F h)) ∧ Later x fun a b e k => Against x A fun v =>
    (Shake.game e x.C x.S k False x.weak).chance A ≤ bound x (H x.W.h) a b v ∧
    (Shake.game e x.C x.S k True x.weak).chance A ≤ ∑ h ∈ univ \ x.W.C, bound x (H h) a b v
/-- **The win with a count of queries.** The programs count the queries, which have Λ bits together, so no query is
marked. -/
def Printed : Prop := Given fun x D => ∃ F : Fin x.ρ.n → Family x Reduction, ∀ y A Λ, Brief x A → (∀ i, Writes Sum.isLeft (A i) Λ) →
  let T (i) := let c := c x.ρ i; ownSteps x y c + x.q * (c 54 + c 55 * y.g) + Λ * (c 56 + c 57 * (y.g / 1088 + 1))
  (∀ h, AllFast x D y c (fun _ => false) T A (F h)) ∧ Later x fun a b e k => k.qH = x.q →
    Shake.Least.printed e x.C x.S k True x.weak A ≤ ∑ h ∈ univ \ x.W.C, bound x (advantages x D y (fun _ => false) T A (F h)) a b (Gains.counted x.q)
/-- Both claims, at the table c. -/
def Claims : Prop := Unforgeable c ∧ Printed c
end Rime.Counted
