import Graupel.Statement.Protocol
import Common.Hops.Game
/-! # Graupel: the problems

Each definition gives the advantage of one program against one problem. The theorem bounds a forger's success by the
advantages of explicit reductions.

The counts of samples are part of each lattice assumption and of the generator's. The PRF's game has no cap, and Costs
counts its calls. Ring errors are independent in each coefficient of the tensor basis that Rings fixes, so they are
spherical in that basis and not in the canonical embedding. Circular security is no instance of LWE, and the lock's
problem has a distribution of the design's own and is no usual instance of module-LWE (see LockHides). -/
noncomputable section
namespace Graupel
open Classical Finset Function Common
variable {Q S : Type} {R : Q → Type}

/-- A game that draws a secret once and answers each of the first n calls by a draw. Later calls get a fixed value. -/
def oracleGame [∀ x, Nonempty (R x)] (n : ℕ) (secret : PMF S) (answer : S → (x : Q) → PMF (R x)) : Game Unit R Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) ((fun s => ((), s, n)) <$> sample secret)
    (fun x s => if s.2 = 0 then pure (Classical.arbitrary _, s) else (·, s.1, s.2 - 1) <$> sample (answer s.1 x))
    fun b _ => pure b
/-- The advantage of D in telling the real game from the ideal one. -/
def advantage (Γ : Bool → Game Unit R Bool) (D : Prog Q R Bool) : ℝ :=
  |(Γ true).chance (fun _ => D) - (Γ false).chance fun _ => D|
/-- Rows (a, -a x + e + m) for the secret x and the payload m, or uniform rows. -/
def Rows.samples (T : Rows) (real : Bool) (x : T.Sec) (m : T.R) : PMF (T.R × T.R) :=
  if real then (unif T.R).bind fun a => (T.body a x m).map (a, ·) else unif _

/-- 48 rows in the ring of degree 15,360 modulo the eight primes of the lock rows, a modulus of 227 bits. The secret is
ternary of density 1/2, and errors have width 4.53. -/
abbrev openingRows : Rows :=
  { R := Fin 48 → LockRing, Sec := Coefficients, secret := coefficientsOf ternary, into := fun ok _ => LockRing.element ok
    noise := each 48 fun _ => (coefficientsOf (gauss 4.53)).map LockRing.element }
/-- Ring-LWE under the opening key: 48 samples (a, -a ok + e), or uniform pairs. -/
def openingLwe (real : Bool) : Game Unit (fun _ : Unit => openingRows.R × openingRows.R) Bool :=
  oracleGame 1 openingRows.secret fun ok _ => openingRows.samples real ok 0
/-- The width of a row's errors in the problem below: 3.2 on the three rows that stand for the seed rows. -/
def Row.width (r : Row) : ℝ := match r.kind with | .seed _ => 3.2 | _ => 4.53
/-- The 42 rows under sk, in the ring of degree 61,440 with moduli of 167 to 929 bits. The secret is ternary of density
1/16. -/
abbrev circularRows : Rows :=
  { R := rowsSk.R, Sec := Parts, secret := partsOf sparseTernary, into := fun sk => rowsSk.into (sk, 0)
    noise := (each _ fun i : Fin rowsUnderSk.length => partsOf (gauss (Row.width rowsUnderSk[i]))).map
      fun e i => RingSk.reduce _ (RingSk.element (e i)) }
/-- Circular security of the evaluation key. The real rows have the dealer's payloads when the seed values, the signing
key and Γ are 0: 33 key-switching rows encrypt multiples of sk ^ 2 and of images of sk under automorphisms, and nine rows
encrypt 0. The ideal rows are uniform. -/
def circular (real : Bool) : Game Unit (fun _ : Unit => circularRows.R × circularRows.R) Bool :=
  oracleGame 1 circularRows.secret fun sk _ => circularRows.samples real sk (payloadSk (sk, 0) 0 0)
/-- The generator, for 2 ^ 64 blocks. The seed has 46,080 uniform values in the field of 769 ^ 2 elements. Each call gives
fresh public streams and the outputs of the step maps, which round by tables, on the 61,440 pairs of residues modulo 769
of one block. A residue is the trace of an inner product of 384 values of the seed with the streams, or it is uniform. -/
def generator (real : Bool) : Game Unit (fun _ : Unit => Streams × PlainBlock) Bool :=
  oracleGame (2 ^ 64) (unif GeneratorSeed) fun K _ => (unif Streams).bind fun α =>
    (if real then pure (generate K α) else (unif Residues).map fun φ j t π => stepMaps π (φ j t π)).map (α, ·)
/-- Module-LWE in the lock, for 2 ^ 60 * 768 * 64 rows, which hold 2 ^ 83.6 scalar samples: modulus 769, rank 4 and degree
256, a ternary secret of density 1/2 on 960 coefficients, and real errors of width 1.5 whose fraction is uniform and shown. -/
def lockLwe (real : Bool) : Game Unit (fun _ : Unit => LockSample) Bool :=
  oracleGame (2 ^ 60 * 768 * 64) lockSecret fun g _ => lockSample real g

variable {E : Evaluator} (F : Primitives E)
/-- A call names a key by a pair of parties, and an input. -/
abbrev PrfCall := (Party × Party) × PrfInput
abbrev PrfCall.Ans (c : PrfCall) : Type := c.2.Ans
def PrfInput.dist : (x : PrfInput) → PMF x.Ans
  | pad _ _ .w _ | pad _ _ .value _ | pad _ _ .lock _ | pad _ _ .response _ | gate .. | coins _ _ .coinOpener _
  | coins _ _ .wideNoise _ | coins _ _ .narrowNoise _
  | coins _ _ .wOpener _ | coins _ _ .valueNoise _ | coins _ _ .unlock _ | coins _ _ .lockNoise _
  | coins _ _ .responseNoise _ => unif _
/-- The PRF under independent uniform keys, or independent random functions. The reduction names at most 8,256 keys, one
for each pair i ≤ j of the 128 parties. -/
def prf : Bool → Game Unit PrfCall.Ans Bool
  | true => .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample (unif (Party × Party → Key)))
      (fun c K => pure (F.prf (K c.1) c.2, K)) fun b _ => pure b
  | false => .on (V := PrfCall.Ans) (fun c => c.2.dist) (pure ((), ())) (fun c u => (·, u) <$> call c) fun b _ => pure b
/-- The chance that B finds two inputs with one hash. -/
def collision (B : Closed (Option (HashInput E × HashInput E))) : ℝ :=
  odds ((fun o => decide (∃ x ∈ o, x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) <$> B)
end Graupel
