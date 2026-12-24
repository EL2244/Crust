import Rime.OpenForm.Statement.Numbers
import Rime.Proof.End.Faces.WideSpec
/-! # The reductions below the inner game of the open form

These claims give the right sides of Rime/OpenForm/Statement/Bound.lean (exact) and Rime/OpenForm/Statement/Numbers.lean (with numbers) their cost.
Outer.Lifts and Wide.Lifts make of a quantum adversary of the forgery game one of the inner game, with the same
registers and counts. A row (Common.Hop.Solver) says that a reduction is a named layer, and a quantum program around this
adversary with the same slots and layers. That the rows cover each term of a right side is read, and not proved. -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Common Common.Hop Rime.Bound Rime.Keygen Rime.End
open Rime.Open (setting signer)
variable {ℓ : Line} {W : World ℓ.n} (U : PieceSet (setting ℓ W)) (i : Fin ℓ.n) (y : Choice) (r : ℕ)

/-- The row of the distinguisher for the streams that stops after a failed draw, which the bound with numbers names. -/
def RowCut : Prop := let D := Wide.planted (signer ℓ W) U i r; let L := Sess.toTries U; let w := Sess.work ℓ
  ∀ weak, Solver (D.comp (L.comp (Costs.toStreamsCut ℓ W weak))) Wide.mark (fun _ => false)
    (fun A => (Costs.toStreamsCut ℓ W weak).run (L.run (D.run A))) (fun s => (Wide.stored s.1, s.2.1.kept.cells, ()))
    (fun d => d.1.1.Fits i ∧ Bound.Cells ((ℓ.K + 5) * W.qC) d.2.1) (width (setting ℓ W))
    (Wide.atop (setting ℓ W) w 2 (w + (2 ^ ℓ.n + 1) * (16 * ℓ.K + 7))) False
/-- Four rows at the forger from the key alone: the forger, the forger behind a low part drawn at random (the term NMA), and
the distinguishers that run the verifier after each (the second is that of the term MLWE65). In the first two a slot makes
up to two calls of FIPS 204's hash (SolverAt 2). -/
def RowEnd : Prop := let w := Sess.work ℓ
  SecondEnd (Core.Single.frame ℓ W (Constants.leastM ℓ) y.tries) (Wide.planted (signer ℓ W) U i r) (Sess.toTries U)
    (Core.Single.toIdeal ℓ W mark) Wide.mark Wide.stored (·.kept.cells) (·.1.Fits i) (Bound.Cells ((ℓ.K + 5) * W.qC))
    (width (setting ℓ W)) (Wide.atop (setting ℓ W) w 2 (2 * w + (2 ^ ℓ.n + 1) * ((ℓ.K + 1) * (32 * (y.tries + 1) + 5))))
/-- The rows. Forger and RowsKey: identity keys, ML-KEM-1024 with the seeds of all runs drawn at the start (exact side), and F.
RowKemLate: ML-KEM-1024 with seeds drawn at need (numbers). RowsOpen: MLWE, SelfTargetMSIS, MSIS, the streams (exact side)
and session keys.

Limits. The powers of two are computed from the formulas, over the ten lines with T - 1 corrupt parties and 480 tries.
* A slot makes up to 2 calls of the problem's hash and of private random functions at identity keys, ML-KEM-1024 and F, and
  up to max(2, |C| + 1), at most 5, at all other rows. Private random functions are free. No term pays for a function that
  stands for them against quantum calls, and no clause says that their laws are uniform.
* For each two moves, which is one message to the code in the tie to Rust, a reduction makes 2^33.2 (2 of 2) to 2^39.8 (4 of 5) classical calls of its own at MLWE,
  SelfTargetMSIS, the streams and the key-only forger, half of these at MSIS and session keys, 2^29.3 to 2^35.9 at F and late
  ML-KEM-1024, half of these at early ML-KEM-1024, and below 2^20 at identity keys. Each classical call of the adversary costs as many as a slot. The counts grow with the tries, which have no cap on the exact side. At 2^93
  moves in the outer game the first come to 2^125.2 to 2^131.8. At seven lines this is more than Q_h = 2^128, so the lattice
  problems are read there at more calls than the adversary makes.
* A slot reads stored points in superposition: up to Q_run entries of key generation at all rows but identity keys and
  ML-KEM-1024, up to (K + 5) Q_c cells (2^71.8 to 2^75.0 at Q_c = 2^68) at MLWE, SelfTargetMSIS, the streams and the
  key-only rows, and of written points up to 8 K Q_s at MLWE and K Q_s at SelfTargetMSIS and the key-only rows (2^74.0 and
  2^71.0 at Q_s = 2^64). Gates, time and memory are not counted.
* A program with one call a slot, at 2 k - 1 times the calls and layers (3 to 9 times), is said to exist for the lattice and
  key-only rows alone. It is tied to the named program's skeleton and law. Its classical calls are counted only under a cap on messages on all branches, which
  no clause carries to the inner game. It asks one code for each type of answer, which
  Rime/OpenForm/Witness/Codes.lean gives by choice for each of these rows. No witness joins such a code to the codes of bytes
  that Wide.Lifts names. An adversary that adds plain bytes to its register must be recoded first, at a cost that no claim gives. -/
def Rows : Prop := EachOpen fun ℓ W U i y => Wide.Forger (signer ℓ W) (Sess.work ℓ) ∧ ∀ r, Wide.RowsKey (signer ℓ W) (Sess.work ℓ) U i r ∧
  Wide.RowKemLate (signer ℓ W) (Sess.work ℓ) U i r ∧ Wide.RowsOpen U i y r ∧ RowCut U i r ∧ RowEnd U i y r

/-- The two distinguishers of ML-KEM-1024 have one advantage, and so have the two for the streams. The program of the term
NMA is that of RowEnd, and the term MLWE65 equals the advantage of the program there. -/
def Equal : Prop := (∀ (K : Kem) (n c j : ℕ) (l : Fin n) B, cca K ((Tool.Hyb.toPairLate K c j l).run B) = cca K ((toPair K c j l).run B)) ∧
  (∀ (ℓ : Line) (W : World ℓ.n) weak B,
    streams W.prf ((Costs.toStreamsCut ℓ W weak).run B ()) = streams W.prf ((Sess.toStreams ℓ W weak).run B ())) ∧
  ∀ D : KeyOnly, fillLow D = Ladder.withRefill (W := Common.World.rom) D ∧ mlweAt stockKey (judge shownHigh (fillLow D)) = stockMlweAdv D
/-- The messages of the adversary of the rows, for N moves in the outer game. -/
def Sent : Prop := ∀ (ℓ : Line) (W : World ℓ.n) w (A : Adversary (W := W) w) N, Sends Sum.isLeft A N → Sends Wide.mark (direct A) (2 * N + 2)
/-- The calls that each reduction makes to its challenger: decapsulations, uses of F under one key, streams on the exact side
(Figures counts those of the cut distinguisher), and requests for signatures. A use reads up to 320 blocks of F, and that of
an offer 160. Within n allows n calls for each adversary, and Asks applies its last argument to the count N of the adversary's messages. -/
def Asked : Prop := EachOpen fun ℓ W U i _ => ∀ c r, let T := signer ℓ W
  (∀ j l, Costs.Within (kemDistinguisher c U i r · j l) (2 * (ℓ.n - 1)) ∧
    Costs.Within (fun B => (toPair W.kem (ℓ.n ^ 2) j l).run ((toKem T c U i).run (runStage U i r B))) (2 * (ℓ.n - 1))) ∧
  (∀ κ B, Law.Calls (fun _ => true) (prfDistinguisher c U i r B κ) (W.qOff + 3 * Sess.work ℓ * W.qC + 2 * ℓ.n * W.qRun + 64)) ∧
  (∀ weak, Asks (fun B => (Sess.toStreams ℓ W weak).run (triesStage U i r B)) Wide.mark fun N => 2 * ℓ.K * (2 ^ ℓ.n * (N + 4) + 2)) ∧
  (∀ j, Asks (identityForger (W := W) · j) Wide.mark (· + 6) ∧ Asks (identityForgerHeads (W := W) · j) Wide.mark (· + 8)) ∧
  ∀ j, Asks (sessionForger U i r · j) Wide.mark (· + 6)
def Solvers : Prop := Wide.Lifts ∧ Sent ∧ Rows ∧ Equal ∧ Asked
end Rime.Tie.OpenTie.Outer
