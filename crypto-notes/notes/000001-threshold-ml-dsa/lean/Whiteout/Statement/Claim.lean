import Common.Ladder.Statement.Convolve
import Whiteout.Proof.Budget
import Whiteout.Proof.General.CapDefs
import Whiteout.Statement.Solver
/-! # Whiteout: the reductions and the claims

Both reductions run the adversary once, inside one simulator that holds no key. The simulator knows `t` and one noisy copy
of the key. It answers a commit by a random digest, and opens all but the last honest commitment of a session to uniform
values. At the last opening it splits a hint for a fresh challenge off the copy, derives the summed commitment from
it, and programs the challenge hash at the 256 candidates. It repeats this draw until steering picks the candidate that
it guessed, which takes about 257 draws, and gives up after `cap` of them. Responses are uniform but for the last one of a
session, which shows the hint. An expired session gives its hint back to the copy.

The loop, the calls and both reductions lie under `Statement/Simulator`; ring types, rotations, width arithmetic,
smoothing bounds, the discrete Gaussian and the flattening of vectors are helpers in `Proof`. `Games` holds the state and the answers that need no hint, `Machine` the
calls on the noisy copy, `Calls` the tie between the two, and `Capped` the loop and both reductions. `Gauss` and `Draws`
hold the Gaussians and the single draws, and `Scheme` makes Whiteout and its adversary a case of them. A step draws real
Gaussians and inverts matrices of size 2,816. Its precision and running time are no part of these statements.

No feasible form of the reductions is shown. Both keep 2,816 real numbers through all steps of the adversary. A draw inverts a
matrix of size 2,816 and takes a square root, about 2³⁴ steps as written, and it samples exact discrete Gaussians around real
centres. A remark that is not proved: each matrix consists of 11 negacyclic blocks, so a draw is a few transforms of size 256.
No term pays for cutting real numbers to a finite precision. -/

noncomputable section
namespace Whiteout
open Common Classical MeasureTheory
open scoped ENNReal
variable {N : ℕ} [NeZero N] {S : Setting N} {Ω : Type}

/-- The most draws that the simulator makes for one opening. -/
def cap : ℕ := 131072

/-- The two parts of a real vector as one vector. -/
def joined (f : Vec 5 ℝ × Vec 6 ℝ) : Base.Ring.Ix → ℝ := Sum.elim (unflat f.1) (unflat f.2)

/-- The distinguisher for MLWE with a rounded secret, as its probability of accepting. From the fraction `f` and the sample `t` it
draws a Gaussian integer vector `j`, takes `t + [A | I] j` as the key and a multiple of `j - f` as the noisy copy, runs the simulator, and
accepts if the adversary forges. -/
def toMlwe (hS : S.Valid) (ν : PMF Ω) {R : Ω → Mat → Rule N} (hR : ∀ ω A, (R ω A).Valid) (B : Ω → Mat → Adversary N) (n : ℕ)
    (A : Mat) (f : Vec 5 ℝ × Vec 6 ℝ) (t : Vec 6 Fq) : ℝ≥0∞ :=
  mean ν fun ω => General.Cap.B1c (lifted A (R ω A) (B ω A) n) (hyp hS (hR ω A) A) cap (n + 1) (joined f, t)

/-- The solver for SelfTargetMSIS. It takes the target as the key, draws the noisy copy by itself, runs the simulator with
its oracle at all points that it does not program, and outputs `μ`, `w₁` and `z` of the forgery. -/
def toStmsis (hS : S.Valid) {R : Rule N} (hR : R.Valid) (A : Mat) (B : Adversary N) (n : ℕ) :
    Solver (General.Y4 (ty N) × General.Hid (ty N)) :=
  let M := General.Cap.B2c (lifted A R B n) (hyp hS hR A) (fun _ _ => 0) cap
  { start := M.init, prob := M.prob, ask := M.ask, step := M.upd, markov := M.markov
    out := fun y => let x := (lifted A R B n).out y.1.b.view
      ((x.1, recomputed A R y.1.b.view.1.1 x.2), x.2.2.1) }

/-- The solver's probability of success, over the coins and the matrix. -/
def solved (hS : S.Valid) (ν : PMF Ω) {R : Ω → Mat → Rule N} (hR : ∀ ω A, (R ω A).Valid) (B : Ω → Mat → Adversary N)
    (n : ℕ) : ℝ :=
  (mean ν fun ω => mean (unif Mat) fun A => (toStmsis hS (hR ω A) A (B ω A) n).success A (R ω A).ball (n + 1)).toReal

/-- **Unforgeability.** At each of the three sets, a forgery on a digest for which no honest party opened a commitment breaks
MLWE with a rounded secret at the widths that the budget leaves, or SelfTargetMSIS at ML-DSA-65's bound for the rule's
`ball`. At the first two sets the second width is under 2, and the MLWE term is reduced no further. The widths read the
set's own budget `S.P.budget`, so a deployment with a smaller budget meets the theorem at the same widths and gains
nothing here. The solver asks for at
most 256 values of the hash in a step. The step from `ball` to SampleInBall on the hash of FIPS 204 is not in Lean. -/
def Unforgeable : Prop := ∀ (N : ℕ) [NeZero N] (S : Setting N) (hS : S.Valid) (Ω : Type) (ν : PMF Ω)
  (R : Ω → Mat → Rule N) (hR : ∀ ω A, (R ω A).Valid) (B : Ω → Mat → Adversary N) (n : ℕ), n < 2 ^ 207 →
  forgery S ν R B n ≤ bound N n (mlweR S.P.left₁ S.P.left₂ (toMlwe hS ν hR B n) + solved hS ν hR B n) ∧
  ∀ ω A y, ((toStmsis hS (hR ω A) A (B ω A) n).ask y).ncard ≤ 256

/-- **On ML-DSA-65's own MLWE.** At the small budget the widths that are left contain a stock secret, at a cost of 0.7 bits.
The premise bounds the advantage against ML-DSA-65's MLWE of the distinguisher with its fraction fixed, for every
fraction. So the fraction is advice, of 2,816 real numbers. -/
def UnforgeableStock : Prop := ∀ (N : ℕ) [NeZero N] (S : Setting N) (hS : S.Valid) (Ω : Type) (ν : PMF Ω)
  (R : Ω → Mat → Rule N) (hR : ∀ ω A, (R ω A).Valid) (B : Ω → Mat → Adversary N) (n : ℕ) (ε : ℝ), n < 2 ^ 207 →
  S.P = frugal → (∀ f, |World.rom.mlwe65 (Ladder.atFraction S.P.left₁ S.P.left₂ (toMlwe hS ν hR B n) f)| ≤ ε) →
  forgery S ν R B n ≤ bound N n (1.6 * (ε + solved hS ν hR B n))

end Whiteout
end
