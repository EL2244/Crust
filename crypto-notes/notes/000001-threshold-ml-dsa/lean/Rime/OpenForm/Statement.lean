import Rime.Statement
import Rime.OpenForm.Statement.Solvers
/-! # Rime's open form: the statement

This file states the unforgeability of the open form (suite 9 of specs/rime-variants.md), at its ten rows with Gaussian
pieces and N ≤ 5. Read in this order: the game (Model/Game.lean), the exact bounds (Statement/Bound.lean), the bound with
numbers (Statement/Numbers.lean) and the rows of the solvers (Statement/Solvers.lean).

The wins. Weak: no honest party ran Reveal on the message, so one honest Reveal excuses it. Released means opened: a
challenge input is given away once all honest signers of a session revealed and one honest Sign passed its checks,
whether or not a response was sent. Strong is released, or two different signatures on one challenge input. It is not
strong unforgeability, since one session excuses one signature on each of up to K inputs (9 to 125).

The problems. MLWE is an instance of its own, at the Gaussian law of a piece, with no reduction from ML-DSA-65's. The
exact bounds, which alone cover quantum adversaries, end at SelfTargetMSIS or at forgery under a uniform key of which
the forger sees all of t. The bound with numbers reads this second end as key-only forgery of ML-DSA-65 plus one term
of its MLWE. Identity and session keys enter by the game in which the forger names rnd, which asks more than EUF-CMA of
the hedged signer. The streams of F are an assumption beside that of a PRF. At the four rows with T = N the terms for
MLWE and for the end are divided by a rate p_pass that has no lower bound.

Limits.
* Fewer than T parties are corrupt, from the start. SHAKE256 and SHAKE128 are random oracles, and a call of SHAKE256
  shows the bytes that the specification reads. An honest seed serves one description, fresh bytes are uniform, no
  state is copied, a refusal hides its reason, and returned identity signatures verify. The verifier is that of Rime/Statement.lean.
* A win asks that the run kept the counts, which no step keeps, so a host must cap them. The adversary starts the runs
  of key generation. The bound with numbers takes caps of 2^64 sessions and runs, grows with Q_g Q_run, and passes 1 near
  Q_g = Q_run = 2^63 and Q_h = 2^128. IND-CCA counts N² Q_run times in each counted run.
* There is no number for quantum adversaries. Each counted run costs them at least 8 d q Q_run / 2^256, and no witness
  puts the exact side below 1 at quantum gains.
* The rows have the weaker form Common.Hop.Solver, so a row has content through its named layer alone. A reduction makes
  up to about 2^40 calls of its own for each two moves at 480 tries, holds free private random functions, and is not
  timed. The reductions draw from exact laws, some of them conditioned, with no term for samplers. That the rows cover
  every term is read, and not proved.
* Not carried to this game: EUF-CMA of the hedged signer, the identity scheme as code, reasons, adaptive corruption,
  fewer attempts and other descriptions. Runs and wins are shown in the tie to Rust alone. -/
noncomputable section
namespace Rime.OpenForm
open Tie.OpenTie.Outer Rime.Open

/-- The game answers an oracle call by one call of a random oracle, with no draw and no change of state. So the chance of
a quantum adversary's shadow is its chance. -/
def Host : Prop := ∀ (ℓ : Line) (W : World ℓ.n) (w : Encoding.Wire (setting ℓ W)) k least c o,
  ∃ (z : (Tie.OpenTie.Outer.shakes w).Z) (m : (Tie.OpenTie.Outer.shakes w).V z → (Tie.OpenTie.Outer.shakes w).Rep o),
    ∀ s, (Tie.OpenTie.Outer.game false (Tie.OpenTie.Outer.shakes w) k least c).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s)
/-- The terms of the exact bounds against the advantages over Common: those of Rime/Statement.lean, and MSIS. -/
def Ties : Prop := Rime.Ties ∧ ∀ B, Shared.Games.Strong.msis B = msisAdv B
/-- Rime's claim for the open form under static corruption. -/
def Claim : Prop := Tie.OpenTie.Outer.Claims ∧ Tie.OpenTie.Outer.Numbers ∧ Tie.OpenTie.Outer.Figures ∧ Host ∧ Ties ∧
  Tie.OpenTie.Outer.Solvers
end Rime.OpenForm
