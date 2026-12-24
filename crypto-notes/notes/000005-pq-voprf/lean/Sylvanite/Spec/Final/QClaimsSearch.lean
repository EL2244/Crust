import Sylvanite.Spec.Final.QClaimsPrf
/-!
Terms and counts for the games in the quantum random-oracle model that are won by a guess under one key: forging with
all oracles, and guessing a password.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Quantum

/-- A bound on the chance of a guess that succeeds with probability `p` against a random function, when the
symbols of the key are random. -/
noncomputable def guessed (p : ℝ≥0∞) (T : ℕ) : ℝ≥0∞ := (rt p + 3 * T / 2 ^ num(level / 2) + T ^ 3 / 2 ^ num(fpBits / 2 - 15)) ^ 2

/-- Counts the thefts under keys other than `i`. -/
def Pw.wOther (i : ℕ) : Pw → ℕ
  | .steal j _ => if j = i then 0 else 1
  | _ => 0

open Classical in
/-- Counts the laws with passwords of several lengths, or with `g + 1` passwords of probability above `p`. -/
noncomputable def Pw.wLoose (g : ℕ) (p : ℝ≥0∞) : Pw → ℕ
  | .enrol D => if Guessable D (g + 1) p then 0 else 1
  | _ => 0

/-- The calls of the PRF: the slots of each request, and one for each output. -/
noncomputable def Count.symbols (n : Count) (Z : Suite) : ℕ :=
  (Z.P.nMain + Z.P.nChk) * n.eval + (n.value + n.check + Z.P.nMain * n.session)

end Sylvanite.Final
