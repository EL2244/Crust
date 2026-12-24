import Sylvanite.Spec.Final.QClaimsSearch
/-!
Separate counts and bound terms for the claims in the quantum random-oracle model: `Count.few`, `Count.proved`,
`Count.loud` and `Count.heard`, and the costs of extraction, rekeying, guesses, derived seeds and the victim's
sessions. `Count.few` leaves out KeyGen, reloads and what honest clients hash for their proofs, and `Count.proved`
adds the last. `T` counts all calls. The cost of extraction grows with `s`, which the claims set to `Count.heard`, or with
traces to `Count.heardAt`. The victim's term keeps `Count.light`, with `2 ^ 43` for each key or reload. The reductions and
the simulator are in QClaimsRed.lean and QClaimsRedPrf.lean; they run every honest call, also those that a count leaves out.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Quantum

/-- The adversary's queries and a small multiple of its calls. -/
def Count.few (n : Count) : ℕ :=
  n.hash + 2 ^ 11 * n.eval + 2 ^ 4 * (n.value + n.check) + 2 ^ 12 * (n.session + n.start + n.load) +
    2 ^ 9 * (n.close + n.finish) + 2 ^ 10

/-- The calls that bear on the soundness of the client's proof. -/
def Count.proved (n : Count) : ℕ := n.few + 2 ^ 39 * (n.session + n.start)

/-- The reads of query streams of the client's proof that can pass the grinding test: an honest
session makes one for each of 32 attempts and one to verify. -/
def Count.loud (n : Count) : ℕ := n.hash + 2 * n.eval + 33 * (n.session + n.start)

/-- Just above the geometric mean of `loud` and `proved`. -/
def Count.heard (n : Count) : ℕ := (n.loud * n.proved).sqrt + 1

/-- The cost in amplitude of extracting witnesses. -/
noncomputable def extracting (s T : ℕ) : ℝ≥0∞ := 8 * s / 2 ^ num(level / 2) + T * rt T / 2 ^ num(digestBits / 2 - 7)

/-- The cost in amplitude of replacing one of `u` keys. -/
noncomputable def rekeying (u h : ℕ) : ℝ≥0∞ :=
  1 / 2 ^ 103 + (h + 2 ^ 43 * u : ℕ) / 2 ^ num(digestBits / 2 - 12) + (h + 2 ^ 43 * u : ℕ) ^ 2 / 2 ^ num(fpBits / 2 - 12)

/-- The bound for a guess against one of `u` keys that succeeds with probability `p` against a random function; `a` is the
advantage against the assumptions. -/
noncomputable def Numbers.qfind (k : Numbers) (a p : ℝ≥0∞) (u h s T : ℕ) : ℝ≥0∞ :=
  u * (rt (k.K * (a + (guessed p h + 1 / 2 ^ num(level)))) + rekeying u h + rt (guessed p h) +
    extracting s T) ^ 2

/-- Derived seeds for `u` keys. -/
noncomputable def derived (u T : ℕ) : ℝ≥0∞ := 8 * u * T / 2 ^ num(digestBits / 2)

/-- Derived seeds, watched sessions under honest keys, and evaluations that fail. -/
noncomputable def Numbers.qseen (k : Numbers) (n : Count) (T : ℕ) : ℝ≥0∞ :=
  k.qmade n.session (n.light 13 + 2 ^ 39 * n.start) T + derived n.key T

/-- The victim's sessions with the adversary as the server. -/
noncomputable def Numbers.qvictim (k : Numbers) (n : Count) (T : ℕ) : ℝ≥0∞ :=
  k.qsessions n.start (n.light 13) T + n.start * T / 2 ^ num(digestBits / 2 - 9)

end Sylvanite.Final
