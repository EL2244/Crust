import ExactSeeds.Statement.Further
import Fips204.Statement.DerivedFixed
/-! # The online game down to FIPS 204 as written

At the top stands the online game, with an ideal engine, one key and no party. At the bottom stands a written forger against
ML-DSA-65 as the standard computes it: KeyGen_internal on a seed, the hedged Sign_internal and Verify_internal, with `t₁` alone in
the public key. `X` holds any two fixed functions in place of SHAKE256 and SHAKE128, and `b` bounds the standard's loops.

The bound does not rest on the standard's unforgeability alone. It also needs SHAKE256 to be pseudorandom in four uses, against
`N + M + 3` written distinguishers, whose advantages enter with a minus sign and cannot be dropped. The term `runsOut` is a
fifth assumption: it is the chance of a written search for an input on which SampleInBall passes its bound, and it reads the
forger. The share of atypical keys, the chance that ExpandA passes its bound and the mean over the seed are statistics of the fixed
functions, and their size is a premise. A failure of ExpandS lies in the second advantage. The loops are the standard's from
`Bound.least` on (221, 481, 298 and 814), and `M` is about `2^38`. At `N = 5.14 · 2^64` the cap `N + M` on requests passes `2^64`. `Fips204.Statement.DerivedFixed` and `Further.StandardKey` say more on these terms. The
fourth use is an assumption only up to 13,107 passes. At `N = 5.14 · 2^64` the term for a repeated `rnd` is about `2^-123`.

The online game still draws its key and nonces, and it reads signatures as values, with the verifier of the games. Running time,
quantum calls and the external interface with context strings are left out. -/
noncomputable section
namespace ExactSeeds.Further
open Common Online Fips204
open Fips204.Fixed (plain toReal advantage runsOut)
open scoped BigOperators

/-- **FIPS 204 as written.** A forger that starts `N` attempts gives a forger of the standard with at most `N + M` requests, in the
ordinary and in the strong game. It finds `t₀` from `M` signatures, and passes between bytes and values. -/
def AsWritten : Prop := ∀ (X : Xof) (b : Bound) (S : Setting) (strong : Bool) (N L M : ℕ) (B : Forger (plain X b))
    (pre : Bytes) (solver : LowBits.Solver), Starts _ B N → S.σ.delta < 1 → b.tries = L + 1 → b.ball ≤ 256 →
  let W := plain X b
  let F : Fixed.Forger := toReal X b (LowBits.reduce W pre solver M (toStock W S L B))
  let derived : ℝ :=
    - advantage X b strong false F (N + M) + (N + M) ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false F
  let hidden : ℝ := LowBits.atypical W pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  W.Pr (game W S strong B) ≤ S.theta ^ N * (Fixed.chance X b strong false F + derived + hidden +
    (𝔼 rho, min 1 (N * (if strong then strongTerm S L else S.term) (matrixOf X.G b rho))) + N / 2 ^ 299) ∧
  ∀ pk, (F pk).Calls (·.isRight) (N + M)
end ExactSeeds.Further
