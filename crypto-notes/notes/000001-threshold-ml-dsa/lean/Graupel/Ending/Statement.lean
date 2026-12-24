import Common.Ladder.Statement.Forgery
import Common.LowBits.Statement
/-! # Graupel: what the term on key-only forgery rests on

The bound on forgery against Graupel has one term on ML-DSA itself: the chance that an explicit program `B` forges under a
stock key of ML-DSA-65, given all of `t` and no signature, against the verifier with its limit of `ω = 55` hints. The term
enters that bound through an increasing function, beside a fixed error near `2^-136.5`. The claims here bound the term
for any program `B`, so they stand apart from that bound: once by the lattice problems under ML-DSA-65, and once by chosen-message forgery.

All games are ML-DSA-65 on ideal draws in the random oracle model: the matrix is uniform and independent of `ρ` and of the
hash, the key and the nonces are fresh draws, the signer gives up after `L` passes, messages are the formatted strings
`M'`, and calls are classical. `Fips204/Statement/Derived` treats the step to the standard's derived draws, which is
not joined to these claims, and `Quantum` treats quantum forgers. No claim counts time. -/
noncomputable section
namespace Graupel.Ending
open Common Common.Ladder Common.LowBits
/-- The term is at most the sum of ML-DSA-65's own instances of MLWE and SelfTargetMSIS, the second in the form with two calls of the hash. The first advantage carries a sign,
so its absolute value bounds it. Both solvers run `B` once and add at most four calls of the hash (`KeyOnlyForgery` in
`Common/Ladder/Statement/Forgery`). -/
def ToLattices : Prop := ∀ B : Ladder.KeyOnly .rom,
  World.rom.nma65 true B ≤ World.rom.mlwe65 (toMlwe .rom true 55 B) + World.rom.stmsis65 (toStmsis .rom true B)
/-- The term is at most EUF-CMA of the stock signer with `t₁` alone public, plus `2^-199`. The forger asks for `2^38`
signatures on random messages that begin with `pre`, finds `t₀` by the solver `S`, and runs `B` once. It reads about `2^49.7`
bytes of signatures, and `S`, which is any correct solver, gets six systems of `2^47` inequalities in 256 unknowns. The loss
covers an unusual key or a signer that gives up, a system with a second solution, and a forgery on a probed message. -/
def ToStock : Prop := ∀ (B : Ladder.KeyOnly .rom) (L : ℕ) (pre : Bytes) (S : Solver), 814 ≤ L → L ≤ 2 ^ 64 →
  World.rom.nma65 true B ≤ World.rom.euf65 false L (reduce .rom pre S (2 ^ 38) (silent .rom B)) + 1 / 2 ^ 199
end Graupel.Ending
