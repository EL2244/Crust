import Sylvanite.Spec.Claims.Suite
import Sylvanite.Spec.Code.Final.Claims
/-! Short names for the claims with a random oracle, about code/core/src/api.rs without traces. -/
open ENNReal
namespace Sylvanite.Claim
open Final Impl

namespace Row
variable (S : Row)

/-- The API over hash primitives `h` that compute `O`; `twice` says whether a new key is computed twice. -/
noncomputable abbrev api (twice : Bool) {O} (h : Hashing O) := Code.api S.D S.rust.id twice h
/-- Its games when `O` is uniformly random. -/
noncomputable abbrev game (twice : Bool) (h : ∀ O, Hashing O) := Code.apiPlay S.D S.rust.id twice h

/-- The specification with the leakage of the API, which supplies the challengers and ideal worlds; the
simulated clients; the simulator for POPRF. -/
noncomputable abbrev spec := S.D.spec.mapLeak Code.noAttempt
noncomputable abbrev sim := S.D.sim.mapLeak Code.noAttempt
noncomputable abbrev prfSim := (S.D.spec.simulator S.D.last S.D.sim (M := Rom)).mapLeak Code.noAttempt

/-- The forgers that the reductions build from an adversary, and the programs around a forger that attack
Module-LWE and the PRF. -/
noncomputable abbrev forger := S.D.red.own.seeing Code.noAttempt
noncomputable abbrev setup := S.D.setup fun _ _ => pure (Data.emptyTag, [])

/-- ε_srv for the forger `F`, `u` keys and `T` calls; `F` makes at most `T` hash calls, `e` requests and `v` tests, which
bound the queries to the PRF; ε_cl for `q` sessions. -/
noncomputable abbrev server (F) (u T : ℕ) := S.plain.server (against S.setup F) u T
abbrev Uses (F) (T e v : ℕ) := Final.Uses S.setup F T e v
noncomputable abbrev client (q T : ℕ) : ℝ≥0∞ := S.plain.client q T

/-- The tags and inputs that SPEC 9.3 and 9.4 allow. -/
abbrev Allowed := Final.Allowed S.P.nMain S.tagged

/-- The protocol with typed hash functions, and its form with seeds. -/
noncomputable abbrev typed := S.C.full S.cl S.key
noncomputable abbrev seeded := S.C.seeded S.cl S.key
end Row

/-- Bounds on the probability that an honest run fails, and that Blind returns nothing. The party that chooses the inputs
makes `q` hash calls, and `T` bounds these and the calls of the honest parties together. -/
noncomputable def _root_.Sylvanite.SuiteId.runFails (s : SuiteId) (q T : ℕ) : ℝ≥0∞ :=
  1 / 2 ^ s.runBits + 1 / 2 ^ s.row.blindBits + (q + 128 : ℕ) * (2 ^ s.row.tagBits)⁻¹ + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 231
noncomputable def _root_.Sylvanite.SuiteId.blindFails (s : SuiteId) (q T : ℕ) : ℝ≥0∞ :=
  1 / 2 ^ s.row.blindBits + (q + 2 ^ 12 + 128 : ℕ) * (2 ^ s.row.tagBits)⁻¹ + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 234

end Sylvanite.Claim
