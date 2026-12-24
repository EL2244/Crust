import Sylvanite.Spec.QuantumRun
import Sylvanite.Proof.Math.Quantum.ThinServers
import Sylvanite.Proof.Math.Quantum.HatFrom
/-! What is needed to go from KeyGen to the reductions of `Thin.playWith`, for any experiment. -/
open ENNReal Matrix
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge Cost
open Sylvanite.Comp hiding pure

namespace Suite
variable {S : Suite} {M : Reg S.Q}

/-- The chance that the experiment succeeds on a key from KeyGen. -/
noncomputable def After.won (B : S.After M) : ℝ≥0∞ :=
  Ex (S.keyGen.run S.rom S.noLogs) fun o =>
    o.1.elim 0 fun sk => Pr ((B.sym sk.pub o.2).eval (symK sk.coins.k)) (· = true)

/-- That chance is at most `K (x + (g + 1) / 2 ^ level)`, with `x` the advantage against the assumptions, plus two
terms in the number `T` of queries and `2 ^ -207`. -/
def After.Steps (B : S.After M) (K T : ℕ) (x g : ℝ≥0∞) : Prop :=
  B.won ≤ K * (x + (g + 1) / 2 ^ num(level)) + (T ^ 3 / 2 ^ num(fpBits / 2 * 2 - 24) + T / 2 ^ num(digestBits - 18) + 1 / 2 ^ 207)
end Suite

namespace Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- `run` has the law of `D` on a random function that extends the table, for published keys. -/
def Thin.Runs (U : Thin C N) (run : Run C N) (D : (C.suite N).Pub → SymStr (C.suite N) Bool) : Prop :=
  ∃ ok : (C.suite N).Pub → Prop, (∀ A mat, (U.pub A mat).Ends fun o => ∀ k, o = some k → ok k) ∧
    ∀ k, ok k → ∀ L G, (run k L).eval G = Sylvanite.out (unif _) ((D k).subst (fixCalls G)) L

/-- `run` on strings is the typed experiment `B L`, whose side table starts at `L`. -/
def Thin.Realizes (U : Thin C N) {M : Reg (C.suite N).Q} (B : Log _ U.β.SideR → (C.suite N).After M)
    (run : Run C N) : Prop :=
  ∃ D, (∀ G L, Matches (Z := C.seeding N) G (B L) (ownTab U.β G D L)) ∧ U.Runs run D


end Final
end Sylvanite
