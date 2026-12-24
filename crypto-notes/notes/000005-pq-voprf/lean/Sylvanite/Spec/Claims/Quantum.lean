import Sylvanite.Spec.Claims.Suite
import Sylvanite.Spec.Cost.Omu
import Sylvanite.Spec.Math.Quantum.PrfSuites
import Sylvanite.Spec.Math.Leak.QPrfClaims
import Sylvanite.Spec.Math.Leak.CoreSuites
import Sylvanite.Spec.Leak.QRedSim
import Sylvanite.Spec.Leak.QExtraClaims
import Sylvanite.Spec.Math.Quantum.ThinExt
import Sylvanite.Spec.Final.Defined
import Sylvanite.Spec.Math.Quantum.SeekClaims
import Sylvanite.Spec.Math.Quantum.ExpCost
import Sylvanite.Spec.Math.Quantum.RedSuites
import Sylvanite.Spec.Code.Final.QClaims
/-! The parts from which the reductions and simulators against quantum adversaries are built, by suite. -/
namespace Sylvanite.Claim
open Final Suites Nizk Quantum Scheme

/-- The protocol with typed hash functions. -/
noncomputable abbrev Row.Z (S : Row) : Suite := S.C.suite (proofs S.C.hashes S.cl S.key)

structure QRow (S : Row) where
  /-- The facts about encodings, coins and proofs on which the typed game rests, and the conditions on the client's proof. -/
  T : Setting S.C (proofs S.C.hashes S.cl S.key)
  ok : S.cl.Ok
  norms : S.cl.Norms num(level)
  /-- The constants of the Gaussian sampler of the key simulator. -/
  (gaussC : List ℕ) (gaussB : ℕ)
  /-- The first attempt of KeyGen. -/
  first : Fin S.P.keyTries
  /-- The factor of `Count.sharp ^ 2 / 2 ^ level` in the bound on forgery. -/
  g : ℕ
  /-- The bits of the term in the bound on correctness that no count multiplies. -/
  wrongBits : ℕ

@[reducible] noncomputable def _root_.Sylvanite.SuiteId.q (s : SuiteId) : QRow s.row :=
  { T := s.setting, ok := s.clOk, norms := s.clNorms, gaussC := s.gaussC, gaussB := s.gaussB, first := ⟨0, by cases s <;> decide⟩,
    g := s.qloss, wrongBits := s.runBits }

namespace Row
variable (S : Row)

/-- What the code declassifies, and how a reduction that holds a key recomputes it. -/
noncomputable abbrev shows := Sylvanite.shows S.C.hashes S.cl S.key
noncomputable abbrev keptLazy := Leak.keptLazy S.C S.cl S.key

/-- The specification that shows what a call of the API shows without traces, its simulated clients, and the games
of the API over hash primitives `h` for a uniform function that is queried in superposition. -/
noncomputable abbrev qspec := S.D.spec.mapLeak Impl.Code.noAttempt
noncomputable abbrev qclients := S.D.sim.mapLeak Impl.Code.noAttempt
noncomputable abbrev qgame (twice : Bool) (h : ∀ O, Hashing O) (M : Reg Bytes) :=
  Impl.Code.qapiPlay S.D S.rust.id twice h M
end Row

namespace QRow
variable {S : Row} (Q : QRow S) (pk : S.cl.Picks) (π : S.Z.pk.Proof)

/-! Programs on lists, whose operations the claims count. `pk` chooses among preimages, and `π` is the proof
string of the stand-in for keys that were not made. -/
noncomputable abbrev thin := S.D.thin pk Q.gaussC Q.gaussB Q.first
noncomputable abbrev makerL := QPrfL.makerL S.shows Q.T S.keptLazy
noncomputable abbrev seekOmuT {M : Reg Bytes} := QPrfL.seekOmuT (M := M) S.shows Q.T S.keptLazy (Q.thin pk) π
noncomputable abbrev seekPwT {M : Reg Bytes} := QPrfL.seekPwT (M := M) S.shows Q.T S.keptLazy (Q.thin pk) π

end QRow
end Sylvanite.Claim
