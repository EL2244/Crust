import Sylvanite.Spec.Code.Final.Claims
import Sylvanite.Spec.Uc.DataSealed
/-! The real world of the simulation claims for code/core/src/api.rs. -/
open Aeneas Aeneas.Std ENNReal
namespace Sylvanite.Impl.Code
open Final Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8)

/-- The probability that `E` outputs `true` against servers and clients that run the API, when the
hash function is uniformly random. -/
noncomputable def ucReal (twice : Bool) (h : ∀ O, Hashing O) {free} (lim : ℕ∞)
    (E : Uc.Env Rom free (Option Bool) Bool) : ℝ≥0∞ :=
  mean fun O => Uc.real (M := fixed O) (api D id twice (h O)) lim E true

variable {D id}
section
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : Nizk.ClientCfg P K}
  {k : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c k)) (id : U8)
  [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] (n : Numbers)

def Simulates : Prop := ∀ twice h, D.Simulates noAttempt (ucReal D id twice h) n
def SimulatesVerifiable : Prop := ∀ twice h, D.SimulatesVerifiable noAttempt (ucReal D id twice h) n
def SimulatesSealed : Prop := ∀ twice h, D.SimulatesSealed noAttempt (ucReal D id twice h) n
omit [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] in
def Frugal : Prop := ∀ twice h, D.Frugal noAttempt (ucReal D id twice h)

end

end Sylvanite.Impl.Code
