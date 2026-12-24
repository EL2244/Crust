import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.NizkClientParams
import Sylvanite.Proof.Math.Nizk.ClientSuites
import Sylvanite.Gen.Suites
/-! Every suite of suites.rs describes the client configuration of the specification. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk

/-- The root of the code's formula, checked by repeated squaring on natural numbers. -/
theorem root_of_check {q g n x : ℕ} (h : PrimeCert.powMod g n q = x % q) : (x : ZMod q) = (g : ZMod q) ^ n := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', ← h, PrimeCert.powMod_eq]

protected theorem _root_.Sylvanite.SuiteId.clAgrees (s : SuiteId) : ClAgrees s.rust s.cl where
  num := by cases s <;> decide +kernel
  e_eq := by cases s <;> rfl
  beta := by cases s <;> simp only [suites.P192T, suites.V192, suites.V192T, suites.B192] <;> rfl
  psi := by cases s <;> exact root_of_check (by decide +kernel)
  basis := by cases s <;> exact .rfl
  ok := s.clOk

end Sylvanite.Impl
