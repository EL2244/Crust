import Sylvanite.Spec.Lemmas.Math.Primes.Pock
import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.NizkPkParams
import Sylvanite.Spec.Lemmas.Math.Nizk.KeySuites
import Sylvanite.Proof.Math.PkCert.SuiteTables
import Sylvanite.Proof.Math.Protocol.Suites
import Sylvanite.Gen.Suites
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Projection.Check
/-! The Rust suites agree with the parameters of the key proof in Spec/Math/Nizk/KeySuites.lean. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk

theorem cast_powMod (q a e : ℕ) : (PrimeCert.powMod a e q : ZMod q) = (a : ZMod q) ^ e := by
  rw [PrimeCert.powMod_eq, ZMod.natCast_mod, Nat.cast_pow]

theorem primRoot_eq {q g b : ℕ} : primRoot q g b = (PrimeCert.powMod g ((q - 1) / 2 ^ (b + 1)) q : ℕ) :=
  (cast_powMod q _ _).symm

theorem roots_ok {q g : ℕ} (h : ∀ b ≤ 16,
    (PrimeCert.powMod (PrimeCert.powMod g ((q - 1) / 2 ^ (b + 1)) q) (2 ^ b) q + 1) % q = 0) :
    ∀ b ≤ 16, primRoot q g b ^ 2 ^ b = -1 := fun b hb => by
  rw [primRoot_eq, ← cast_powMod]
  have := (ZMod.natCast_eq_zero_iff _ q).2 (Nat.dvd_of_mod_eq_zero (h b hb))
  exact eq_neg_of_add_eq_zero_left (by rwa [Nat.cast_add, Nat.cast_one] at this)

theorem root_is {q g b x : ℕ} (h : x = PrimeCert.powMod g ((q - 1) / 2 ^ (b + 1)) q) :
    (x : ZMod q) = primRoot q g b := by rw [primRoot_eq, ← h]

protected theorem _root_.Sylvanite.SuiteId.pkAgrees (s : SuiteId) : PkAgrees s.rust suites.COS_T s.key := by
  have ok := s.keyOk
  cases s <;> exact ⟨⟨_, _, ok⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by simp only [keyCfg_P192T, keyCfg_V192, keyCfg_V192T, keyCfg_B192, KeyLayout.cfg, KeyLayout.nc_eq]; decide +kernel,
    ⟨by decide +kernel, roots_ok (by decide +kernel)⟩, ⟨root_is (by decide +kernel), root_is (by decide +kernel)⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by constructor <;> decide +kernel, by constructor <;> decide +kernel, by constructor <;> decide +kernel⟩

end Sylvanite.Impl
