import Sylvanite.Spec.Math.PkCert.Suites
/-! The certificates of the four suites pass `ok`, and each `Fits` the parameters with its `N`, `q`, `d` and `t`. -/
namespace Sylvanite.Math.PkCert.Suites
open Sylvanite.Neg

theorem p192t_ok : p192t.ok 256 2146959361 256 = true := by decide +kernel

theorem p192t_fits (P : Params) (hN : P.N = 256) (hq : P.q = 2146959361) (hd : P.d = 256)
    (ht : ∀ i : Fin P.d, coeff P.t i = PrimeCert.Cat3.t256.getD i 0) : p192t.Fits P :=
  ⟨_, t256_len.trans hd.symm, ht, by rw [hN]; exact cos256_ok, tt256_ok,
    by rw [hN, hq, hd]; exact p192t_ok⟩

theorem v192_ok : v192.ok 512 281255933378561 64 = true := by decide +kernel

theorem v192_fits (P : Params) (hN : P.N = 512) (hq : P.q = 281255933378561) (hd : P.d = 64)
    (ht : ∀ i : Fin P.d, coeff P.t i = PrimeCert.Cat3.t64.getD i 0) : v192.Fits P :=
  ⟨_, t64_len.trans hd.symm, ht, by rw [hN]; exact cos512_ok, tt64_ok,
    by rw [hN, hq, hd]; exact v192_ok⟩

theorem v192t_ok : v192t.ok 512 281255933378561 64 = true := by decide +kernel

theorem v192t_fits (P : Params) (hN : P.N = 512) (hq : P.q = 281255933378561) (hd : P.d = 64)
    (ht : ∀ i : Fin P.d, coeff P.t i = PrimeCert.Cat3.t64.getD i 0) : v192t.Fits P :=
  ⟨_, t64_len.trans hd.symm, ht, by rw [hN]; exact cos512_ok, tt64_ok,
    by rw [hN, hq, hd]; exact v192t_ok⟩

theorem b192_ok : b192.ok 512 281255933378561 64 = true := by decide +kernel

theorem b192_fits (P : Params) (hN : P.N = 512) (hq : P.q = 281255933378561) (hd : P.d = 64)
    (ht : ∀ i : Fin P.d, coeff P.t i = PrimeCert.Cat3.t64.getD i 0) : b192.Fits P :=
  ⟨_, t64_len.trans hd.symm, ht, by rw [hN]; exact cos512_ok, tt64_ok,
    by rw [hN, hq, hd]; exact b192_ok⟩

end Sylvanite.Math.PkCert.Suites
