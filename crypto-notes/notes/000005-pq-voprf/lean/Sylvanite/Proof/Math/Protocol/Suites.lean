import Sylvanite.Spec.Lemmas.Math.Protocol.Suites
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Primes.Cat3
/-! The suites of params/suites.json. Written by tools/gen/suites.py; do not edit. -/
namespace Sylvanite.Suites
open PrimeCert

theorem l_factor {r : ℕ} (hr : r.Prime) (h : r ∣ Cat3.l) : 2 ^ 25 < r := by
  rw [← Cat3.l_eq, hr.prime.dvd_prod_iff] at h
  obtain ⟨a, ha, h⟩ := h
  rw [(Nat.prime_dvd_prime_iff_eq hr (Cat3.lFactors_prime a ha).1).1 h]
  exact (by decide +kernel : ∀ a ∈ Cat3.lFactors, 2 ^ 25 < a) a ha

theorem P192T_fold {r : ℕ} (hr : r.Prime) (h : r ∣ P192T.l) : 2 ^ P192T.f < r :=
  lt_of_le_of_lt (by decide +kernel) (l_factor hr h)

theorem V192_fold {r : ℕ} (hr : r.Prime) (h : r ∣ V192.l) : 2 ^ V192.f < r :=
  lt_of_le_of_lt (by decide +kernel) (l_factor hr h)

theorem V192T_fold {r : ℕ} (hr : r.Prime) (h : r ∣ V192T.l) : 2 ^ V192T.f < r :=
  lt_of_le_of_lt (by decide +kernel) (l_factor hr h)

theorem B192_fold {r : ℕ} (hr : r.Prime) (h : r ∣ B192.l) : 2 ^ B192.f < r :=
  lt_of_le_of_lt (by decide +kernel) (l_factor hr h)

end Sylvanite.Suites
