import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Spec.Code.NumbersShape
import Sylvanite.Proof.Impl.ProtoNew
import Sylvanite.Proof.Impl.ProtoAgrees
import Sylvanite.Proof.Impl.NizkClientSuites
import Sylvanite.Proof.Impl.NizkPkSuites
import Sylvanite.Proof.Impl.SampleBase
import Sylvanite.Gen.Transcript
/-! What SPEC 2, 5, 7 and 8 say about the constants, checked on the Rust constants, and their
agreement with the constants of the Lean specification. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Numbers
open Suites Nizk PrimeCert

/-! ### The field (SPEC 2.1) -/

theorem field_facts :
    Cat3.p.Prime ∧ 2 ^ num(fpBits) < Cat3.p ∧ Cat3.p < 2 ^ num(fpBits + 1) ∧ Cat3.l * Cat3.g + 1 = Cat3.p ∧
    (∀ r, r.Prime → r ∣ Cat3.l → 2 ^ 25 < r) ∧ 2 ^ num(level) ≤ Cat3.l ∧ 2 ^ num(2 * level) ≤ Cat3.g ∧
    words params_prf.PRF_P.val = Cat3.p ∧ words params_prf.PRF_L.val = Cat3.l ∧
    words params_prf.PRF_G.val = Cat3.g ∧
    words params_prf.Y0_256.val < Cat3.p ∧
    words params_prf.Y0_64.val = words params_prf.Y0_256.val ^ 4 % Cat3.p :=
  ⟨Cat3.p_prime, by decide +kernel, by decide +kernel, Cat3.l_mul_g, fun _ => l_factor,
    Cat3.sizes.1, Cat3.sizes.2, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-! ### The base sampler's tables (SPEC 5), over the common denominator `2048 ^ (255²)` -/

def weight (j : ℕ) : ℕ := (if j = 0 then 1 else 2) * (2045 ^ (j * j) * 2048 ^ (255 * 255 - j * j))
/-- Partial sums. -/
def sums (l : List ℕ) : List ℕ := (l.scanl (· + ·) 0).tail
/-- FAST and SLOW from the weights `w` and their sum `Z`. -/
def tables (w : List ℕ) (Z : ℕ) : List ℕ × ℕ × List ℕ :=
  let a := w.zipIdx.map fun x => if x.2 < 96 then 2 ^ 31 * x.1 / Z else 0
  let Rm := 2 ^ 31 - a.sum
  let b := (w.zip a).map fun x => 2 ^ 127 * (2 ^ 31 * x.1 - x.2 * Z) / (Rm * Z)
  (sums (a.take 96), Rm, sums (((b.headD 0 + (2 ^ 127 - b.sum)) :: b.tail).take 255))

theorem sample_tables :
    tables ((List.range 256).map weight) ((List.range 256).map weight).sum =
      (sample_table.FAST.val.map (·.val), 549, sample_table.SLOW.val.map (·.val)) := by
  decide +kernel

theorem pow_eq_one_iff_powMod {q x n : ℕ} (hq : 1 < q) : (x : ZMod q) ^ n = 1 ↔ PrimeCert.powMod x n q = 1 := by
  rw [PrimeCert.powMod_eq, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hq]

/-- A certificate for the least primitive root, from the prime factors `fs` of `q - 1` with multiplicity. -/
theorem leastPrimitive_of {q g : ℕ} (fs : List ℕ) (hp : ∀ r ∈ fs, r.Prime)
    (h : 2 < q ∧ fs.prod = q - 1 ∧ PrimeCert.powMod g (q - 1) q = 1 ∧ (∀ r ∈ fs, PrimeCert.powMod g ((q - 1) / r) q ≠ 1) ∧
      ∀ x < g, PrimeCert.powMod x (q - 1) q ≠ 1 ∨ ∃ r ∈ fs, PrimeCert.powMod x ((q - 1) / r) q = 1) :
    LeastPrimitive q g := by
  obtain ⟨hq, e, h1, h2, h3⟩ := h
  have hq1 : 1 < q := by omega
  refine ⟨?_, fun x hx hr => ?_⟩
  · rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_of_pow_and_pow_div_prime (by omega) ((pow_eq_one_iff_powMod hq1).2 h1)
      fun r hr hd => ?_
    obtain ⟨a, ha, hra⟩ := (hr.prime.dvd_prod_iff (L := fs)).1 (e ▸ hd)
    rw [(Nat.prime_dvd_prime_iff_eq hr (hp a ha)).1 hra, Ne, pow_eq_one_iff_powMod hq1]
    exact h2 a ha
  · rcases h3 x hx with h | ⟨r, hm, h⟩
    · exact h ((pow_eq_one_iff_powMod hq1).1 hr.pow_eq_one)
    · have hd := hr.dvd_of_pow_eq_one _ ((pow_eq_one_iff_powMod hq1).2 h)
      have hr1 := (hp r hm).one_lt
      have h0 : 0 < (q - 1) / r := Nat.div_pos (Nat.le_of_dvd (by omega) (e ▸ List.dvd_prod hm)) (by omega)
      exact absurd (Nat.le_of_dvd h0 hd) (not_le.2 (Nat.div_lt_self (by omega) hr1))

/-- Primes below 2048 that divide `n`, with multiplicity up to 40. -/
def smallFactors (n : ℕ) : List ℕ :=
  ((List.range 2048).filter fun r => 2 ≤ r ∧ n % r = 0 ∧ (List.range r).all fun a => a < 2 ∨ r % a ≠ 0).flatMap
    fun r => ((List.range 40).filter fun i => n % r ^ (i + 1) = 0).map fun _ => r

theorem smallFactors_prime (n : ℕ) : ∀ r ∈ smallFactors n, r.Prime := by
  intro r h
  simp only [smallFactors, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨a, ⟨-, h2, -, h3⟩, -, -, rfl⟩ := h
  refine Nat.prime_def_lt.2 ⟨h2, fun m hm hd => ?_⟩
  have := h3 m hm
  have h0 : m ≠ 0 := by rintro rfl; simp at hd; omega
  have := Nat.mod_eq_zero_of_dvd hd
  omega

protected theorem _root_.Sylvanite.SuiteId.shape (s : SuiteId) : Shape s.rust := by
  constructor
  case gen => exact leastPrimitive_of _ (smallFactors_prime (s.rust.q.val - 1)) (by cases s <;> decide +kernel)
  all_goals cases s <;> decide +kernel

protected theorem _root_.Sylvanite.SuiteId.same (s : SuiteId) : Same s.rust s.C s.cl s.key :=
  ⟨s.agrees, s.newOk, s.clAgrees, s.pkAgrees, by cases s <;> decide +kernel⟩

end Sylvanite.Impl.Numbers
