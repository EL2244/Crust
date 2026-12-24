import Sylvanite.Spec.Lemmas.Math.Ring.Basic
import Sylvanite.Spec.Protocol
import Sylvanite.Spec.Lemmas.Eqns.Spec.Protocol
/-!
Basic consequences of the `Params` hypotheses: p, q and l are nonzero, p is nonzero mod q, `tq * tinv = 1`, `pi` kills
t and undoes `short`, `incl` preserves `Neg.nsq`.
-/
namespace Sylvanite.Params
variable (P : Params)

instance : NeZero P.q := ⟨P.primeq.out.ne_zero⟩
instance : NeZero P.p := ⟨P.primep.out.ne_zero⟩

theorem p_ne_zero_q : (P.p : ZMod P.q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => P.hqp ((Nat.prime_dvd_prime_iff_eq P.primeq.out P.primep.out).1 h)

theorem tq_mul_tinv : P.tq * P.tinv = 1 := by
  rw [tq, tinv, tz, mul_smul_comm, ← map_mul, ← map_mul, P.htt, map_natCast, map_natCast,
    ← mul_one (P.p : P.Rq), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod P.q), smul_smul,
    inv_mul_cancel₀ P.p_ne_zero_q, one_smul]

@[simp] theorem pi_t : P.pi P.t = 0 := (P.hker _).2 dvd_rfl

@[simp] theorem pi_short (μ : P.F) : P.pi (P.short μ) = μ := by simp [short]

theorem l_mul_g_ne_zero : P.l * P.g ≠ 0 := by
  have := P.hlg; have := P.primep.out.two_le; omega

theorem l_ne_zero : P.l ≠ 0 := left_ne_zero_of_mul P.l_mul_g_ne_zero
instance : NeZero P.l := ⟨P.l_ne_zero⟩

theorem nsq_incl (a : P.Rd) : Neg.nsq (P.incl a) = Neg.nsq a := Neg.nsq_incl P.hN a

theorem nsq_tz : Neg.nsq P.tz = Neg.nsq P.t := P.nsq_incl _

end Sylvanite.Params
