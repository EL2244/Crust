import NistP.Spec.Curve
import NistP.Spec.CurveCheck
import NistP.Spec.Cert521

/-!
# P-521 is a curve of prime order
-/
namespace NistP

/-- STATUS: The group order `n` of P-521 is prime. -/
theorem n521_prime : params521.n.Prime := ecpp_sound certN521_ok

theorem params521_check : params521.check 4
    0x23fc32ccc220da233279c222aee73fc90f680ad2035129b0a8bd8da880fec025b9cd36a966cab94750931e3782a4c0c7be7fe9a2502fceda1b0f964cdebd138289
    = true := by decide +kernel

/-- STATUS: The parameters of P-521 define a curve over a prime field whose points form a group of
prime order `n`, with `G` a finite point. -/
def P521 : Curve where
  toParams := params521
  p_prime := (Params.check_sound n521_prime params521_check).1
  n_prime := n521_prime
  p_mod_four := by decide +kernel
  p_lower := by decide +kernel
  p_upper := by decide +kernel
  n_lower := by decide +kernel
  n_lt_p := by decide +kernel
  bits_large := by decide
  bits_le := by decide
  b_lt := by decide +kernel
  gx_lt := by decide +kernel
  gy_lt := by decide +kernel
  disc_ne := (Params.check_sound n521_prime params521_check).2.1
  g_nonsingular := (Params.check_sound n521_prime params521_check).2.2.1
  card_eq := (Params.check_sound n521_prime params521_check).2.2.2

end NistP
