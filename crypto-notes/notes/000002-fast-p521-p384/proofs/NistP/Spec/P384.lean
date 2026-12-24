import NistP.Spec.Curve
import NistP.Spec.CurveCheck
import NistP.Spec.Cert384

/-!
# P-384 is a curve of prime order
-/
namespace NistP

/-- STATUS: The group order `n` of P-384 is prime. -/
theorem n384_prime : params384.n.Prime := ecpp_sound certN384_ok

theorem params384_check : params384.check 2
    0x35753bb3a894cb91520630ee15f9ce5dcf713d90c66a227207f339a5d8530504c51d7ea5d7844d81b8daa259f9170fee
    = true := by decide +kernel

/-- STATUS: The parameters of P-384 define a curve over a prime field whose points form a group of
prime order `n`, with `G` a finite point. -/
def P384 : Curve where
  toParams := params384
  p_prime := (Params.check_sound n384_prime params384_check).1
  n_prime := n384_prime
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
  disc_ne := (Params.check_sound n384_prime params384_check).2.1
  g_nonsingular := (Params.check_sound n384_prime params384_check).2.2.1
  card_eq := (Params.check_sound n384_prime params384_check).2.2.2

end NistP
