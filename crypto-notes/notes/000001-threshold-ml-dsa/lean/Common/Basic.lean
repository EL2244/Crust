import Mathlib.Data.ZMod.Basic
/-! # The modulus, bytes and centred remainders

These four definitions are shared by the executable standard (Fips204) and by the algebraic model that the games use. -/
namespace Common

/-- The modulus of ML-DSA. -/
abbrev q : ℕ := 8380417
abbrev Fq := ZMod q
/-- A string of bytes. -/
abbrev Bytes := List (Fin 256)
/-- r mod± m (FIPS 204, section 2.3): the representative of r in (-m/2, m/2]. -/
def modpm (r m : ℤ) : ℤ := if r % m ≤ m / 2 then r % m else r % m - m

end Common
