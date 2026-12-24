import Sylvanite.Spec.Passwords.Budget
import Sylvanite.Spec.Lemmas.Math.Quantum.Defs
/-! The numbers in the claims. The work functions bound all hash calls of a proof when the OPRF's simulator makes `a`
per query of the adversary and `c` per call. `rt` is the square root. -/
open ENNReal
namespace Sylvanite.Pw
open Quantum

/-- Two passwords pass one of `g` tests. -/
noncomputable def romTwin (g τ : ℕ) : ℝ≥0∞ := rt g * τ / 2 ^ num(digestBits / 2)
/-- Hardening: collisions and guessed keys, for `q` calls. -/
noncomputable def romErr (q T : ℕ) : ℝ≥0∞ := T ^ 2 / 2 ^ num(digestBits - 3) + (q + 1) * T / 2 ^ 252
noncomputable def qromErr (q T : ℕ) : ℝ≥0∞ := T ^ 3 / 2 ^ num(digestBits - 6) + (rt (q + 1) * T / 2 ^ 123 + (q + 1) ^ 2 / 2 ^ 253)
def Raid.raidWork (a c : ℕ) (b : Budget) : ℕ := a * b.hash + (16 * c + 128) * (b.calls + 1) + 2
def Harden.rogueWork (a c : ℕ) (b : Budget) : ℕ := a * b.hash + (2 * c + 6) * (b.calls + 1)
/-- With Argon2id as a random oracle. -/
def Raid.Argon.argWork (a c : ℕ) (b : Budget) : ℕ := (2 * a + 2) * b.hash + (16 * (2 * c) + 128) * (b.calls + 1) + 2
noncomputable def Raid.Argon.argErr (q T : ℕ) : ℝ≥0∞ := (q + 1) * T / 2 ^ 254 + T ^ 2 / 2 ^ num(digestBits - 5)

end Sylvanite.Pw
