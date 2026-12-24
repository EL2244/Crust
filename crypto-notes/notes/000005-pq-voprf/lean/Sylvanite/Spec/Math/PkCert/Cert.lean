import Sylvanite.Spec.Lemmas.Math.PkCert.Cert
/-!
# One group of the pi_pk certificate: its published constants, KeyGen's integer test, the proved bound and the integer side conditions
-/

namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
variable {N h q : ℕ} [NeZero N] {ι : Type} [Fintype ι]

/-- The published constants of one group (SPEC.md 8.1); `bd` is indexed by the embedding. -/
structure Grp where
  spectral : Bool
  F2 : ℤ
  fb : ℕ
  nb : ℕ
  bd : ℕ → ℤ
  /-- Bound on the Gram values once wrapping is excluded. -/
  M : ℤ
  /-- Bound on the table error once wrapping is excluded. -/
  e : ℤ

namespace Grp
variable (G : Grp)

/-- KeyGen's integer test (SPEC.md 8.1): every certificate value is in range. -/
def Test (h κ : ℕ) (T : ℕ → ℤ) (E : ι → Neg ℤ N) : Prop :=
  (0 ≤ G.F2 - cf (gram E) 0 ∧ G.F2 - cf (gram E) 0 < 2 ^ G.fb) ∧ (G.spectral → ∀ i < h,
    0 ≤ G.bd i - tabSum N h κ T (cf (gram E)) i ∧ G.bd i - tabSum N h κ T (cf (gram E)) i < 2 ^ G.nb)

/-- The proved bound on `2^κ G(w_k)`. -/
def up (h κ k : ℕ) : ℤ := if G.spectral then G.bd k + G.e else 2 ^ κ * (h * G.F2)

/-- The integer side conditions, for `N = 2h` and guard bound `B2`. -/
def ok (h q κ : ℕ) (B2 : ℤ) : Bool :=
  B2 + 2 ^ G.fb ≤ q + G.F2 && (!G.spectral ||
    (0 ≤ G.e && ((h : ℤ) - 1) * G.M * G.F2 ≤ 8 * G.e ^ 2 && 0 < G.M && G.e ≤ 2 ^ κ * G.M &&
    (List.range h).all fun k => G.bd k + G.e ≤ 2 ^ κ * G.M &&
      2 ^ κ * (h * G.F2) + (h * G.F2 + 1) / 2 + 2 ^ G.nb ≤ q + G.bd k))

end Grp
end Sylvanite.Math.PkCert
