import Meta.Num
import Sylvanite.Spec.Code.ApiDefs
/-! The functions of sizes.rs as formulas on natural numbers. -/
open Aeneas Aeneas.Std sylvanite_core Result
namespace Sylvanite.Impl.Api

def wordsN (bits n : ℕ) : ℕ := (n * bits + 63) / 64

section
variable (s : params.Suite)

def ctN : ℕ := 8 * (wordsN s.du (s.cts * s.n * s.deg) + wordsN s.dv (s.cts * s.m * s.deg))

def clientN : ℕ :=
  8 * (num(digestWords) + wordsN s.qb (s.client.eta * (s.client.k + s.client.ell + 1)) + wordsN s.zb1 s.j1 +
    wordsN s.zb2 s.j2 + s.client.mu * wordsN s.qb (2 * s.e) +
    wordsN s.qb (s.e * (s.client.k + s.client.ell + 1)) + 1 +
    wordsN s.qb (s.client.ell * (s.client.rows + s.e)))

def bodyN : ℕ :=
  8 * (num(digestWords) + wordsN s.qb (s.n * s.m * s.deg) + wordsN s.qb (s.n * (s.tau * s.m) * s.deg) +
    wordsN s.qb (s.m * (s.tau * s.m) * s.deg))

def keyN : ℕ :=
  8 * (num(digestWords) + wordsN s.qb (s.pk.eta * (s.pk.k + s.pk.ell + 1)) + wordsN s.pk.zbg s.pk.jg +
    wordsN s.qb (s.pk.rho * (2 * (s.pk.k + s.pk.ell) + s.pk.k)) + 1 +
    wordsN s.qb (s.pk.ell * (s.pk.rows + s.pk.rho *
      ((2 * (s.pk.k + s.pk.ell) + s.pk.k - (s.pk.k + s.pk.ell + 1) + s.pk.k - 1) / s.pk.k))))

def sizesN : Sizes where
  minPk := 2 + bodyN s + keyN s
  maxPk := 2 + bodyN s + keyN s + num(digestBytes) * s.pk.ell * s.pk.log_d
  short := 2 + bodyN s + num(digestBytes)
  ek := num(2 + digestBytes) + num(fpBytes) * s.tau
  minReq := ctN s + clientN s
  maxReq := ctN s + clientN s + num(digestBytes) * s.client.ell * s.client.log_d
  resp := num(fpBytes) * s.n_main + if s.mode = params.MODE_PLAIN then 0 else num(digestBytes)

/-- Bounds under which nothing overflows 32 bits. -/
def Tame : Prop :=
  (s.du.val ≤ 64 ∧ s.dv.val ≤ 64 ∧ s.qb.val ≤ 64 ∧ s.zb1.val ≤ 64 ∧ s.zb2.val ≤ 64 ∧ s.pk.zbg.val ≤ 64) ∧
  (s.cts.val ≤ 16 ∧ s.n.val ≤ 16 ∧ s.m.val ≤ 16 ∧ s.deg.val ≤ 1024 ∧ s.tau.val ≤ 2 ∧ s.e.val ≤ 16 ∧
    s.j1.val ≤ 4096 ∧ s.j2.val ≤ 4096 ∧ s.pk.jg.val ≤ 4096 ∧ s.n_main.val ≤ 1024) ∧
  (s.client.k.val ≤ 1024 ∧ s.client.ell.val ≤ 128 ∧ s.client.eta.val ≤ 128 ∧ s.client.mu.val ≤ 64 ∧
    s.client.rows.val ≤ 4096 ∧ s.client.log_d.val ≤ 32) ∧
  1 ≤ s.pk.k.val ∧ s.pk.k.val ≤ 1024 ∧ s.pk.ell.val ≤ 128 ∧ s.pk.eta.val ≤ 128 ∧ s.pk.rho.val ≤ 16 ∧
    s.pk.rows.val ≤ 4096 ∧ s.pk.log_d.val ≤ 32

instance : Decidable (Tame s) := inferInstanceAs (Decidable (_ ∧ _))
end

end Sylvanite.Impl.Api
