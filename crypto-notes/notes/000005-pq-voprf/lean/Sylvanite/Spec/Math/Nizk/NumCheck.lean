import Sylvanite.Spec.Lemmas.Math.Nizk.Inst
/-! Integer side conditions on the parameters, and the well-formedness of tail B that they give. -/
open ENNReal
namespace Sylvanite.Nizk

/-- Conditions shared by both tails: field, points, degree test and query round at threshold `a`
with errors at most `2^-lam`, and leaf entropy of at least `digestBits`. -/
structure NumCore (q bits logN ψ k m l η g a lam : ℕ) : Prop where
  q_ne : q ≠ 2
  q_le : q ≤ 2 ^ bits
  le_q : 2 ^ bits ≤ 2 * q
  bits_le : bits ≤ 64
  g_le : g ≤ 64
  logN_le : logN ≤ 64
  root : (ψ ^ 2 ^ logN + 1) % q = 0
  l_pos : 0 < l
  deg : 2 ^ lam * (2 ^ logN).fast_choose (k + l + 2) ≤ max 1 (a.fast_choose (k + l + 1)) * q ^ η
  query : 2 ^ lam * a.fast_choose l ≤ 2 ^ g * (2 ^ logN).fast_choose l
  hidden : 2 ^ num(digestBits) ≤ q ^ m
  fresh : 2 ^ num(digestBits) ≤ q ^ η

theorem zmod_root {q ψ n : ℕ} (h : (ψ ^ n + 1) % q = 0) : (ψ : ZMod q) ^ n = -1 := by
  have := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero h)
  push_cast at this
  exact eq_neg_of_add_eq_zero_left this

/-- Conditions for tail A. The zero-knowledge error of the oracle proof is at most `2^-zk`. -/
structure NumA (q bits logN ψ k m l η g a lam e μ zk : ℕ) : Prop
    extends NumCore q bits logN ψ k m l η g a lam where
  mu_pos : 1 ≤ μ
  cube : m + 2 * μ ≤ 2 ^ μ
  cols : 2 * μ ≤ k
  thr : k + l ≤ a
  ext : 2 ^ lam * 2 ≤ q ^ e
  rank : 2 ^ (zk + 1) * (4 * μ) ≤ q ^ e
  fail : 2 ^ (zk + 1) * (μ * e) ≤ 2 ^ 256

/-- Conditions for tail B, with `k = 2^logk`. -/
structure NumB (q bits logN ψ k m l η g a lam logk ψk ρ nb dq : ℕ) : Prop
    extends NumCore q bits logN ψ k m l η g a lam where
  k_eq : k = 2 ^ logk
  logk_lt : logk < logN
  rootk : (ψk ^ 2 ^ logk + 1) % q = 0
  dq_eq : dq = 2 * (k + l) + (k - 1)
  nb_eq : nb = (dq - (k + l) + k - 1) / k
  thr : dq ≤ a
  batch : 2 ^ lam ≤ q ^ ρ

variable {q bits logN ψ k m l η g a lam : ℕ} [Fact q.Prime] {St : Type} {B nz : ℕ}

namespace NumB
variable {logk ψk ρ nb dq nc : ℕ} {Grp : Type}
  (h : NumB q bits logN ψ k m l η g a lam logk ψk ρ nb dq)
include h

theorem wf (front : Front (ZMod q) St (Raw B) m k nz) (quad : Quad (ZMod q) St (Fin nc) Grp m k)
    (hB : 256 * (η * (m + ρ * nb + ρ) + ρ * (nz + nc) + l) + 1 ≤ 17 * B) :
    (TailB.ofStreams B bits logN l η ρ nb dq g (nttPoint logN (ψ : ZMod q))
      (fun c : Fin k => nttPoint logk (ψk : ZMod q) c) front quad).Wf g :=
  TailB.ofStreams_wf front quad h.q_ne h.q_le h.bits_le h.g_le h.logN_le (zmod_root h.root)
    (zmod_root h.rootk) h.k_eq h.logk_lt h.dq_eq h.nb_eq (by omega) (by omega) (by omega)

end NumB

end Sylvanite.Nizk
