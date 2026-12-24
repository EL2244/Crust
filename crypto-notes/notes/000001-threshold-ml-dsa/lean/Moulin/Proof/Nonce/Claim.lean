import Moulin.Model.Nonce
import Moulin.Model.Renyi.Conclusion

open Finset
open scoped ENNReal

namespace Moulin.Proof.Nonce
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

def s0q : ℚ := 604462909807314587410781 / 2 ^ 79
def sigq : ℚ := 151115727451828646958907 / 2 ^ 77
def epsq : ℚ := 44477 / 2 ^ 215

def TheoremG : Prop :=
  ∀ (ι J Act : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable Act]
    (Y : Layout ι J) (U : Matrix ι ι ℝ) (A : Acts Y Act) (bb Smax cap ρ0 : ℝ),
    Fintype.card ι = 11264 → Flat U → Fintype.card J ≤ 4 →
    0 < bb → bb ^ 2 * (161 / 160) ≤ 99 / 25000 →
    8999995 / 1000000 * bb ≤ Smax → 167996 / 10000 * bb ≤ cap → 0 ≤ ρ0 → ρ0 ≤ 1 / 2 ^ 41 →
    Gate rho bb Smax cap (369 / 500) (989 / 1000) ρ0 A →
    ConclM (srcG law rho U) rho A 512 s0q sigq epsq

noncomputable def mixer : Matrix (Fin 11264) (Fin 11264) ℝ :=
  (√(11264 : ℝ))⁻¹ • Hd.map (Int.cast : ℤ → ℝ)

def tries : Layout (Fin 11264) (Fin 4) where
  I j := univ.filter fun g => g.val / 2816 = j.val
  disj j j' h := by
    rw [Finset.disjoint_filter]
    intro g _ e e'
    exact h (Fin.ext (e.symm.trans e'))
  rep j := ⟨2816 * j.val, by omega⟩
  rep_mem j := by simp

def alpha : ℝ := 472433829120

def Nonce : Prop := ∀ (ε : Fin 11264 → Bool) (ω : Fin 11264 → Om) (g : Fin 11264),
  (srcG law rho mixer).x (ε, ω) g = rho / √alpha * (sgn ε g * ∑ h, (Hd g h : ℝ) * tv (ω h))

def Sized (Q : ℕ) (k e : ℝ) : Prop := ∀ nb M : ℕ, M ≤ Q →
  ENNReal.ofReal ((s0q : ℝ) ^ min nb M * (sigq : ℝ) ^ M) ^ (1 / ((512 : ℕ) : ℝ)) ≤ ENNReal.ofReal k ∧
    ((min nb M : ℕ) : ℝ≥0∞) * ENNReal.ofReal (epsq : ℝ) ≤ ENNReal.ofReal e

def Numbers : Prop :=
  (1 ≤ s0q ∧ s0q ≤ 1 + 1 / 2 ^ 63) ∧ (1 ≤ sigq ∧ sigq ≤ 1 + 1 / 2 ^ 60) ∧ (0 ≤ epsq ∧ epsq ≤ 1 / 2 ^ 199) ∧
    Sized (2 ^ 60) (10021 / 10000) (1 / 2 ^ 139) ∧ Sized (2 ^ 64) (1034 / 1000) (1 / 2 ^ 135)

end Moulin.Proof.Nonce
