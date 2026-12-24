import Rime.Proof.Lemmas.Hints.Defs
import Rime.Proof.Lemmas.Sampler.SAsmLink

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Asm
open Rime.Lemmas.Sampler

def jj (num den : ℕ) : ℕ := (ladder num den).length
noncomputable def VV (num den : ℕ) : ℝ := (num : ℝ) / den
noncomputable def UU (num den : ℕ) : ℝ := 4 * VV num den - (Asum (ladder num den) 1 : ℝ)
noncomputable def V0 (num den : ℕ) : ℝ := VV num den / 4 ^ jj num den
noncomputable def vv (num den : ℕ) : ℝ := UU num den / TT (ladder num den) ^ 2
def cutN (num den : ℕ) : ℕ := min 255 (Nat.sqrt (144 * num / (4 ^ jj num den * den)))
def k1N (num den : ℕ) : ℕ := Nat.sqrt (100 * num / (4 ^ jj num den * den))
noncomputable def FF (num den : ℕ) (g : ℤ) : ℝ :=
  TT (ladder num den) * Fr (ladder num den) (4 * VV num den) (TT (ladder num den) * g)
noncomputable def pp (num den k : ℕ) : ℝ := (((pList num den (ladder num den)).getD k 0 : ℤ) : ℝ)
noncomputable def SS (num den : ℕ) : ℝ := (((pList num den (ladder num den)).sum : ℤ) : ℝ)
noncomputable def EE (num den k : ℕ) : ℝ := Real.exp (-(TT (ladder num den) * k) ^ 2 / (2 * UU num den))
noncomputable def sk (num den k : ℕ) : ℝ := sR (ladder num den) (4 * VV num den) (TT (ladder num den) * k)
noncomputable def errK (num den k : ℕ) : ℝ :=
  pp num den k - 2 ^ 256 * (if k = 0 then 1 else 2) * (EE num den k * sk num den k)
noncomputable def cc (num den : ℕ) : ℝ := 2 ^ 256 * √(2 * Real.pi * UU num den) / TT (ladder num den)
noncomputable def lamA (num den : ℕ) : ℝ := cc num den / SS num den
noncomputable def eA (num den : ℕ) (g : ℤ) : ℝ :=
  if g.natAbs ≤ k1N num den then wc num den g - lamA num den * FF num den g
  else errK num den g.natAbs / (2 * SS num den)
noncomputable def rA (num den : ℕ) (g : ℤ) : ℝ :=
  if g.natAbs ≤ k1N num den then 0
  else lamA num den * FF num den g + errK num den g.natAbs / (2 * SS num den) - wc num den g

theorem wc_split (num den : ℕ) (g : ℤ) : wc num den g = lamA num den * FF num den g + eA num den g - rA num den g := by
  unfold eA rA; split_ifs <;> ring

end Rime.Lemmas.Sampler.S.Asm
