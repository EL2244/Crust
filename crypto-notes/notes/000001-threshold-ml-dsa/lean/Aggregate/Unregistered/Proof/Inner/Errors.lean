import Aggregate.Inner.Statement.Parameters
import Aggregate.Unregistered.Statement.Inner.Lines
import Aggregate.Unregistered.Statement.Inner.Machine

set_option Elab.async false

open Finset

namespace Aggregate.Iop.Inner.Any

theorem open_empty : [any6, any8, any10].all
    (fun P => decide ((P.toOpen ∅ ∅).Ok (2 ^ 256) (1 / 2 ^ 218))) = true := by decide +kernel

theorem open_ok {P : Pins} (hP : P ∈ [any6, any8, any10]) {ids₀ ids₁ : Finset ℕ}
    (h₀ : ids₀ ⊆ range (2 ^ P.g₀.kappa)) (h₁ : ids₁ ⊆ range (2 ^ P.g₁.kappa)) :
    (P.toOpen ids₀ ids₁).Ok (2 ^ 256) (1 / 2 ^ 218) :=
  ⟨h₀, h₁, (of_decide_eq_true (List.all_eq_true.1 open_empty P hP)).2.2⟩

def machineLines (P : Pins) : Prop :=
  2 ^ 56 ≤ P.width ∧ 4 * 2 ^ P.n * (2 ^ 23 - 1) * (2 ^ 23 + 31) ≤ P.width ∧
    8 * 2 ^ P.n * (2 ^ 23 - 1) ^ 2 ≤ P.width ∧
    2 ^ 23 - 1 + prime 0 * (2 ^ P.kb - 1) + 4 * 2 ^ P.n * (2 ^ 23 - 1) * 2 ^ 13 ≤ P.width ∧
    ((P.width + 2 ^ 23 + 9 + 2 ^ (P.lclear + 1) + 2 ^ (P.lr + 1) : ℕ) : ℚ) /
      ((2 ^ 256 : ℕ) : ℚ) * pass P.gR0 ≤ 1 / 2 ^ 218 ∧
    (2 ^ 22 : ℚ) / ((2 ^ 256 : ℕ) : ℚ) ≤ 1 / 2 ^ 218

instance (P : Pins) : Decidable (machineLines P) := by unfold machineLines; infer_instance

theorem machine_numbers : [any6, any8, any10].all (fun P => decide (machineLines P)) = true := by decide +kernel

theorem machine_ok {K : Type} [Field K] [Algebra (ZMod 2) K] {P : Pins}
    (hP : P ∈ [any6, any8, any10]) (M : Rm K) (hn : M.n = P.n) (hkb : M.KB = P.kb)
    (hg : M.grind = P.gR0) (hlr : M.lr = P.lr) (hlc : M.lclear = P.lclear) (hck : M.lck = 2) :
    M.Lines (2 ^ 256) P.width (1 / 2 ^ 218) := by
  have h : machineLines P := of_decide_eq_true (List.all_eq_true.1 machine_numbers P hP)
  rw [Rm.Lines, hn, hkb, hg, hlr, hlc, hck]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, by norm_num⟩

theorem list_numbers : [any6, any8, any10].all (fun P => decide (
    (P.L₀.choose 2 : ℚ) * (P.g₀.logMsg + P.g₀.kappa + 6 : ℕ) / ((2 ^ 256 : ℕ) : ℚ) ≤ 1 / 2 ^ 218 ∧
    (P.L₁.choose 2 : ℚ) * (P.g₁.logMsg + P.g₁.kappa + 6 : ℕ) / ((2 ^ 256 : ℕ) : ℚ) ≤ 1 / 2 ^ 218 ∧
    0 ≤ Pins.otherOne (2 ^ 256) ∧ P.L₀ * Pins.otherOne (2 ^ 256) ≤ 1 / 2 ^ 218 ∧
    P.L₀ = listBound (2 ^ (P.g₀.logMsg + P.g₀.rate)) (2 ^ P.g₀.logMsg - 1) (P.g₀.agree + 1) ∧
    P.L₁ = listBound (2 ^ (P.g₁.logMsg + P.g₁.rate)) (2 ^ P.g₁.logMsg - 1) (P.g₁.agree + 1))) =
    true := by decide +kernel

end Aggregate.Iop.Inner.Any
