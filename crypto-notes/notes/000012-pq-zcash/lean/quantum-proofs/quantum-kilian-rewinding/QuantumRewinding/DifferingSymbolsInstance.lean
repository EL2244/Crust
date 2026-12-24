import QuantumRewinding.DifferingSymbols
import QuantumRewinding.OracleCells
/-! An instance of the hypotheses of the differing-symbols lemma with w = 1. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

def perm (σ : Fin 3 → Fin 3) : Reg (Fin 3) ℂ →ₗ[ℂ] Reg (Fin 3) ℂ := col fun i => cmp (σ i)
theorem perm_ap (σ : Fin 3 → Fin 3) (x : Reg (Fin 3) ℂ) (i : Fin 3) : perm σ x i = x (σ i) := rfl
theorem uni_of {U : E →ₗ[ℂ] E} (h : ∀ x, ‖U x‖ ^ 2 = ‖x‖ ^ 2) : Uni U :=
  have l : U† * U = 1 := gram_eq Proj.one h
  ⟨l, mul_eq_one_comm.1 l⟩
/-- States: 0 = box empty, 1 = box filled with the opened symbol, 2 = box filled and another symbol opened. -/
def toyCirc : Circ (Reg (Fin 3) ℂ) Unit Unit Bool where
  T := 1
  U _ := perm ![0, 2, 1]
  St _ := perm ![1, 0, 2]
  φ0 := WithLp.toLp 2 ![1, 0, 0]
  J _ := univ
  Pi _ _ := pj fun i => i ≠ 2
  Fil _ := pj fun i => i ≠ 0
  Mk _ := pj fun i => i = 1
  Z _ := pj fun i => i = 2
  N _ _ := 1
  box _ := false
  Sym _ _ a := pj fun i => decide (i = 2) = a
theorem toyCirc_hyp : toyCirc.Hyp where
  uU _ := uni_of fun x => by simp [toyCirc, reg_norm, Fin.sum_univ_three, perm_ap]; ring
  uS _ := uni_of fun x => by simp [toyCirc, reg_norm, Fin.sum_univ_three, perm_ap]; ring
  unit := (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simp [toyCirc, reg_norm, Fin.sum_univ_three])
  ne _ := ⟨⟨0, Nat.one_pos⟩, mem_univ _⟩
  orth _ := ⟨fun _ => pj_proj _, fun _ _ ne => absurd rfl ne⟩
  off _ _ a := absurd (mem_univ _) a
  comm _ _ := by ext x i; fin_cases i <;> simp [toyCirc, perm_ap, pj_ap]
  fil _ := pj_proj _
  filU _ _ := by ext x i; fin_cases i <;> simp [toyCirc, perm_ap, pj_ap]
  filS _ _ := by ext x i; fin_cases i <;> simp [toyCirc, Circ.S', perm_ap, pj_ap]
  empty _ := by ext i; fin_cases i <;> simp [toyCirc, pj_ap]
  pmk _ := pj_proj _
  mark _ _ := by ext x i; fin_cases i <;> simp [toyCirc, perm_ap, pj_ap]
  Zorth := ⟨fun _ => pj_proj _, fun _ _ ne => absurd rfl ne⟩
  Zfil _ := pj_mul_of (by decide)
  North _ := ⟨fun _ => Proj.one, fun _ _ ne => absurd rfl ne⟩
  Nsum _ := by simp [toyCirc]
  NZ _ _ := Commute.one_left _
  NM _ _ := Commute.one_left _
  NU _ _ _ _ := Commute.one_left _
  sym _ _ := pj_orth fun _ _ _ a b => a.symm.trans b
  same _ _ := by ext x i; fin_cases i <;> simp [toyCirc, pj_ap]
  other _ _ := by ext x i; fin_cases i <;> simp [toyCirc, pj_ap]
  valid _ _ := by ext x i; fin_cases i <;> simp [toyCirc, pj_ap]
theorem toyCirc_w : ∑ p, ‖toyCirc.Z p (toyCirc.Φ toyCirc.T)‖ ^ 2 = 1 := by
  simp [toyCirc, Circ.Φ, reg_norm, Fin.sum_univ_three, perm_ap, pj_ap]

end QuantumRewinding
