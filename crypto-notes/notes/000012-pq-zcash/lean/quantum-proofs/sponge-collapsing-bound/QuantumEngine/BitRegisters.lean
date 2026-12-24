import QuantumEngine.PermutationFirstBound
import QuantumEngine.ClassicalReplay
import QuantumEngine.CollapsingConstants
/-! Bit strings, and programs that add the value to a register. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical
open Matrix
variable {W : Type} [Fintype W] {b : ℕ}
abbrev Bits (b : ℕ) := Fin b → ZMod 2
/-- Any s fixed bits are flat. -/
theorem bits_flat {s : ℕ} (e : Fin s ↪ Fin b) (d : Bits s) :
    ((univ.filter fun y : Bits b => (fun i => y (e i)) = d).card : ℝ) ≤ 1 / 2 ^ s * Fintype.card (Bits b) := by
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  have : ((univ.filter fun y : Bits b => (fun i => y (e i)) = d) ×ˢ (univ : Finset (Bits s))).card ≤ (univ : Finset (Bits b)).card :=
    card_le_card_of_injOn (fun z => z.1 + Function.extend e z.2 0) (by simp) fun z h z' h' k => by
      have a := (mem_filter.1 (mem_product.1 h).1).2.trans (mem_filter.1 (mem_product.1 h').1).2.symm
      have c : z.2 = z'.2 := funext fun i => by simpa [e.injective.extend_apply, congrFun a i] using congrFun k (e i)
      exact Prod.ext (by simpa [c] using k) c
  rw [card_product, card_univ, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  exact_mod_cast this
def sgn (η y : Bits b) : ℝ := if η ⬝ᵥ y = 0 then 1 else -1
theorem sgn_add (η y y' : Bits b) : sgn η (y + y') = sgn η y * sgn η y' := by
  unfold sgn; rw [dotProduct_add]
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases this (η ⬝ᵥ y) with a | a <;> rcases this (η ⬝ᵥ y') with c | c <;> simp [a, c, CharTwo.add_self_eq_zero]
theorem sgn_bal (η : Bits b) : ∑ y, sgn η y = if η = 0 then (Fintype.card (Bits b) : ℝ) else 0 := by
  split_ifs with z
  · simp [sgn, z]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  have := Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) (sgn η)
  simp only [Equiv.coe_addRight, sgn_add, ← sum_mul, show sgn η (Pi.single i 1) = -1 from if_neg (by simpa using hi)] at this
  linarith
def Hd : Matrix (W × Bits b) (W × Bits b) ℂ :=
  Matrix.of fun a a' => if a.1 = a'.1 then (((√(Fintype.card (Bits b)))⁻¹ * sgn a.2 a'.2 : ℝ) : ℂ) else 0
theorem Hd_sq : (Hd * Hd : Matrix (W × Bits b) _ ℂ) = pm fun a => a := by
  ext ⟨w, η⟩ ⟨w', y⟩
  have n : (0 : ℝ) < Fintype.card (Bits b) := by exact_mod_cast Fintype.card_pos
  have c : ∀ a a' : Bits b, sgn a a' = sgn a' a := fun a a' => by unfold sgn; rw [dotProduct_comm]
  have d : ∑ x, (√(Fintype.card (Bits b)))⁻¹ * sgn η x * ((√(Fintype.card (Bits b)))⁻¹ * sgn x y) = if η = y then 1 else 0 := by
    rw [sum_congr rfl fun x _ => by rw [mul_mul_mul_comm, c η, ← sgn_add, c], ← mul_sum, sgn_bal, ← sq, inv_sqrt_sq' n.le, mul_ite,
      inv_mul_cancel₀ n.ne', mul_zero]
    exact if_congr (by simp [funext_iff, CharTwo.add_eq_zero]) rfl rfl
  simp only [Hd, pm, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, if_true, mul_ite, mul_zero, ← Complex.ofReal_mul, ← Complex.ofReal_sum, d, Prod.mk.injEq]
  by_cases a : w = w' <;> by_cases a' : η = y <;> simp [a, a']
theorem pm_one (m : Matrix W W ℂ) : (pm fun a => a) * m = m := by ext; simp [pm, Matrix.mul_apply]
theorem RegisterAdd.mul {m m' : Matrix W W ℂ} (a : UniM m) (c : UniM m') : UniM (m * m') :=
  ⟨by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc mᴴ, a.1, Matrix.one_mul, c.1],
    by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m', c.2, Matrix.one_mul, a.2]⟩
theorem Hd_uni : UniM (Hd : Matrix (W × Bits b) _ ℂ) := by
  have : (Hd : Matrix (W × Bits b) _ ℂ)ᴴ = Hd := by
    ext a a'
    simp only [Hd, conjTranspose_apply, Matrix.of_apply, sgn, dotProduct_comm a.2, eq_comm (a := a.1)]
    by_cases c : a'.1 = a.1
    exacts [by rw [if_pos c]; exact Complex.conj_ofReal _, by rw [if_neg c, star_zero]]
  rw [UniM, this, Hd_sq, and_self]
  ext; simp [pm, Matrix.one_apply]
/-- A program whose call i adds π(ad) or π⁻¹(ad) to the answer register, under a control. -/
structure XRun (W : Type) [Fintype W] (b : ℕ) where
  q : ℕ
  v : ℕ → Matrix (W × Bits b) (W × Bits b) ℂ
  uv : ∀ i, UniM (v i)
  ad : ℕ → W → Bits b
  (inv on : ℕ → W → Bool)
namespace XRun
variable (P : XRun W b)
def mat (σ : Equiv.Perm (Bits b)) : ℕ → Matrix (W × Bits b) (W × Bits b) ℂ
  | 0 => P.v 0
  | i + 1 => P.v (i + 1) * (pm (fun a => (a.1, a.2 + if P.on i a.1 then
      (if P.inv i a.1 then σ.symm (P.ad i a.1) else σ (P.ad i a.1)) else 0)) * mat σ i)
def run : Run (W × Bits b) (Bits b) where
  q := P.q
  v i := (if i < P.q then Hd else pm fun a => a) * (if i = 0 then P.v i else P.v i * Hd)
  uv i := RegisterAdd.mul (by split_ifs; exacts [Hd_uni, pm_uni Function.injective_id]) (by
    split_ifs; exacts [P.uv i, RegisterAdd.mul (P.uv i) Hd_uni])
  ad i a := P.ad i a.1
  inv i a := P.inv i a.1
  ph i a y := sgn a.2 (if P.on i a.1 then y else 0)
  sg i a y := by unfold sgn; split_ifs <;> simp
  bal i a := by
    by_cases c : P.on i a.1 ∧ a.2 ≠ 0
    · exact Or.inr (by simp only [c.1, if_true, sgn_bal, if_neg c.2])
    · exact Or.inl fun y => by by_cases d : P.on i a.1 <;> simp_all [sgn]
theorem run_mat (σ : Equiv.Perm (Bits b)) : P.run.mat σ P.q = P.mat σ P.q := by
  have k : ∀ s : W → Bits b, diagonal (fun a : W × Bits b => (sgn a.2 (s a.1) : ℂ)) * Hd = Hd * pm fun a => (a.1, a.2 + s a.1) :=
    fun s => by
    ext a a'
    rw [diagonal_mul]
    simp only [Hd, pm, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, sgn_add]
    split_ifs with c
    exacts [by rw [c]; push_cast; ring, rfl]
  have : ∀ i ≤ P.q, P.run.mat σ i = (if i < P.q then Hd else pm fun a => a) * P.mat σ i := fun i hi => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Run.mat, ih (by omega), if_pos (show i < P.q from hi), mat, ← Matrix.mul_assoc _ Hd]
      have e : ∀ m m' : Matrix (W × Bits b) (W × Bits b) ℂ, m = Hd * m' → P.run.v (i + 1) * (m * P.mat σ i)
          = (if i + 1 < P.q then Hd else pm fun a => a) * (P.v (i + 1) * (m' * P.mat σ i)) := fun m m' e => by
        simp only [e, run, if_neg (Nat.succ_ne_zero i), Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Hd Hd, Hd_sq, pm_one]
      refine e _ _ ?_
      convert k fun w => if P.on i w then (if P.inv i w then σ.symm (P.ad i w) else σ (P.ad i w)) else 0 using 3
      rfl
  rw [this _ le_rfl, if_neg (lt_irrefl _), pm_one]
end XRun

end QueryEngine.IdealPermModel
