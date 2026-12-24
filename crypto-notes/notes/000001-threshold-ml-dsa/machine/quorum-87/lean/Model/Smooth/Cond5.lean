import Model.Smooth.Num5
import Model.Smooth.Kernel
import Model.Smooth.Budget
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo tsum th G eps rho exp kap
set_option exponentiation.threshold 60000

open Sig.Real (ofRat)

open Classical in
noncomputable def badShare (t₁ t₂ e : ℝ) : ℝ :=
  Noise.avgVec 𝐪ₙ 14336 (fun v => (iv (¬ Smooth 3840 2048 (tv t₁ t₂) (phi (matOf v)) e) : ℝ))

namespace C5

theorem avgVec_add {N : Nat} : ∀ (m : Nat) (F H : (Nat → Nat) → ℝ),
    Noise.avgVec N m (fun U => F U + H U) = Noise.avgVec N m F + Noise.avgVec N m H := by
  intro m
  induction m with
  | zero => intro F H; rfl
  | succ m ih =>
    intro F H
    show Noise.avg N (fun u => Noise.avgVec N m (fun U => F (Noise.vcons u U) + H (Noise.vcons u U))) = Noise.avg N _ + Noise.avg N _
    rw [← Noise.avg_add]; exact Noise.avg_congr (fun u _ => ih _ _)

theorem tv_pos {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h2 : 0 < t₂) (i : Nat) : 0 < tv t₁ t₂ i := by
  unfold tv; split <;> assumption

theorem sq_pos {σ : Nat} (h : 1000 ≤ σ) : (0 : ℝ) < ((σ * σ : Nat) : ℝ) := Noise.cast_pos (Nat.mul_pos (by omega) (by omega))

theorem eps_quarter {σ : Nat} (h : 1000 ≤ σ) : eps (((σ * σ : Nat) : ℝ) / 4) * ((2 ^ (27 * 2000) : Nat) : ℝ) ≤ 1 := by
  apply eps_le_pow 2000 (by omega)
  have := Noise.cast_le (K := ℝ) (show 2000 * 4 ≤ σ * σ from Nat.le_trans (by omega) (Nat.mul_le_mul h h))
  rw [Noise.cast_mul, Noise.cast_lit 4] at this
  grind

open Classical in
theorem share_nonneg (t₁ t₂ e : ℝ) : 0 ≤ badShare t₁ t₂ e :=
  Noise.avgVec_nonneg _ (by decide) (fun _ _ => Noise.iv_nonneg _)

end C5

open Classical in
theorem share_of_mean {σ₁ σ₂ X : Nat} (h : MeanLe σ₁ σ₂ X) (hσ₁ : 1000 ≤ σ₁) (hσ₂ : 1000 ≤ σ₂) (hX : X ≤ 50000)
    (Y : Nat) (hY : Y < X) :
    badShare ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) (((2 ^ Y : Nat) : ℝ)⁻¹) * ((2 ^ (X - Y - 1) : Nat) : ℝ) ≤ 1 := by
  have ht : ∀ i, i < 3840 → 0 < tv ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) i :=
    fun i _ => C5.tv_pos (C5.sq_pos hσ₁) (C5.sq_pos hσ₂) i
  have hN : 32 * 3840 * 2 ^ X ≤ 2 ^ (27 * 2000) := by
    have a : 2 ^ (17 + X) ≤ 2 ^ (27 * 2000) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add] at a
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) a
  have hA : 2 ^ X = 2 * (2 ^ Y * 2 ^ (X - Y - 1)) := by
    rw [← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  have e1 := C5.eps_quarter hσ₁
  have e2 := C5.eps_quarter hσ₂
  have n0 : (0 : ℝ) < ((2 ^ (27 * 2000) : Nat) : ℝ) := Noise.cast_pos (Nat.two_pow_pos _)
  have hN' := Noise.cast_le (K := ℝ) hN
  have hA' := congrArg (fun n : Nat => (n : ℝ)) hA
  simp only [Noise.cast_mul] at hN' hA'
  rw [Noise.cast_lit 32] at hN'
  rw [Noise.cast_lit 2] at hA'
  have b1 : (1 : ℝ) ≤ ((2 ^ Y : Nat) : ℝ) := by
    have := Noise.cast_le (K := ℝ) (Nat.two_pow_pos Y); rwa [Noise.cast_one] at this
  have c1 : (1 : ℝ) ≤ ((2 ^ (X - Y - 1) : Nat) : ℝ) := by
    have := Noise.cast_le (K := ℝ) (Nat.two_pow_pos (X - Y - 1)); rwa [Noise.cast_one] at this
  have d0 : (0 : ℝ) ≤ ((3840 : Nat) : ℝ) := Noise.cast_nonneg _
  have s0 := C5.share_nonneg ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) (((2 ^ Y : Nat) : ℝ)⁻¹)
  unfold MeanLe at h
  unfold badShare at *
  generalize ((2 ^ (27 * 2000) : Nat) : ℝ) = N at *
  generalize ((2 ^ X : Nat) : ℝ) = A at *
  generalize ((2 ^ Y : Nat) : ℝ) = B at *
  generalize ((2 ^ (X - Y - 1) : Nat) : ℝ) = C at *
  have ni := Field.mul_inv_cancel (a := N) (by grind)
  have np := Noise.inv_pos' n0
  have bi := Field.mul_inv_cancel (a := B) (by grind)
  have bp := Noise.inv_pos' (a := B) (by grind)
  have hη : ∀ i, i < 3840 → eps (tv ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) i / 4) ≤ N⁻¹ := fun i _ => by
    apply Noise.le_of_mul_le n0
    unfold tv; split <;> grind
  have x0 := Noise.mul_nonneg' d0 (Std.le_of_lt np)
  have xA : 32 * (((3840 : Nat) : ℝ) * N⁻¹ * A) ≤ 1 := by
    have := Noise.mul_le_right (Std.le_of_lt np) hN'; grind
  have bc := Noise.mul_le_mul4 (a := 1) (c := 1) (by grind) b1 (by grind) c1
  have xa := Noise.mul_le_left x0 (show 1 ≤ A by grind)
  have EA : B⁻¹ * A = 2 * C := by grind
  have E1 : B⁻¹ ≤ 1 := by have := Noise.mul_le_right (Std.le_of_lt bp) b1; grind
  have A0 : 0 < A := by grind
  have ge := fun v => kap_ge (phi_hom (matOf v)) ht hη (by grind)
  have sm := fun v => smooth_of_kap (e := B⁻¹ - 16 * (((3840 : Nat) : ℝ) * N⁻¹)) (phi_hom (matOf v)) ht hη (by grind)
    (by apply Noise.le_of_mul_le A0; grind) (by grind)
  generalize ((3840 : Nat) : ℝ) * N⁻¹ = x at *
  rw [show B⁻¹ - 16 * x + 16 * x = B⁻¹ by grind] at sm
  have mk := Noise.avgVec_le (N := 𝐪ₙ) 14336
    (F := fun v => (iv (¬ Smooth 3840 2048 (tv ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phi (matOf v)) B⁻¹) : ℝ)
      * (B⁻¹ - 12 * x))
    (G := fun v => kap 3840 2048 (tv ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phi (matOf v)) + (4 * x - 1))
    (fun v _ => by
      have g := ge v
      unfold iv; split
      · next hb =>
        have : ¬ kap 3840 2048 (tv ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phi (matOf v)) ≤ 1 + (B⁻¹ - 16 * x) :=
          fun hk => hb (sm v hk)
        grind
      · grind)
  rw [Noise.avgVec_mul_right, C5.avgVec_add, Noise.avgVec_const (by decide)] at mk
  generalize Noise.avgVec 𝐪ₙ 14336
    (fun v => kap 3840 2048 (tv ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phi (matOf v))) = μ at *
  generalize Noise.avgVec (K := ℝ) 𝐪ₙ 14336 _ = s at *
  have k1 := Noise.mul_le_right (Std.le_of_lt A0) mk
  have k2 := Noise.mul_le_left s0 (show 13 * C ≤ 8 * ((B⁻¹ - 12 * x) * A) by grind)
  grind

end Sm
