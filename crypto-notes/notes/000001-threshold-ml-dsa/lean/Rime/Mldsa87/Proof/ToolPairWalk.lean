import Quantum.Proof.RangeDepthRotStart
import Quantum.Proof.RangeDepthWalkCore
import Rime.Mldsa87.Proof.ToolPairWalkTree
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Pairs
open Classical Common Matrix Finset Quantum.Deep.Looks
open Quantum.Deep.Walk (flat first dist_first chance_eq P_mem)
variable {C Y U A W : Type} [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] [Fintype A] {S : Regs}

namespace Walking
theorem start_empty (a : C → Y → A) (ψ : S.Basis → ℂ) :
    On (fun i : Real S.Basis C Y U A => ∀ x, i.2.1 x = none) (real ∅ (flat (A := A) (C := C) (Y := Y) (U := U) ψ)) := by
  have e : real ∅ (flat (A := A) (C := C) (Y := Y) (U := U) ψ) = iota a *ᵥ first ψ := by
    have := sub_eq_zero.1 (Rot.len_zero (dist_first (U := U) a ψ rotBasic rotStart).le)
    rwa [comp, ← compl_empty] at this
  rw [e]
  intro i hi x
  rw [Count.iota_apply] at hi
  have : lift a i.2.1 i.2.2 = fun _ => none := by
    by_contra n; exact right_ne_zero_of_mul hi (if_neg n)
  exact (Count.lift_none _ _ x).1 (congrFun this x)
theorem start_len {ψ : S.Basis → ℂ} (h : mass ψ = 1) : len (real ∅ (flat (A := A) (C := C) (Y := Y) (U := U) ψ)) = 1 := by
  have c₁ : (0 : ℝ) < Fintype.card (A → U) := by exact_mod_cast Fintype.card_pos
  have c₂ : (0 : ℝ) < Fintype.card (C → Y) := by exact_mod_cast Fintype.card_pos
  have one (w : (C → Y) × (A → U)) : ∑ b, ‖flat (A := A) (C := C) (Y := Y) (U := U) ψ b w‖ ^ 2 =
      1 / (Fintype.card (A → U) * Fintype.card (C → Y)) := by
    simp only [flat, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs, Real.sq_sqrt c₁.le, Real.sq_sqrt c₂.le,
      ← sum_div]
    rw [show ∑ b, ‖ψ b‖ ^ 2 = 1 from h, div_div]
  rw [len_real, sum_congr rfl fun w _ => one w, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Real.sqrt_eq_one]
  push_cast
  field_simp
theorem size_empty {B : Type} [Fintype B] {v : Real B C Y U A → ℂ} (h : On (fun i => ∀ x, i.2.1 x = none) v)
    (K : DB C Y → Prop) (hK : ∀ D, K D → ∃ x u, D x = some u) : Looks.size K v = 0 := by
  have : cut (fun i : Real B C Y U A => K i.2.1) v = 0 := by
    funext i
    unfold cut
    split_ifs with k
    · obtain ⟨x, u, hu⟩ := hK _ k
      by_contra n
      rw [h i n x] at hu; cases hu
    · rfl
  rw [Looks.size, this]; simp [len]
theorem numbers (q d N γ : ℝ) (hq : 0 ≤ q) (hN : 0 ≤ N) (hγ : 0 ≤ γ) :
    (√(N * ((12 * q + 4 * N) * γ)) + 3 * (Real.pi * √(2 * (q + N) * γ)) * √(d * q)) ^ 2 ≤ pair q d N γ := by
  have h1 : √(N * (12 * q + 4 * N)) ≤ 4 * √(q * N) + 2 * N := Real.sqrt_le_iff.2 ⟨by positivity, by
    have := Real.sq_sqrt (mul_nonneg hq hN)
    nlinarith [mul_nonneg hq hN, mul_nonneg (Real.sqrt_nonneg (q * N)) hN]⟩
  have h2 : √2 ≤ (1.42 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h3 : 3 * (Real.pi * √2) ≤ 14 := by nlinarith [Real.pi_lt_d2, Real.pi_pos, Real.sqrt_nonneg 2]
  have e₁ : √(N * ((12 * q + 4 * N) * γ)) = √(N * (12 * q + 4 * N)) * √γ := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  have e₂ : √(2 * (q + N) * γ) = √2 * √(q + N) * √γ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  have e₃ : √((q + N) * d * q) = √(q + N) * √(d * q) := by rw [mul_assoc, Real.sqrt_mul (by positivity)]
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg ((q + N) * d * q))
  have e₄ : √(N * ((12 * q + 4 * N) * γ)) + 3 * (Real.pi * √(2 * (q + N) * γ)) * √(d * q) =
      (√(N * (12 * q + 4 * N)) + 3 * (Real.pi * √2) * √((q + N) * d * q)) * √γ := by rw [e₁, e₂, e₃]; ring
  rw [e₄, mul_pow, Real.sq_sqrt hγ, pair]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) hγ
end Walking
open Quantum.Deep.Pairs.Walking in
theorem core (hC : Calls) (hE : Enters) : Pairs.Core := by
  intro C Y T α _ _ _ mk γ S t enc q d N ψ E hγ hs c h sound
  have empty := start_empty (U := Unit) (fun (_ : C) (_ : Y) => ()) ψ
  have := walk (a := fun (_ : C) (_ : Y) => ()) (E := E) (s₀ := q) (s₁ := N) hγ hs rfl rfl hC hE enc t c 0 ∅ (fun _ => none)
    (flat ψ) (by simp) (by omega) (by simp) (fun i hi => by simp [Few, empty i hi]) (fun _ _ _ _ _ e => by cases e)
    fun _ w _ => sound w.1
  rw [weight, size_empty empty _ fun D ⟨c, _, u, _, _, k, _⟩ => ⟨c, u, k⟩,
    size_empty empty _ fun D ⟨c, _, u, _, _, _, k, _⟩ => ⟨c, u, k⟩,
    size_empty empty _ fun D ⟨c, _, u, _, _, _, _, k, _⟩ => ⟨c, u, k⟩, start_len h, ← chance_eq _ ψ E c h] at this
  have pos : 0 ≤ chance (A := Unit) (fun (_ : C) (_ : Y) => ()) (t.shadow ψ) E := by
    rw [chance_eq _ ψ E c h]; exact (P_mem _ E c _).1
  refine le_trans ?_ (numbers q d N γ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hγ)
  rw [← Real.sq_sqrt pos]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (this.trans_eq ?_) 2
  push_cast
  simp
end Quantum.Deep.Pairs
