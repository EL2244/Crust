import Rime.Mldsa87.Proof.ToolLookLayerBase
import Rime.Mldsa87.Proof.ToolPairPlan
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Pairs
open Classical Common Matrix Finset Function Quantum.Deep.Looks
variable {n B C Y U A W : Type} [Fintype n] [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A]

namespace Growing
theorem grow_of {T : B → Finset C} {L : Finset C} {m : ℕ} (K : DB C Y → Prop) {g : ℝ}
    (hE : ∀ w : Real B C Y U A → ℂ, On (Few T L m) w → Looks.size K (genR T *ᵥ cut (fun i => ¬ K i.2.1) w) ≤ g * len w)
    (v : Real B C Y U A → ℂ) (t : ℝ) (hv : On (Few T L m) v) :
    Looks.size K (rot (genR T) t *ᵥ v) ≤ Looks.size K v + |t| * g * len v := by
  have hW := few_gen (Y := Y) (U := U) (A := A) T L m
  set J : Matrix (Real B C Y U A) (Real B C Y U A) ℂ := genR T with hJdef
  set P : Matrix (Real B C Y U A) (Real B C Y U A) ℂ := proj K with hP
  have hJ : Jᴴ = -J := Walk.genR_skew T
  have hJ' : (P * J * P)ᴴ = -(P * J * P) := by
    rw [conjTranspose_mul, conjTranspose_mul, hJ, hP, proj_star, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  set c := g * len v
  have d (r : ℝ) : HasDerivAt (fun r => P *ᵥ (rot J r *ᵥ v)) (P *ᵥ (J *ᵥ (rot J r *ᵥ v))) r := by
    have h := Rot.deriv_mulVec (M := fun _ => P) (M' := 0) (fun i j => hasDerivAt_const r (P i j))
      (Rot.deriv_mulVec (Rot.deriv_rot J r) (hasDerivAt_const r v))
    rw [zero_mulVec, zero_add, mulVec_zero, add_zero, ← (Rot.commute_rot (Commute.refl J) r).eq, ← mulVec_mulVec] at h
    exact h
  have bound (r : ℝ) : len ((P * J * P) *ᵥ (P *ᵥ (rot J r *ᵥ v)) - P *ᵥ (J *ᵥ (rot J r *ᵥ v))) ≤ c := by
    set w := rot J r *ᵥ v
    have hw : On (Few T L m) w := on_rot_of hW r hv
    have lw : len w = len v := Rot.len_rot hJ r v
    have e : (P * J * P) *ᵥ (P *ᵥ w) - P *ᵥ (J *ᵥ w) = -(P *ᵥ (J *ᵥ cut (fun i => ¬ K i.2.1) w)) := by
      have c0 : cut (fun i => ¬ K i.2.1) w = w - P *ᵥ w := by
        funext i; rw [hP, proj_vec]; simp only [cut, Pi.sub_apply]; split_ifs <;> simp
      rw [c0, mulVec_mulVec, Matrix.mul_assoc, proj_proj, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_sub]
      abel
    rw [e, Rot.len_neg, hP, proj_vec]
    exact (hE w hw).trans_eq (by rw [lw])
  have f := Rot.flow hJ' d bound t
  have r0 : P *ᵥ (rot J 0 *ᵥ v) = P *ᵥ v := congrArg (P *ᵥ ·) (rot_zero_vec J v)
  rw [r0] at f
  have l1 : len (P *ᵥ (rot J t *ᵥ v)) ≤ len (rot (P * J * P) t *ᵥ (P *ᵥ v)) + |t| * c := by
    have := Rot.len_add (rot (P * J * P) t *ᵥ (P *ᵥ v)) (-(rot (P * J * P) t *ᵥ (P *ᵥ v) - P *ᵥ (rot J t *ᵥ v)))
    rw [Rot.len_neg, neg_sub, add_sub_cancel] at this
    linarith
  rw [Rot.len_rot hJ'] at l1
  unfold Looks.size
  rw [← proj_vec, ← proj_vec]
  have : |t| * c = |t| * g * len v := by rw [mul_assoc]
  linarith
theorem root_nine {e y z p e' y' z' p' w β : ℝ} (he : 0 ≤ e') (hy : 0 ≤ y') (hz : 0 ≤ z') (hp : 0 ≤ p') (hw : 0 ≤ w)
    (hβ : 0 ≤ β) (le : e' ≤ e + w) (ly : y' ≤ y + w) (lz : z' ≤ z + w) (lp : p' ≤ p) :
    √(e' ^ 2 + 2 * y' ^ 2 + 6 * z' ^ 2 + β * p' ^ 2) ≤ √(e ^ 2 + 2 * y ^ 2 + 6 * z ^ 2 + β * p ^ 2) + 3 * w := by
  have q : 0 ≤ β * p ^ 2 := by positivity
  have r2 := Real.sq_sqrt (show 0 ≤ e ^ 2 + 2 * y ^ 2 + 6 * z ^ 2 + β * p ^ 2 by positivity)
  have r0 := Real.sqrt_nonneg (e ^ 2 + 2 * y ^ 2 + 6 * z ^ 2 + β * p ^ 2)
  generalize √(e ^ 2 + 2 * y ^ 2 + 6 * z ^ 2 + β * p ^ 2) = r at r2 r0
  have a1 : e + 2 * y + 6 * z ≤ 3 * r := (abs_le_of_sq_le_sq'
    (by nlinarith [sq_nonneg (e - y), sq_nonneg (e - z), sq_nonneg (y - z), sq_nonneg y, sq_nonneg z]) (by positivity)).2
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have b1 := pow_le_pow_left₀ he le 2
  have b2 := pow_le_pow_left₀ hy ly 2
  have b3 := pow_le_pow_left₀ hz lz 2
  have b4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp lp 2) hβ
  have c1 := mul_le_mul_of_nonneg_right a1 hw
  nlinarith
end Growing
open Quantum.Deep.Pairs.Growing

variable (a : C → Y → A) {T : B → Finset C} {κ : DB C (Y × U) → Matrix B B ℂ}
theorem layer_sizes [Nonempty Y] (hE : Enters) (h : Local T fun _ : Unit => κ) (mk : C → Y → W) {γ : ℝ} (hγ : 0 ≤ γ)
    (hs : Spread mk γ) {L : Finset C} {k m₀ s : ℕ} (hT : ∀ b, #(T b) ≤ k) (hm : m₀ + k + #L ≤ s) (Ψ : Joint B C Y U A)
    (hψ : On (Few (fun _ => ∅) L m₀) (real L Ψ)) :
    On (Few (fun _ => ∅) L (m₀ + k)) (real L (actF a κ Ψ)) ∧ len (real L (actF a κ Ψ)) ≤ len (real L Ψ) ∧
    ∀ K, K = Met mk ∨ K = One mk L ∨ K = Both mk L →
      Looks.size K (real L (actF a κ Ψ)) ≤ Looks.size K (real L Ψ) + Real.pi * √(2 * k * s * γ) * len (real L Ψ) := by
  have hT' (b : B) : #(T b \ L) ≤ k := (card_le_card sdiff_subset).trans (hT b)
  have hJ := Walk.genR_skew (Y := Y) (U := U) (A := A) fun b => T b \ L
  have e := real_act a h Ψ (L := L)
  set ψ := real L Ψ
  have hW := few_gen (Y := Y) (U := U) (A := A) (fun b => T b \ L) L m₀
  have f0 : On (Few (fun b => T b \ L) L m₀) ψ := few_open hψ
  have f1 := on_rot_of hW (Real.pi / 2) f0
  have f1' := few_actR a h f1
  have f2 := on_rot_of hW (-(Real.pi / 2)) f1'
  have g0 : 0 ≤ √(2 * k * s * γ) := Real.sqrt_nonneg _
  have p0 : 0 ≤ Real.pi / 2 := by positivity
  have l1 : len (actR a κ *ᵥ (rot (genR fun b => T b \ L) (Real.pi / 2) *ᵥ ψ)) ≤ len ψ :=
    (len_actR a h _).trans_eq (Rot.len_rot hJ _ _)
  refine ⟨e ▸ few_close hT' f2, by rw [e, Rot.len_rot hJ]; exact l1, fun K hK => ?_⟩
  have enter (w : Real B C Y U A → ℂ) (hw : On (Few (fun b => T b \ L) L m₀) w) :=
    hE B C Y U A W mk γ (fun b => T b \ L) L k m₀ s w hγ hs hT' hm hw K hK
  have u := grow_of K enter ψ (Real.pi / 2) f0
  have v := grow_of K enter _ (-(Real.pi / 2)) f1'
  have w := size_actR a h K (rot (genR fun b => T b \ L) (Real.pi / 2) *ᵥ ψ)
  rw [abs_neg] at v
  rw [abs_of_nonneg p0] at u v
  have := mul_le_mul_of_nonneg_left l1 (mul_nonneg p0 g0)
  rw [e]; nlinarith
theorem weight_layer [Nonempty Y] (hE : Enters) (h : Local T fun _ : Unit => κ) (mk : C → Y → W) {γ β : ℝ} (hγ : 0 ≤ γ)
    (hβ : 0 ≤ β) (hs : Spread mk γ) {L : Finset C} {k m₀ s : ℕ} (hT : ∀ b, #(T b) ≤ k) (hm : m₀ + k + #L ≤ s)
    (Ψ : Joint B C Y U A) (hψ : On (Few (fun _ => ∅) L m₀) (real L Ψ)) :
    On (Few (fun _ => ∅) L (m₀ + k)) (real L (actF a κ Ψ)) ∧ len (real L (actF a κ Ψ)) ≤ len (real L Ψ) ∧
    √(weight mk L β (real L (actF a κ Ψ))) ≤ √(weight mk L β (real L Ψ)) + 3 * (Real.pi * √(2 * k * s * γ) * len (real L Ψ)) := by
  obtain ⟨f, l, g⟩ := layer_sizes a hE h mk hγ hs hT hm Ψ hψ
  refine ⟨f, l, ?_⟩
  unfold weight
  exact root_nine (Rot.len_nonneg _) (Rot.len_nonneg _) (Rot.len_nonneg _) (Rot.len_nonneg _)
    (by have := Rot.len_nonneg (real L Ψ); positivity) hβ (g _ (.inl rfl)) (g _ (.inr (.inl rfl))) (g _ (.inr (.inr rfl))) l
end Quantum.Deep.Pairs
