import Graupel.Keygen.Whole.Proof.Laws.Hints
import Graupel.Keygen.Whole.Proof.Laws.TieErrors
/-! # Key generation: the tie is drawn first, and Γ splits into the ideal rounding and a public move -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Lattice Matrix
open scoped ENNReal
namespace Tie

/-! ## Widths -/
theorem le_width (i k : ℕ) : 13.2 * k ≤ width i [k] := by
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Real.abs_le_sqrt ?_)) (by norm_num)
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  exact le_add_of_nonneg_left (List.sum_nonneg fun a ha => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; positivity)
theorem le_gammaWidth : 4.189 ≤ gammaWidth := by
  have := le_width 19 (650 * 2 ^ 43)
  rw [gammaWidth, le_div_iff₀ (by positivity)]
  exact le_trans (by norm_num) this
theorem le_tieWidth : 2 ^ 16 * 90600 ≤ tieWidth := (le_abs_self _).trans (Real.abs_le_sqrt (by norm_num))
theorem sums_ne : √(wide ^ 2 - 2 ^ 68) ≠ 0 := by
  have h : (2 : ℝ) ^ 35 ≤ wide := le_trans (by norm_num) (le_width 12 5018819977)
  exact (Real.sqrt_pos.2 (by nlinarith)).ne'
theorem below {P : Public} (h : Stretch P.bits 128 38) :
    Lattice.Below (precision (fun _ => gammaWidth) (fun _ => tieWidth) ((2 ^ 24 : ℝ) • P.columns 128)) fun _ => 3.82 := fun v => by
  have h1 := le_gammaWidth
  have h2 := le_tieWidth
  have h3 : ∑ r, (P.columns 128 *ᵥ v) r ^ 2 ≤ 38 ^ 2 * ∑ j, v j ^ 2 := h v
  have h4 : 0 ≤ ∑ j, v j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [Hint.form_precision, form_diagP, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← sum_div, ← mul_sum]
  generalize ∑ r, (P.columns 128 *ᵥ v) r ^ 2 = a at h3 ⊢
  generalize ∑ j, v j ^ 2 = b at h3 h4 ⊢
  calc _ ≤ b / 4.189 ^ 2 + (2 ^ 24) ^ 2 * (38 ^ 2 * b) / (2 ^ 16 * 90600) ^ 2 := by gcongr
    _ = b * (1 / 4.189 ^ 2 + (2 ^ 24) ^ 2 * 38 ^ 2 / (2 ^ 16 * 90600) ^ 2) := by ring
    _ ≤ b * (1 / 3.82 ^ 2) := mul_le_mul_of_nonneg_left (by norm_num) h4
    _ = _ := by ring
theorem losses : ENNReal.ofReal (loss (fun _ : Fin 128 => gammaWidth) * loss (fun _ : Fin 512 => tieWidth) *
    loss fun _ : Fin 128 => 3.82) * .ofReal (loss (fun _ : Fin 128 => 1.7) * loss fun _ : Fin 128 => 3) ≤
      .ofReal (Real.exp (2 ^ (-70 : ℝ))) := by
  have two {n : ℕ} {w : ℝ} (h : 2 ≤ w) := loss_le (w := fun _ : Fin n => w) one_le_two (fun _ => h) delta_two (by norm_num)
  have a1 := two (n := 128) (le_trans (by norm_num) le_gammaWidth)
  have a2 := two (n := 512) (le_trans (by norm_num) le_tieWidth)
  have a3 := two (n := 128) (w := 3.82) (by norm_num)
  have a4 := loss_le (w := fun _ : Fin 128 => 1.7) (by norm_num) (fun _ => le_rfl)
    (delta_le (s := 1.7) 81 (by norm_num) (by norm_num)) (by norm_num)
  have a5 := two (n := 128) (w := 3) (by norm_num)
  have up {a b c d : ℝ} (h : a ≤ Real.exp c) (h' : b ≤ Real.exp d) : ENNReal.ofReal a * .ofReal b ≤ .ofReal (Real.exp (c + d)) := by
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; gcongr
  have times {a b c d : ℝ} (h : a ≤ Real.exp c) (h' : b ≤ Real.exp d) (hb : 0 < b) : a * b ≤ Real.exp (c + d) := by
    rw [Real.exp_add]; gcongr
  refine (up (times (times a1 a2 (loss_pos fun _ => le_trans (by norm_num) le_tieWidth)) a3 (loss_pos fun _ => by norm_num))
    (times a4 a5 (loss_pos fun _ => by norm_num))).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  rw [Real.rpow_neg two_pos.le, show (70 : ℝ) = (70 : ℕ) by norm_num, Real.rpow_natCast]
  simp only [Fintype.card_fin]
  norm_num

/-! ## The step on Γ and the tie's mask -/
theorem lift {α : Type} (p : PMF α) {f g : α → ℝ≥0∞} {k ε : ℝ≥0∞} (h : ∀ a, f a ≤ k * (g a + ε)) :
    mean p f ≤ k * (mean p g + ε) := by
  rw [← mean_add_const, ← mean_mul]; exact mean_mono p fun a _ => h a
theorem step (hH : Hints) (hS : Splits) {B : Matrix (Fin 512) (Fin 128) ℝ}
    (hB : Lattice.Below (precision (fun _ => gammaWidth) (fun _ => tieWidth) B) fun _ => 3.82) (c d : Fin 128 → ℝ)
    {G : Gamma → (Fin 512 → ℤ) → ℝ≥0∞} (hG : ∀ Γ τ, G Γ τ ≤ 1) :
    mean (indep fun k => gauss gammaWidth (c k + d k)) (fun Γ =>
      mean (indep fun r => gauss tieWidth ((B *ᵥ fun k => Γ k - c k) r)) (G Γ)) ≤ .ofReal (Real.exp (2 ^ (-70 : ℝ))) *
    (mean (hinted (fun _ => gammaWidth) (fun _ => tieWidth) B (B *ᵥ d)) (fun t =>
      mean (rest (precision (fun _ => gammaWidth) (fun _ => tieWidth) B) (fun _ => 2) 0) fun t' =>
      mean (each 128 fun k => given (gauss 2 (c k + (d k + t.2 k - round (d k + t.2 k))))
        fun z => |z - (c k + (d k + t.2 k - round (d k + t.2 k)))| ≤ 28) fun Γ =>
      if ∑ k, (Γ k - (c k + (d k + t.2 k - round (d k + t.2 k)))) ^ 2 ≤ 300 ^ 2 then
        G (Γ + fun k => round (d k + t.2 k) + t' k) t.1 else 0) + .ofReal (2 ^ (-133.3 : ℝ))) := by
  obtain ⟨hQ, h⟩ := hH _ _ (fun _ => gammaWidth) (fun _ => 3.82) (fun k => c k + d k) (fun _ => tieWidth) (B *ᵥ d) B
    (fun _ => le_trans (by norm_num) le_gammaWidth) (fun _ => le_trans (by norm_num) le_tieWidth) (fun _ => by norm_num) hB
  have first := h.mean_le fun y => G y.1 y.2
  have e (z : Gamma) (r) : (B *ᵥ fun k => z k - (c k + d k)) r + (B *ᵥ d) r = (B *ᵥ fun k => z k - c k) r := by
    rw [← Pi.add_apply, ← mulVec_add]
    exact congrFun (congrArg _ (funext fun k => by rw [Pi.add_apply]; ring)) r
  simp only [mean_bind', mean_pure', e] at first
  refine first.trans (le_trans ?_ (mul_le_mul_left losses _))
  rw [mul_assoc (ENNReal.ofReal _)]
  refine mul_le_mul_right (lift _ fun t => ?_) _
  have second := (hS _ _ (fun _ => 3.82) (fun _ => 2) (fun _ => 1.7) (fun _ => 3) ((fun k => c k + d k) + t.2) 0
    ⟨hQ, hB, fun _ => by norm_num⟩ fun _ => by norm_num).mean_le fun z => G z t.1
  simp only [add_zero, conv, mean_bind', mean_pure'] at second
  refine second.trans (mul_le_mul_right ?_ _)
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun t' _ => le_of_eq_of_le ?_ (cut _ fun _ => hG ..)
  have whole (k) : ((fun k => c k + d k) + t.2) k = c k + (d k + t.2 k - round (d k + t.2 k)) + round (d k + t.2 k) := by
    rw [Pi.add_apply]; ring
  simp only [whole]
  rw [shift (fun _ => two_ne_zero), mean_map]
  simp only [add_assoc]
  rfl

/-! ## The order of the draws -/
section
variable {A B C D E T N Z W H R : Type}
theorem order (pA : PMF A) (pB : PMF B) (pC : B → PMF C) (pD : PMF D) (pE : D → PMF E) (pT : A → PMF T) (pN : PMF N) (pZ : PMF Z)
    (f : A → B → C → D → E → T → N → Z → ℝ≥0∞) :
    mean pA (fun a => mean pB fun b => mean (pC b) fun c => mean pD fun d => mean (pE d) fun e => mean (pT a) fun t =>
      mean pN fun n => mean pZ fun z => f a b c d e t n z) =
    mean pB fun b => mean (pC b) fun c => mean pD fun d => mean pA fun a => mean (pT a) fun t => mean pZ fun z =>
      mean pN fun n => mean (pE d) fun e => f a b c d e t n z := by
  simp only [mean_comm pA pB, mean_comm pA (pC _), mean_comm pA pD, mean_comm (pE _) (pT _), mean_comm pN pZ,
    mean_comm (pE _) pZ, mean_comm (pE _) pN]
theorem order' (pR : PMF R) (pT : PMF T) (pB : PMF B) (pZ : PMF Z) (pN : PMF N) (pA : T → PMF A) (pW : PMF W) (pE : PMF E)
    (pH : PMF H) (S : T → A → Prop) [∀ t a, Decidable (S t a)] (f : R → T → B → Z → N → A → W → E → H → ℝ≥0∞) :
    mean pR (fun r => mean pT fun t => mean pB fun b => mean pZ fun z => mean pN fun n => mean (pA t) fun a => mean pW fun w =>
      mean pE fun e => mean pH fun h => if S t a then f r t b z n a w e h else 0) =
    mean pT fun t => mean pB fun b => mean (pA t) fun a => if S t a then mean pZ fun z => mean pN fun n => mean pR fun r =>
      mean pH fun h => mean pW fun w => mean pE fun e => f r t b z n a w e h else 0 := by
  simp only [mean_comm pR pT, mean_comm pR pB, mean_comm pR pZ, mean_comm pR pN, mean_comm pR (pA _), mean_comm pN (pA _),
    mean_comm pZ (pA _), mean_comm pE pH, mean_comm pW pH]
  refine congrArg _ (funext fun t => congrArg _ (funext fun b => congrArg _ (funext fun a => ?_)))
  split <;> simp only [mean_const]
end
end Tie

open Tie in
theorem onTie (hH : Hints) (hS : Splits) : OnTie := by
  intro P x φ hN hφ
  have sums := shift (fun _ : Digit => sums_ne) (fun _ => 0) (sumAt P)
  simp only [zero_add] at sums
  simp only [staged, roundedAt, maskedThird, ideal, prepare, mean_bind', mean_pure', mean_bind, mean_map, ↓reduceIte,
    Ideal.Close, Ideal.tuple, gaussVec, Pi.zero_apply, sums]
  refine lift _ fun o => lift _ fun coin => ?_
  rw [order]
  refine lift _ fun y => lift _ fun m => lift _ fun e => ?_
  rw [order']
  refine (Tie.step hH hS (below hN.2) (bar x) (offset o coin) fun Γ τ =>
    mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => hφ _).trans_eq ?_
  simp only [errors, Pi.add_apply, add_assoc (y.1 _)]
  rfl
end Graupel.Keygen.Whole
