import Ml87.Quantum.Proof.SquaredPlan
import Common.Prog
import Common.Oracle
import Ml87.Common.Tools.Mean
-- A copy of `Quantum.Proof.SquaredStem` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Shares of values that move, and values as means -/
noncomputable section
namespace Quantum.Telling
open Classical Common Matrix Finset
open scoped ENNReal
variable {Q W α σ : Type} {R : Q → Type} {S : Regs} [Fintype W]

theorem share_nonneg (P : W → Prop) : 0 ≤ share P := by unfold share; positivity
theorem share_mono {P P' : W → Prop} (h : ∀ w, P w → P' w) : share P ≤ share P' := by
  unfold share
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun w hw => by simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact h w hw
theorem share_le_add {P P₁ P₂ : W → Prop} (h : ∀ w, P w → P₁ w ∨ P₂ w) : share P ≤ share P₁ + share P₂ := by
  unfold share
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : #{w | P w} ≤ #{w | P₁ w} + #{w | P₂ w} := (card_le_card fun w hw => by
    simp only [mem_filter, mem_univ, true_and, mem_union] at hw ⊢; exact h w hw).trans (card_union_le _ _)
  exact_mod_cast this
theorem share_none {P : W → Prop} (h : ∀ w, ¬ P w) : share P = 0 := by simp [share, h]

theorem stem_aux {o : Q → Bool} {stem : Q → Q} {g : (x : Q) → R x} {g' : W → (x : Q) → R x} {T : W → Q → Prop} {μ : ℝ}
    (hμ : 0 ≤ μ) (same : ∀ w x, o x → ¬ T w x → g' w x = g x) (whole : ∀ w x, T w (stem x) ↔ T w x)
    (few : ∀ x, share (T · x) ≤ μ) (f : Prog Q R S.V) : ∀ l j, Stems o stem f l j →
    share (fun w => (∀ y ∈ l, ¬ T w y) ∧ readOff (g' w) f ≠ readOff g f) ≤ j * μ := by
  induction f with
  | ret v => intro l j _; rw [share_none fun w h => h.2 rfl]; positivity
  | draw p k _ => intro l j h; exact h.elim
  | ask x k ih =>
    intro l j ⟨hx, h⟩
    by_cases m : stem x ∈ l
    · rw [if_pos m] at h
      refine le_trans (share_mono fun w hw => ?_) (ih (g x) l j (h _))
      have e := same w x hx fun t => hw.1 _ m ((whole w x).2 t)
      exact ⟨hw.1, by simpa only [readOff, e] using hw.2⟩
    · rw [if_neg m] at h
      have i := ih (g x) _ _ (h.2 (g x))
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
      refine le_trans (share_le_add (P₁ := (T · x)) (P₂ := fun w => (∀ y ∈ stem x :: l, ¬ T w y) ∧
        readOff (g' w) (k (g x)) ≠ readOff g (k (g x))) fun w hw => ?_) ?_
      · by_cases t : T w x
        · exact .inl t
        · refine .inr ⟨fun y hy => ?_, by simpa only [readOff, same w x hx t] using hw.2⟩
          rcases List.mem_cons.1 hy with rfl | hy
          exacts [fun u => t ((whole w x).1 u), hw.1 y hy]
      · have := few x
        simp only [Nat.succ_sub_one] at i
        push_cast; linarith
theorem stemShare : StemShare := fun _ _ _ _ _ _ _ _ j _ _ _ _ f hf hμ same whole few =>
  le_trans (share_mono fun _ hw => ⟨nofun, hw⟩) (stem_aux hμ same whole few f [] j hf)

theorem tsum_pure {β : Type} (a : β) (F : β → ℝ≥0∞) : ∑' r, (PMF.pure a : PMF β) r * F r = F a := by
  rw [tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]; simp
theorem tsum_bind {β γ : Type} (p : PMF β) (f : β → PMF γ) (F : γ → ℝ≥0∞) :
    ∑' a, p.bind f a * F a = ∑' b, p b * ∑' a, f b a * F a := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem valued : Valued := by
  refine ⟨fun Q α σ R H g p s => ?_, fun Q σ R S o stem l j H f s keep hf => ?_, fun Q α σ R h p s E => ?_⟩
  · unfold Quantum.mean
    induction p generalizing s with
    | ret a => simp only [lawWith, tsum_pure]; rfl
    | draw q k ih => simp only [lawWith, tsum_bind, ← ih]; rfl
    | ask x k ih => simp only [lawWith, tsum_bind, ← ih]; rfl
  · induction f generalizing l j with
    | ret v => rfl
    | draw p k _ => exact hf.elim
    | ask x k ih =>
      obtain ⟨hx, h⟩ := hf
      simp only [lawWith, PMF.pure_bind, readOff, keep x s hx]
      split at h
      exacts [ih _ _ _ (h _), ih _ _ _ (h.2 _)]
  · unfold Quantum.mean
    rw [← ENNReal.tsum_add, ← (lawWith h p s).tsum_coe]
    exact tsum_congr fun a => by by_cases e : E a <;> simp [ind, e]
end Quantum.Telling
