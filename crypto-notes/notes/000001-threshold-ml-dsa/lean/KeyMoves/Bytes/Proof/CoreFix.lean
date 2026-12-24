import KeyMoves.Bytes.Proof.CoreEarly
import KeyMoves.Proof.Draws

/-! # The draws of the network can be fixed, and equal public keys are rare -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links (eachOf mean_eachOf_update)

section
variable {Q Q' S S' α : Type} {R : Q → Type} {R' : Q' → Type} {A A' : Prog Q R α}
theorem Sub.weighs (h : Sub A' A) {w : Q → ℕ} {n} (hA : Weighs w A n) : Weighs w A' n := by
  induction h generalizing n with
  | ret => trivial
  | draw b _ ih => exact ih (hA b)
  | ask _ ih => exact ⟨hA.1, fun r => ih r (hA.2 r)⟩
theorem Sub.calls (h : Sub A' A) {o : Q → Bool} {n} (hA : A.Calls o n) : A'.Calls o n := by
  induction h generalizing n with
  | ret => trivial
  | draw b _ ih => exact ih (hA b)
  | ask _ ih => exact ⟨hA.1, fun r => ih r (hA.2 r)⟩
theorem Sub.serve (h : Sub A' A) {g : (x : Q) → S → Prog Q' R' (R x × S)} {o : Q' → Bool} {s n} (hA : (A.serve g s).Calls o n) : (A'.serve g s).Calls o n := by
  induction h generalizing s n with
  | ret => trivial
  | draw b _ ih => exact ih (hA b)
  | ask _ ih => exact calls_more (h := 0) hA fun r _ => ih r.1
variable (H : (x : Q) → S → PMF (R x × S)) (φ : α × S → ℝ≥0∞) (H' : (x : Q) → S' → PMF (R x × S')) (φ' : α × S' → ℝ≥0∞) (hφ : ∀ z, φ z ≤ 1) (hφ' : ∀ z, φ' z ≤ 1)
include hφ hφ'
theorem worth_sub (A : Prog Q R α) (w : S → ℝ≥0∞) (w' : S' → ℝ≥0∞) (hw : ∑' s, w s ≠ ⊤) (hw' : ∑' s, w' s ≠ ⊤) : ∃ A' : Prog Q R α, NoDraw A' ∧ Sub A' A ∧
    worth H φ w A + worth H' φ' w' A' ≤ worth H φ w A' + worth H' φ' w' A := by
  induction A generalizing w w' with
  | ret a => exact ⟨.ret a, trivial, .ret a, le_rfl⟩
  | draw p f ih =>
    have fin (A) := ne_top_of_le_ne_top hw (worth_le H φ w hφ A)
    have fin' (A) := ne_top_of_le_ne_top hw' (worth_le H' φ' w' hφ' A)
    obtain ⟨b, -, e⟩ := exists_gap p (fun b => worth H φ w (f b)) (fun b => worth H' φ' w' (f b)) (worth_draw H φ w p f ▸ fin _)
      (worth_draw H' φ' w' p f ▸ fin' _)
    obtain ⟨A', h1, h2, h3⟩ := ih b w w' hw hw'
    refine ⟨A', h1, .draw b h2, ?_⟩
    rw [worth_draw, worth_draw, ← ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2 ⟨fin (f b), fin' (f b)⟩)]
    exact (le_of_eq (by ring)).trans ((add_le_add e h3).trans (le_of_eq (by ring)))
  | ask x f ih =>
    choose g h1 h2 h3 using fun r => ih r (weightsAfter H w x r) (weightsAfter H' w' x r) (ne_top_of_le_ne_top hw (weightsAfter_le ..))
      (ne_top_of_le_ne_top hw' (weightsAfter_le ..))
    refine ⟨.ask x g, h1, .ask h2, ?_⟩
    simp only [worth_ask, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum h3
/-- A bound on the gap between two hosts for all choices of draws is a bound for the program that draws. -/
theorem le_of_sub (A : Prog Q R α) (s : S) (s' : S') {ε : ℝ≥0∞}
    (h : ∀ A', NoDraw A' → Sub A' A → mean (lawWith H A' s) φ ≤ mean (lawWith H' A' s') φ' + ε) : mean (lawWith H A s) φ ≤ mean (lawWith H' A s') φ' + ε := by
  have one {X : Type} (p : PMF X) : ∑' x, p x ≠ ⊤ := by rw [p.tsum_coe]; exact ENNReal.one_ne_top
  obtain ⟨A', a, b, c⟩ := worth_sub H φ H' φ' hφ hφ' A (PMF.pure s) (PMF.pure s') (one _) (one _)
  have e (B) : worth H φ (PMF.pure s) B = mean (lawWith H B s) φ := mean_pure s fun s => mean (lawWith H B s) φ
  have e' (B) : worth H' φ' (PMF.pure s') B = mean (lawWith H' B s') φ' := mean_pure s' fun s => mean (lawWith H' B s) φ'
  simp only [e, e'] at c
  rw [← ENNReal.add_le_add_iff_right (mean_ne_top (lawWith H' A' s') hφ')]
  exact c.trans ((add_le_add_left (h A' a b) _).trans_eq (by ring))
end

theorem twice_le {X : Type} (n : ℕ) (p : PMF (ℕ × X)) :
    mean (eachOf fun _ : Fin n => p) (fun v => ind (¬ Injective fun i => (v i).1)) ≤ (n : ℝ≥0∞) ^ 2 * .ofReal (twice p) := by
  refine (mean_ind_mono _ (E' := fun v => ∃ z ∈ (univ : Finset (Fin n × Fin n)), z.1 ≠ z.2 ∧ (v z.1).1 = (v z.2).1) fun v _ h => ?_).trans
    ((mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (ENNReal.ofReal (twice p)) fun z _ => ?_).trans_eq (by simp [sq])))
  · simp only [Injective, not_forall] at h
    obtain ⟨a, b, c, d⟩ := h; exact ⟨(a, b), mem_univ _, d, c⟩
  by_cases e : z.1 = z.2; · simp [e]
  rw [twice, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true, mean_eachOf_update _ z.1]
  simp only [mean_bind', mean_pure']
  refine mean_mono _ fun a _ => ?_
  rw [mean_eachOf_update _ z.2]
  exact mean_mono _ fun b _ => mean_le _ fun v _ => ind_mono fun h => by simpa [Ne.symm e] using h.2

end KeyMoves.Bytes
