import Quantum.Proof.SquaredLayer
import Quantum.Proof.SquaredAct
import Quantum.Proof.SquaredCore
/-! # The induction of Squared with handlers that draw at unmarked calls

Quantum.Telling.TellCore asks for handlers that answer every call with one reply. Here a handler may draw its reply at a
call that o does not mark, if it draws in the same way in all worlds. Marked calls still have one reply in each world.
So the environment below a game may draw at its messages. -/
noncomputable section
namespace Quantum.Phases
open Classical Common Matrix Finset Quantum.Telling
open scoped ENNReal

theorem tellCore' {Q W α σ : Type} {R : Q → Type} [Fintype W] [Nonempty W] {S : Regs} (t : Tree S Q R α) (o : Q → Bool)
    (ok : Prog Q R S.V → Prop) (q d n : ℕ) (H : (x : Q) → σ → PMF (R x × σ)) (H' : W → (x : Q) → σ → PMF (R x × σ))
    (val : σ → Prog Q R S.V → S.V) (val' : W → σ → Prog Q R S.V → S.V) (win : α → σ → Prop) (hit : W → σ → Prop)
    (dead : W → Prop) (μ ν γ r u : ℝ) (ψ : S.Basis → ℂ) (Ψ : W → S.Basis → ℂ) (s : σ) (caps : t.Caps o ok q d n) (hμ : 0 ≤ μ)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (quiet : ∀ w x s, o x = false → H' w x s = H x s)
    (pure0 : ∀ x s, o x = true → ∃ y, H x s = PMF.pure y)
    (moved : ∀ x s, share (fun w => H' w x s ≠ H x s) ≤ μ)
    (vals : ∀ s f, ok f → share (fun w => val' w s f ≠ val s f) ≤ ν) (hits : ∀ s, share (hit · s) ≤ γ)
    (room : share dead + n * μ + γ ≤ r ^ 2) (far : r + 2 * √(d * q * ν) ≤ u) :
    t.form H val (fun y => ind (¬ win y.1 y.2)) ψ s ≤
      alive dead (fun w => t.form (H' w) (val' w) (fun y => ind (¬ (win y.1 y.2 ∨ hit w y.2))) (Ψ w) s) +
      .ofReal (slack u ψ Ψ) := by
  have pos (u ψ) (Ψ : W → S.Basis → ℂ) (hu : 0 ≤ u) : 0 ≤ slack u ψ Ψ :=
    (leafStep W S (fun _ => False) 0 u ψ Ψ (by rw [share_none fun _ => id]; simp) le_rfl hu).1
  induction t generalizing q d n dead u ψ Ψ s with
  | ret a =>
    simp only [Tree.form]
    by_cases e : win a s
    · simp [ind, e]
    have ru : r ≤ u := le_trans (le_add_of_nonneg_right (by positivity)) far
    have g : share (fun w => dead w ∨ hit w s) ≤ r ^ 2 := by
      have := share_le_add (P := fun w => dead w ∨ hit w s) fun _ h => h
      have := hits s
      have : (0 : ℝ) ≤ n * μ := by positivity
      linarith
    obtain ⟨h0, h1⟩ := leafStep W S _ r u ψ Ψ g hr ru
    have m (w) : 0 ≤ @ite ℝ (dead w ∨ hit w s) (propDecidable _) 0 (mass (Ψ w)) := by
      split; exacts [le_rfl, sum_nonneg fun _ _ => sq_nonneg _]
    have c : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
    refine le_trans (by simp only [ind, e, not_false_eq_true, if_true, one_mul]; exact ENNReal.ofReal_le_ofReal h1) ?_
    rw [ENNReal.ofReal_add (div_nonneg (sum_nonneg fun w _ => m w) c.le) h0, ENNReal.ofReal_div_of_pos c,
      ENNReal.ofReal_sum_of_nonneg fun w _ => m w, ENNReal.ofReal_natCast]
    refine add_le_add (le_of_eq ?_) le_rfl
    unfold alive
    congr 1
    refine sum_congr rfl fun w _ => ?_
    by_cases x : dead w <;> by_cases y : hit w s <;> simp [ind, x, y, e]
  | draw p k ih =>
    simp only [Tree.form]
    rw [← alive_tsum, ← one_mul (ENNReal.ofReal _), ← p.tsum_coe, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    by_cases hb : p b = 0
    · simp [hb]
    rw [← mul_add]
    exact mul_le_mul_right (ih b q d n dead u ψ Ψ s (caps b hb) room far) _
  | ask x k ih =>
    simp only [Tree.form]
    cases hx : o x
    · have c (y) := caps.2 y
      simp only [hx, Bool.toNat_false, Nat.sub_zero] at c
      simp only [quiet _ x s hx]
      rw [← alive_tsum, ← one_mul (ENNReal.ofReal _), ← (H x s).tsum_coe, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun y => ?_
      rw [← mul_add]
      exact mul_le_mul_right (ih y.1 q d n dead u ψ Ψ y.2 (c y.1) room far) _
    · obtain ⟨y, hy⟩ := pure0 x s hx
      have n1 : 1 ≤ n := by simpa [hx] using caps.1
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' n1
      have c := caps.2 y.1
      simp only [hx, Bool.toNat_true, Nat.add_sub_cancel] at c
      rw [hy, tsum_pure]
      refine le_trans (ih _ q d n (fun w => dead w ∨ H' w x s ≠ H x s) u ψ Ψ _ c ?_ far) (add_le_add (alive_le fun w hw => ?_) le_rfl)
      · have := share_le_add (P := fun w => dead w ∨ H' w x s ≠ H x s) fun _ h => h
        have := moved x s
        push_cast at room; linarith
      · rw [not_or, not_not] at hw
        exact ⟨hw.1, by rw [hw.2, hy, tsum_pure]⟩
  | act m op k ih =>
    simp only [Tree.form]
    have hu : 0 ≤ u := le_trans (by positivity) far
    refine le_trans (sum_le_sum fun i _ => ih i q d n dead u (op i *ᵥ ψ) (fun w => op i *ᵥ Ψ w) s (caps.2 i) room far) ?_
    rw [sum_add_distrib, alive_sum, ← ENNReal.ofReal_sum_of_nonneg fun i _ => pos u _ _ hu]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (actStep W S m op u ψ Ψ caps.1 hu))
  | layer l f k ih =>
    simp only [Tree.form]
    obtain ⟨hf, hq, hd, c⟩ := caps
    have sp := root_split hd hq hν
    have step := (layerStep W S l (fun x => val s (f x)) (fun w x => val' w s (f x)) ν ψ Ψ (fun x => vals s _ (hf x)) hν).2.2
      (u - 2 * √(l.card * ν)) (by nlinarith [Real.sqrt_nonneg (((d - 1 : ℕ) : ℝ) * (q - l.card : ℕ) * ν)])
    rw [sub_add_cancel] at step
    exact le_trans (ih _ _ n dead (u - 2 * √(l.card * ν)) _ (fun w => shift l (fun x => val' w s (f x)) (Ψ w)) s c room
      (by linarith)) (add_le_add le_rfl (ENNReal.ofReal_le_ofReal step))
end Quantum.Phases
