import Rime.Mldsa87.Proof.EndFlipVal
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Flipping
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

omit [Nonempty Cn] in
theorem countable_ans (z : Cell ρ T) : Countable (z.Ans Cn) := by
  cases z <;> exact Finite.to_countable
def plainQ (f : X ρ T Cn ((Key × Mat) × State ρ T)) (B : Caller ρ T) : X ρ T Cn (Res ρ T) := play f (answer O .plain) (close O) B
variable (f : X ρ T Cn ((Key × Mat) × State ρ T)) (hf : ∀ G G' : (z : Cell ρ T) → z.Ans Cn, fixed G f = fixed G' f)
  (B : Caller ρ T)
include hf in
theorem flip_label (L : Label ρ T) :
    avg (unif (Fin (2 ^ 128))) (fun c => if heads ρ c then 0 else 1) * avg (lazy Cell.law (plainQ O f B) fun _ => none) (flipped L true) ≤
      avg (unif (Fin (2 ^ 128))) (fun c => if heads ρ c then 1 else 0) *
        avg (lazy Cell.law (plainQ O f B) fun _ => none) (flipped L false) := by
  have := countable_ans (ρ := ρ) (T := T) (Cn := Cn)
  let z : Cell ρ T := .coins (at₀ L)
  rw [avg_lazy_cell _ _ z, avg_lazy_cell _ _ z]
  have law : Cell.law (Cn := Cn) z = unif (Fin ρ.K → Fin ρ.n → Fin (2 ^ 128)) := by
    show PMF.uniformOfFintype _ = _
    congr 1
  rw [law]
  refine flip_mean (N := Fin (2 ^ 128)) L.k L.i (heads ρ) _ _ (fun v c hc => ?_) (fun v c c' hc hc' => ?_)
  · refine le_antisymm ?_ zero_le
    refine le_trans (lazy_avg_le Cell.law (plainQ O f B) (plainQ O f B) _ (fun _ => none) (flipped L true) (fun _ => 0)
      fun G => ?_) (avg_const _ 0).le
    refine le_trans ?_ zero_le
    rw [cover_update]
    unfold plainQ
    rw [avg_play]
    refine (avg_le_avg fun y _ => val_le_falls (Ψ := fun _ => 0) (fun a s => ?_) (fun x s => (avg_const _ 0).le) _ _).trans
      (avg_const _ 0).le
    show avg (fixed (with_ _ L v c) (close O a s)) (flipped L true) ≤ 0
    rw [fixed_eval (g := with_ _ L v c) (noDraw_close O a s), avg_pure]
    unfold flipped
    refine (if_neg fun h => ?_).le
    obtain ⟨-, lab, y, e, e1, -, me⟩ := h
    obtain ⟨y', e', e1', t1, t2, t3, -⟩ := label_some L lab
    rw [e1] at e1'; cases e1'
    obtain ⟨eβ, -, -⟩ := close_with O _ L v c a s e1 ⟨t1, t2, t3⟩
    rw [eβ] at me
    simp only [put, update_self] at me
    exact hc me
  · refine lazy_avg_le Cell.law _ _ _ _ _ _ fun G => ?_
    rw [cover_update, cover_update]
    unfold plainQ
    rw [avg_play, avg_play, hf (update G z (put v L.k L.i c)) (update G z (put v L.k L.i c'))]
    exact avg_le_avg fun y _ => turn_val O G L v hc' _ _
end Rime.Mldsa87.Ideal.Flipping
