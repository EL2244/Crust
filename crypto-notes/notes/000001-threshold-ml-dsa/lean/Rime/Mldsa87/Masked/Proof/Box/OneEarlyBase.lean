import Rime.Mldsa87.Masked.Proof.Box.GuardRedraw
import Rime.Mldsa87.Masked.Proof.Box.Whole
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Mix
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {Q α β σ τ : Type} {R : Q → Type}

def ahead (G : Setting) (t : Fin 64 → Pair → τ) : PMF τ := (count G).bind fun r => G.dist.given.map (t r)
theorem avg_ahead (G : Setting) (t : Fin 64 → Pair → τ) (F : τ → ℝ≥0∞) : avg (ahead G t) F =
    avg (count G) fun r => avg G.dist.given fun s => F (t r s) := by
  simp only [ahead, avg_bind', avg_map']
theorem early_le (T : Tools) (G : Setting) (s : Key × Mat → σ) (h : (x : Q) → σ → P (R x × σ)) (l : α → σ → P Bool)
    (t : Start → τ) (h' : (x : Q) → τ → P (R x × τ)) (l' : α → τ → P Bool) (A : Key × Mat → Prog Q R α)
    (sim : ∀ O g i, val (fun x s => fixed (Mix.laid g O) (h x s)) (fun a s => fixed (Mix.laid g O) (l a s) true) (A i) (s i) ≤
      mix (.ofReal (1 / passRate G)) (ahead G fun r E => t ⟨i.1, i.2, g, r, E⟩)
        (val (fun x s => fixed O (h' x s)) (fun a s => fixed O (l' a s) true) (A i))) :
    (Game.on (fun _ : Bytes => unif Out) (sample (unif (Key × Mat)) >>= fun i => pure (i, s i)) h l).chance A ≤ 1 / passRate G *
      (Game.on (fun _ : Bytes => unif Out) (sample (startLaw G false) >>= fun k => pure ((k.rho, k.A), t k)) h' l').chance A := by
  rw [chance_on, chance_on, ← ENNReal.toReal_ofReal (passRate_nonneg G), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) (whole_le T _ _ _ fun O => ?_)
  simp only [fixed_play (i := fun i : Key × Mat => i), fixed_play (i := fun k : Start => (k.rho, k.A))]
  rw [avg_start, avg_comm, ← avg_mul]
  refine avg_mono _ fun i => ?_
  rw [← avg_mul]
  exact avg_mono _ fun g => (sim O g i).trans (by rw [mix, avg_ahead]; rfl)
variable (g : Constants.Table) (O : Bytes → Out)
theorem fixed_read (y : Bytes) : fixed O (read (some g) (fun _ => none) y) = .pure (Mix.laid g O y) := fixed_base g O y
theorem fixed_pointOf (k m y) :
    fixed O (pointOf (read (some g) fun _ => none) k m y) = fixed (Mix.laid g O) (pointOf call k m y) := by
  rw [← fixed_over, via_pointOf]; simp only [via_call']; rfl
theorem fixed_calls {K : ℕ} (y : Fin K → Fin 8 → Bytes) :
    fixed O (each K fun m => each 8 fun j => call (y m j) : P _) = .pure fun m j => O (y m j) := by
  refine (fixed_eval O (noDraw_each fun m => noDraw_each fun j => noDraw_call (y m j))).trans ?_
  simp only [eval_each, eval_call]
theorem fixed_steers {K t : ℕ} (A : Mat) (key : Vec 8 Fq) (hidden : ℕ) (mu : Dig) (off : Fin K → Wrap 1) (w : Fin K → Vec 8 Fq) :
    fixed (Mix.laid g O) (each K fun k => steer call A key hidden mu.bytes (openSum t (off k + (cellOf (w k)).wrap)) : P _) =
      .pure fun k => pickOn g hidden key mu (cellsAt A t hidden (off k) (w k)) fun j =>
        O (points mu (cellsAt A t hidden (off k) (w k)) j) := by
  refine (fixed_eval _ (noDraw_each fun _ => noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ =>
    noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ => noDraw_pure _)).trans
    (congrArg _ ((eval_each ..).trans (funext fun k => ?_)))
  have e (C : Cells) (j) : Mix.laid g O (mu.bytes ++ w1Encode (C.w1 j)) = O (points mu C j) := over_points g O mu C j
  simp only [eval_bind, eval_each, eval_map, eval_call, eval_pure, e, over_take]
  rfl

theorem ind_le {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} (h : P → P') : indB (decide P) ≤ indB (decide P') := by
  by_cases c : P
  · rw [decide_eq_true c, decide_eq_true (h c)]
  · rw [decide_eq_false c]; exact zero_le
theorem ite_le {Z Z' ρ : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z} {c : Prop}
    {d d' : Decidable c} {a b : ρ × σ} {a' b' : ρ × τ} {F : ρ × σ → ℝ≥0∞} {F' : ρ × τ → ℝ≥0∞}
    (h : c → avg (fixed g (pure a : Prog Z V _)) F ≤ avg (fixed g' (pure a' : Prog Z' V' _)) F')
    (h' : ¬ c → avg (fixed g (pure b : Prog Z V _)) F ≤ avg (fixed g' (pure b' : Prog Z' V' _)) F') :
    avg (fixed g (pure (@ite _ c d a b) : Prog Z V _)) F ≤ avg (fixed g' (pure (@ite _ c d' a' b') : Prog Z' V' _)) F' := by
  by_cases e : c
  · rw [if_pos e, if_pos e]; exact h e
  · rw [if_neg e, if_neg e]; exact h' e
end Rime.Mldsa87.MaskedForm.Core.Mix
