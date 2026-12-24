import Graupel.Statement.Smudging
import Graupel.Statement.Protocol
import Common.Laws
/-! # Graupel: the sampler in the statement on smudging is the parties' sampler -/
noncomputable section
namespace Graupel
open Finset Common

/-- One draw from the table at width 13.2 is `tableScan` of 16 uniform bytes. -/
theorem tableDraw_eq : tableDraw 13.2 155 16 = tableScan <$> unif _ := rfl

theorem foldl_draws {α : Type} (p : PMF α) (f : α → ℤ) (ws : List ℕ) (acc : PMF ℤ) :
    ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← f <$> p; pure (v + k * x)) acc =
      acc >>= fun a => (fun u => a + ∑ j : Fin ws.length, (ws.getD j 0 : ℤ) * f (u j)) <$> each ws.length fun _ => p := by
  induction ws generalizing acc with
  | nil => simp [each]
  | cons k ws ih => rw [List.foldl_cons, ih]; simp [each, Fin.sum_univ_succ, add_assoc]
theorem weightedSum_eq {α : Type} (p : PMF α) (f : α → ℤ) (ws : List ℕ) {n : ℕ} (h : ws.length = n) :
    weightedSum (f <$> p) ws = (fun u => ∑ j : Fin n, (ws.getD j 0 : ℤ) * f (u j)) <$> each n fun _ => p := by
  subst h
  rw [weightedSum, foldl_draws]; simp

/-- The kind of noise that a step of the protocol draws. -/
def Noise.draw : Noise → NoiseDraw | .wide => .wide | .narrow => .narrow | .lock => .place | .flood => .two
/-- On uniform bytes, a party's noise has the distribution that the statement on smudging reads, on the same grid. -/
theorem Noise.draw_eq (d : Noise) : d.bits = d.draw.bits ∧ d.value <$> unif NoiseBytes = d.draw.noise := by
  refine ⟨by cases d <;> rfl, ?_⟩
  rw [NoiseDraw.noise, tableDraw_eq, weightedSum_eq (n := 20) _ _ _ (by cases d <;> rfl), unif_pi]
  cases d <;> rfl
/-- A party's noisy share is the value of the table sampler, at the integer that the evaluator scales. -/
theorem smudge_eq (E : Evaluator) (d : Noise) (m : ℕ) (x : ZQ) :
    smudge E d m x <$> unif NoiseBytes = Prod.snd <$> roundedDraw d.draw.noise d.draw.bits (E.scaled d.bits m x) := by
  rw [← d.draw_eq.2, ← d.draw_eq.1, roundedDraw, ← PMF.monad_map_eq_map, Functor.map_map, Functor.map_map]; rfl
end Graupel
