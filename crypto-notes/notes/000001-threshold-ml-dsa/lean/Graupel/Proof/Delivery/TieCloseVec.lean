import Graupel.Proof.Delivery.TieCloseLaw
import Graupel.Proof.Delivery.TiePlan
import Graupel.Proof.Top.MirBatchCommit
open Graupel.Proof Graupel.Proof.Flood
/-! # Graupel: the summed shares as independent coefficients -/
noncomputable section
namespace Graupel.Luck.Close
open Classical Finset Function Common
open Common (avg)
open Graupel.Proof.Flood (Div)
open Graupel.NoiseDraw (bits)
open scoped ENNReal

theorem each_swap {α : Type} (m n : ℕ) (p : PMF α) :
    (each m fun _ => each n fun _ => p).map (fun v i j => v j i) =
      each n fun _ => each m fun _ => p := by
  ext y
  rw [show (fun (v : Fin m → Fin n → α) i j => v j i) = ⇑(Equiv.piComm fun (_ : Fin m) (_ : Fin n) => α) from rfl,
    Rows.map_equiv]
  simp only [each_apply]
  exact Finset.prod_comm
/-- Uniform bytes of all parties give independent draws of the chain, coefficient by coefficient. -/
theorem bytes_law (d : Noise) (d' : NoiseDraw) (nb : d' ≠ .blind)
    (e : ∀ v, d.value v = ∑ j : Fin 20, ((NoiseDraw.weights d').getD j 0 : ℤ) * tableScan (v j)) (n : ℕ) :
    (unif (Party → Fin n → NoiseBytes)).map (fun u i j => d.value (u j i)) =
      each n fun _ => each 128 fun _ => NoiseDraw.noise d' := by
  rw [← Weights.each_unif 128, show (fun (u : Party → Fin n → NoiseBytes) i j => d.value (u j i)) =
    (fun v i j => v j i) ∘ (fun u j i => d.value (u j i)) from rfl, ← PMF.map_comp,
    ← Weights.each_push (fun _ => unif (Fin n → NoiseBytes)) fun w i => d.value (w i), Mirror.noise_law d d' nb e]
  exact each_swap 128 n (NoiseDraw.noise d')
theorem sums_law (d : Noise) (d' : NoiseDraw) (nb : d' ≠ .blind)
    (e : ∀ v, d.value v = ∑ j : Fin 20, ((NoiseDraw.weights d').getD j 0 : ℤ) * tableScan (v j)) {n : ℕ}
    (S : Finset Party) (C : Fin n → Party → ℤ) :
    (unif (Party → Fin n → NoiseBytes)).map (fun u i => ((∑ j ∈ S, roundGrid (bits d') (C i j) (d.value (u j i)) : ℤ) : Fq)) =
      each n fun i => coordLaw d' S (C i) := by
  rw [show (fun (u : Party → Fin n → NoiseBytes) i => ((∑ j ∈ S, roundGrid (bits d') (C i j) (d.value (u j i)) : ℤ) : Fq)) =
    (fun w i => ((∑ j ∈ S, roundGrid (bits d') (C i j) (w i j) : ℤ) : Fq)) ∘ (fun u i j => d.value (u j i)) from rfl,
    ← PMF.map_comp, bytes_law d d' nb e]
  exact (each_push' _ (fun i (w : Party → ℤ) => ((∑ j ∈ S, roundGrid (bits d') (C i j) (w j) : ℤ) : Fq))).symm
/-- The sums of both parts, as integers cast modulo q. -/
theorem sums_eq (S : Finset Party) (y : Party → Pair) : Tie.sums S y =
    (fun i => ((∑ j ∈ S, (y j).1 i : ℤ) : Fq), fun i => ((∑ j ∈ S, (y j).2 i : ℤ) : Fq)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [Tie.sums, modq, Finset.sum_apply]
/-- Two independent vectors. -/
def pairLaw {α β : Type} (P : PMF α) (Q : PMF β) : PMF (α × β) := P.bind fun a => Q.map (a, ·)
theorem avg_map_eq {α β : Type} (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (p.map f) φ = avg p (φ ∘ f) := by
  rw [← PMF.bind_pure_comp, avg_bind]
  simp only [comp_apply, avg_pure]
  rfl
theorem avg_pair {α β γ δ : Type} (P : PMF α) (Q : PMF β) (f : α → γ) (g : β → δ) (φ : γ × δ → ℝ≥0∞) :
    avg P (fun a => avg Q fun b => φ (f a, g b)) = avg (pairLaw (P.map f) (Q.map g)) φ := by
  rw [pairLaw, PMF.bind_map, avg_bind]
  simp only [comp_apply, PMF.map_comp, avg_map_eq]
  rfl
theorem Div.pair {α β : Type} {a x y : ℝ} (ha : 1 < a) {P P' : PMF α} {Q Q' : PMF β} (h : Flood.Div a P P' x) (h' : Flood.Div a Q Q' y) :
    Flood.Div a (pairLaw P Q) (pairLaw P' Q') (x + y) :=
  Flood.Div.bind ha h fun b => Flood.Div.map ha h' _
end Graupel.Luck.Close
