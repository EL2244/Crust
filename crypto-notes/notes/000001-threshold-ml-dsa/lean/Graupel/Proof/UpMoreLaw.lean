import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.LockHides.Proof.Each
import Graupel.Proof.Layer.Prim.Law
import Graupel.Proof.RoundTable
import Graupel.Statement.Reductions.Ciphertexts
noncomputable section
namespace Graupel.Proof.Up.Sums
open Classical Finset Function Common
open Graupel.Proof.Games
open Graupel (Key)
open Graupel.Proof.Hops.Tool
open Graupel.Lock (each_pmf_map)
open Graupel.Proof.Figures (gaussAt)
open Graupel (RealPair)
open Graupel.Proof.Sign (Engine Fine raised)
open scoped ENNReal
variable {n : ℕ}

theorem avg_halves {β : Type} {m : ℕ} (p : Fin (m + n) → PMF β) (p₁ : Fin m → PMF β) (p₂ : Fin n → PMF β)
    (h₁ : ∀ i, p (i.castAdd _) = p₁ i) (h₂ : ∀ i, p (i.natAdd _) = p₂ i) (G : (Fin m → β) → (Fin n → β) → ℝ≥0∞) :
    avg (each _ p) (fun y => G (fun i => y (i.castAdd _)) fun i => y (i.natAdd _)) =
      avg (each _ p₁) fun a => avg (each _ p₂) fun b => G a b := by
  unfold avg
  rw [← (Fin.appendEquiv _ _).tsum_eq, ENNReal.tsum_prod']
  simp only [← ENNReal.tsum_mul_left, each_apply, Fin.prod_univ_add, mul_assoc, h₁, h₂]
  refine tsum_congr fun a => tsum_congr fun b => ?_
  simp only [show ∀ i, (Fin.appendEquiv _ _ (a, b)) i = Fin.append a b i from fun _ => rfl, Fin.append_left, Fin.append_right]
theorem avg_gaussAt (s t : ℝ) (m : RealPair) (G : Pair → ℝ≥0∞) : avg (gaussAt s t m) G =
    avg (each _ fun i => gauss s (m.1 i)) fun a => avg (each _ fun i => gauss t (m.2 i)) fun b => G (a, b) :=
  (Hyb.avg_bind' ..).trans (congrArg _ (funext fun _ => (Hyb.avg_bind' ..).trans (congrArg _ (funext fun _ => avg_pure ..))))
theorem avg_moved (p p' : Fin n → PMF ℤ) (t : Fin n → ℤ) (h : ∀ i, p i = (p' i).map (· + t i)) (G : (Fin n → ℤ) → ℝ≥0∞) :
    avg (each n p) G = avg (each n p') fun y => G (y + t) := by
  rw [funext h, each_pmf_map, Hyb.avg_map]; rfl

theorem dev_pos (d : NoiseDraw) : 0 < NoiseDraw.deviation d := lt_of_lt_of_le (by cases d <;> norm_num [NoiseDraw.least]) (Round.dev_range d).1
theorem summed_ne (d : NoiseDraw) {η : ℕ} (h : 0 < η) : NoiseDraw.deviation d * √η ≠ 0 := (mul_pos (dev_pos d) (by positivity)).ne'
theorem summed_wide {η : ℕ} (h : 0 < η) : Rejection.WideEnough (NoiseDraw.deviation .wide * √η, NoiseDraw.deviation .narrow * √η) := by
  have one : 1 ≤ √(η : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast h)
  exact ⟨(Round.dev_range .wide).1.trans (le_mul_of_one_le_right (dev_pos _).le one),
    (Round.dev_range .narrow).1.trans (le_mul_of_one_le_right (dev_pos _).le one)⟩
theorem rest_pos {η : ℕ} (h : 0 < η) : 0 < restDeviation (NoiseDraw.deviation .place) η :=
  lt_of_lt_of_le (by norm_num) (Flood.rest_ge (Round.dev_range .place).1 h)

end Graupel.Proof.Up.Sums
