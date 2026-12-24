import Ml87.Pingo.Proof.Base.Common.Ladder.ConvolveSpec
import Ml87.Pingo.Proof.Base.Game.Ramp.Vector
import Ml87.Pingo.Proof.Base.Game.Stock
import Ml87.Glaze.Rime.Proof.Lemmas.Gadget.Fresh
import Ml87.Pingo.Proof.Ladder.Convolve
import Ml87.Pingo.Statement.Base.Keys
-- A copy of `Pingo.Ramp.Proof.Cover`, cut to what is used here.
/-! Keys on a covering. -/
noncomputable section
namespace Pingo.Ramp.Proof
open Classical Function Common Common.Threshold JointTest Coin Game Game.Ramp
open Finset hiding image
open scoped ENNReal
variable {N : ℕ} (K : Cover N) {ρ : Row}

theorem card_lack' (u c) : #(K.lack u c) = #(K.listed u) := card_map _
theorem meets {A : Finset (Fin N)} {u} (h : #(K.listed u) < #A) (c) : #(A \ K.lack u c) ≠ 0 := by
  have := le_card_sdiff (K.lack u c) A
  rw [card_lack'] at this; omega
theorem sum_left {F : Type} [CommRing F] (A : Finset (Fin N)) (c) (x w : K.ι → F) (h : ∀ u, #(A \ K.lack u c) * w u = 1) :
    ∑ i ∈ A, ∑ u with i ∉ K.lack u c, x u * w u = ∑ u, x u := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← sdiff_eq_filter, mul_left_comm, h, mul_one]
theorem cover_rests (s : K.Values) {A : Finset (Fin N)} (h : ∀ u, #(K.listed u) < #A) :
    ∑ i ∈ A, (K.store s i A).pair = real (parts (∑ u, s u)) := by
  have e (c) : ∑ i ∈ A, (K.store s i A).rest c.divNat c.modNat = ((∑ u, s u) c : ℤ) := by
    rw [Finset.sum_apply, Int.cast_sum, ← sum_left K A c (fun u => (s u c : ℝ)) (fun u => (#(A \ K.lack u c) : ℝ)⁻¹) fun u =>
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (meets K (h u) c))]
    exact sum_congr rfl fun i hi => by simp only [Cover.store, if_pos hi, Negacyclic.pair_div_mod, div_eq_mul_inv]
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · simp only [Prod.fst_sum, Finset.sum_apply]; exact e _
  · simp only [Prod.snd_sum, Finset.sum_apply]; exact e _
/-- The values at the chosen places may be drawn again. -/
theorem resample (x : Fin (15 * 256) → K.ι) (g : K.Values → ℝ≥0∞) : mean K.draw g =
    mean K.draw fun s => mean (each _ fun _ => interval (-2) 4) fun b => g fun u c => if u = x c then b c else s u c := by
  have e {n : ℕ} (p : PMF ℤ) : (each n fun _ => p) = indep fun _ => p := by rw [indep_eq, Subgaussian.pi_eq_each]
  have sw (g : K.Values → ℝ≥0∞) : mean K.draw g =
      mean (indep fun _ => indep fun _ : K.ι => interval (-2) 4) fun t => g fun u c => t c u := by
    rw [Cover.draw, e]; exact mean_indep_swap (fun _ _ => interval (-2) 4) g
  rw [sw, sw, e]
  conv_lhs => rw [funext fun c => indep_update (fun _ : K.ι => interval (-2) 4) (x c), mean_indep_bind]
  simp only [mean_indep_map, update_apply]
theorem each_append {m n : ℕ} (p : PMF ℤ) (g : (Fin m → ℤ) × (Fin n → ℤ) → ℝ≥0∞) :
    mean (each (m + n) fun _ => p) (fun y => g ((Fin.appendEquiv m n).symm y)) =
      mean (each m fun _ => p) fun a => mean (each n fun _ => p) fun b => g (a, b) := by
  simp only [mean, each_apply, ← ENNReal.tsum_mul_left]
  rw [← (Fin.appendEquiv m n).tsum_eq, ENNReal.tsum_prod']
  simp [Fin.prod_univ_add, mul_assoc]
theorem mean_key (g : Pair → ℝ≥0∞) : mean Stock.key g = mean (each (15 * 256) fun _ => interval (-2) 4) fun b => g (parts b) := by
  rw [Ladder.key_eq, Gauss.mean_indep₂]; exact (each_append (m := 7 * 256) (n := 8 * 256) _ g).symm
/-- A party reads no value that it lacks. -/
theorem store_congr {s s' : K.Values} {i : Fin N} (h : ∀ u c, i ∉ K.lack u c → s u c = s' u c) : K.store s i = K.store s' i := by
  have e {R : Type} [AddCommMonoid R] (c) (f : K.ι → ℤ → R) :
      ∑ u with i ∉ K.lack u c, f u (s u c) = ∑ u with i ∉ K.lack u c, f u (s' u c) :=
    sum_congr rfl fun u hu => by rw [h u c (mem_filter.1 hu).2]
  funext W
  unfold Cover.store
  split_ifs with hi
  · have r := funext₂ fun (p : Fin 15) (k : Fin 256) => e (finProdFinEquiv (p, k)) fun u y => (y : ℝ) / #(W \ K.lack u (finProdFinEquiv (p, k)))
    have t := funext fun c => e c fun u y => (y : Fq) * (#(W \ K.lack u c) : Fq)⁻¹
    exact congr (congr (congrArg (fun y => Part.mk (parts y).1) t) r) (congrArg K.shape r)
  · exact congrArg (Part.holding <| parts ·) (funext fun c => sum_congr rfl fun u hu => h u c ((mem_filter.1 hu).2 ▸ hi))

end Pingo.Ramp.Proof
