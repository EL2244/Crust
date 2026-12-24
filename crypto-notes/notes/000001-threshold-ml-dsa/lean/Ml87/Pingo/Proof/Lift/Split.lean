import Ml87.Pingo.Statement.Lift
import Ml87.Pingo.Proof.Ladder.Deconvolve
import Ml87.Glaze.Common.Tools.GaussVec
-- A copy of `RoomLocal.Proof.LiftSplit` with five classes, at the constants of ML-DSA-87.
/-! # A grid Gaussian is its fraction and then a discrete Gaussian for its integer part -/
noncomputable section
namespace Ml87.Pingo.Lift.Proof
open Classical Common Common.Gauss Common.Ladder Finset Real
open scoped ENNReal

theorem bind_pair_apply {α β : Type} (p : PMF α) (f : α → PMF β) (a : α) (b : β) :
    (p.bind fun x => (f x).map (x, ·)) (a, b) = p a * f a b := by
  rw [PMF.bind_apply, tsum_eq_single a fun x e => by simp [PMF.map_apply, Ne.symm e]]
  congr 1
  rw [PMF.map_apply, tsum_eq_single b fun y e => by simp [Ne.symm e]]; simp
theorem map_single {α β : Type} (p : PMF α) (f : α → β) (a : α) {b : β} (h : ∀ x, b = f x → x = a) (e : b = f a) : p.map f b = p a := by
  rw [PMF.map_apply, tsum_eq_single a fun x n => by simp only [ite_eq_right_iff]; exact fun c => absurd (h x c) n]; simp [e]
theorem map_none {α β : Type} (p : PMF α) (f : α → β) {b : β} (h : ∀ x, b ≠ f x) : p.map f b = 0 := by simp [PMF.map_apply, h]
theorem split_one {a : ℝ} (ha : 0 < a) (m : ℝ) (k : ℤ) :
    (gauss (2 ^ 10 * a) m).map (fun s => ((s + k) % 2 ^ 10, (s + k) / 2 ^ 10)) =
      ((gauss (2 ^ 10 * a) m).map fun s => (s + k) % 2 ^ 10).bind fun f : ℤ => (gauss a ((m + k - f) / 2 ^ 10)).map (f, ·) := by
  have hs : (2 ^ 10 * a : ℝ) ≠ 0 := by positivity
  ext ⟨f, z⟩
  rw [bind_pair_apply]
  by_cases hf : 0 ≤ f ∧ f < 2 ^ 10
  · rw [map_single _ _ (f - k + 2 ^ 10 * z) (fun s h => by simp only [Prod.mk.injEq] at h; omega) (by simp only [Prod.mk.injEq]; omega),
      PMF.map_apply]
    have inj : Function.Injective fun j : ℤ => f - k + 2 ^ 10 * j := fun i j h => by simp only at h; omega
    rw [← inj.tsum_eq fun s hs => by
      by_contra n
      exact hs (if_neg fun h => n ⟨(s + k) / 2 ^ 10, by simp only; omega⟩)]
    have e (j : ℤ) : f = (f - k + 2 ^ 10 * j + k) % 2 ^ 10 := by omega
    simp only [if_pos (e _)]
    have c : (m - (f - k : ℤ)) / ((2 ^ 10 : ℤ) : ℝ) = (m + k - f) / 2 ^ 10 := by push_cast; ring
    have d : 2 ^ 10 * a / ((2 ^ 10 : ℤ) : ℝ) = a := by push_cast; ring
    rw [tsum_gauss_class hs m (m := 2 ^ 10) (by norm_num), c, d, gauss_apply hs, gauss_apply ha.ne',
      ← ENNReal.ofReal_mul (div_pos (theta_pos ha _) (theta_pos' hs _)).le]
    congr 1
    have t := (theta_pos ha ((m + k - f) / 2 ^ 10)).ne'
    rw [show ((f - k + 2 ^ 10 * z : ℤ) : ℝ) - m = 2 ^ 10 * (z - (m + k - f) / 2 ^ 10) by push_cast; ring, rho_mul (by norm_num),
      show 2 ^ 10 * a / 2 ^ 10 = a by field_simp]
    field_simp
  · rw [map_none _ _ fun s h => hf (by simp only [Prod.mk.injEq] at h; omega), map_none _ _ fun s h => hf (by omega), zero_mul]
theorem each_pair {α β : Type} : ∀ (n : ℕ) (p : Fin n → PMF α) (f : Fin n → α → PMF β),
    (each n fun i => (p i).bind fun x => (f i x).map (x, ·)).map (fun v => (fun i => (v i).1, fun i => (v i).2)) =
      (each n p).bind fun x => (each n fun i => f i (x i)).map (x, ·) := fun n p f => by
  ext ⟨x, y⟩
  rw [bind_pair_apply, map_single _ _ (fun i => (x i, y i)) (fun v h => by
    simp only [Prod.mk.injEq] at h; funext i; exact Prod.ext (congrFun h.1 i).symm (congrFun h.2 i).symm) rfl, each_eq, each_eq, each_eq, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => bind_pair_apply ..
theorem split_each {n : ℕ} {a : ℝ} (ha : 0 < a) (m : Fin n → ℝ) (k : Fin n → ℤ) :
    (each n fun i => gauss (2 ^ 10 * a) (m i)).map (fun s => (fun i => (s i + k i) % 2 ^ 10, fun i => (s i + k i) / 2 ^ 10)) =
      ((each n fun i => gauss (2 ^ 10 * a) (m i)).map fun s i => (s i + k i) % 2 ^ 10).bind fun f : Fin n → ℤ =>
        (each n fun i => gauss a ((m i + k i - f i) / 2 ^ 10)).map (f, ·) := by
  rw [← each_map n _ fun i s => (s + k i) % 2 ^ 10, ← each_pair n _ fun i (f : ℤ) => gauss a ((m i + k i - f) / 2 ^ 10)]
  simp only [← split_one ha]
  rw [each_map n _ fun i s => ((s + k i) % 2 ^ 10, (s + k i) / 2 ^ 10), PMF.map_comp]; rfl
/-- The centres of the integer part. -/
def centres (m : Vec 7 ℝ × Vec 8 ℝ) (K φ : Pair) : Vec 7 ℝ × Vec 8 ℝ :=
  (fun j => (m.1 j + K.1 j - φ.1 j) / 2 ^ 10, fun j => (m.2 j + K.2 j - φ.2 j) / 2 ^ 10)
theorem split_pair {γ : Type} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : Vec 7 ℝ × Vec 8 ℝ) (K : Pair) (g : Pair → Pair → PMF γ) :
    (gaussAt (2 ^ 10 * a) (2 ^ 10 * b) m).bind (fun s => g (fraction (s + K)) (whole (s + K))) =
      (gaussAt (2 ^ 10 * a) (2 ^ 10 * b) m).bind fun s => (gaussAt a b (centres m K (fraction (s + K)))).bind (g (fraction (s + K))) := by
  have one {n : ℕ} {c : ℝ} (hc : 0 < c) (m : Fin n → ℝ) (k : Fin n → ℤ) (h : (Fin n → ℤ) → (Fin n → ℤ) → PMF γ) :
      (each n fun i => gauss (2 ^ 10 * c) (m i)).bind (fun s => h (fun i => (s i + k i) % 2 ^ 10) fun i => (s i + k i) / 2 ^ 10) =
        (each n fun i => gauss (2 ^ 10 * c) (m i)).bind fun s =>
          (each n fun i => gauss c ((m i + k i - ((s i + k i) % 2 ^ 10 : ℤ)) / 2 ^ 10)).bind (h fun i => (s i + k i) % 2 ^ 10) := by
    have := congrArg (PMF.bind · fun x => h x.1 x.2) (split_each hc m k)
    simpa only [PMF.bind_map, PMF.bind_bind, Function.comp_def] using this
  simp only [gaussAt, Ladder.indep₂_eq, PMF.bind_bind, PMF.bind_map, Function.comp_def, fraction, whole, centres, Prod.fst_add, Prod.snd_add,
    Pi.add_apply]
  rw [one ha m.1 K.1 fun f z => (each _ fun i => gauss (2 ^ 10 * b) (m.2 i)).bind fun s =>
    g (f, fun i => (s i + K.2 i) % 2 ^ 10) (z, fun i => (s i + K.2 i) / 2 ^ 10)]
  refine congrArg _ (funext fun s => ?_)
  refine Eq.trans (congrArg _ (funext fun z => ?_)) (PMF.bind_comm ..)
  exact one hb m.2 K.2 fun f y => g (_, f) (z, y)
end Ml87.Pingo.Lift.Proof
