import Common.Laws
import Moulin.Statement.Field
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Common
open scoped ENNReal
variable {α β γ : Type}

@[simp] theorem mean_pure (a : α) (g : α → ℝ≥0∞) : avg (PMF.pure a) g = g a := avg_pure a g
@[simp] theorem mean_pure' (a : α) (g : α → ℝ≥0∞) : avg (pure a) g = g a := avg_pure a g
@[simp] theorem mean_bind (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    avg (p.bind f) g = avg p fun a => avg (f a) g := avg_bind p f g
@[simp] theorem mean_bind' (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    avg (p >>= f) g = avg p fun a => avg (f a) g := avg_bind p f g
@[simp] theorem mean_map (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) : avg (p.map f) g = avg p fun a => g (f a) := by
  rw [PMF.map, mean_bind]; simp
@[simp] theorem mean_map' (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) : avg (f <$> p) g = avg p fun a => g (f a) :=
  mean_map p f g
@[simp] theorem mean_const (p : PMF α) (c : ℝ≥0∞) : avg p (fun _ => c) = c := by
  unfold avg; rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem mean_comm (p : PMF α) (p' : PMF β) (g : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' fun b => g a b) = avg p' fun b => avg p fun a => g a b := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; funext b; congr 1; funext a; ring
theorem mean_mono (p : PMF α) {g g' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, g a ≤ g' a) : avg p g ≤ avg p g' := by
  unfold avg
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) zero_le
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
theorem mean_congr (p : PMF α) {g g' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, g a = g' a) : avg p g = avg p g' :=
  le_antisymm (mean_mono p fun a ha => (h a ha).le) (mean_mono p fun a ha => (h a ha).ge)
theorem mean_add (p : PMF α) (g g' : α → ℝ≥0∞) : avg p (fun a => g a + g' a) = avg p g + avg p g' := by
  unfold avg; simp only [mul_add]; exact ENNReal.tsum_add
theorem mean_mul (p : PMF α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) : avg p (fun a => c * g a) = c * avg p g := by
  unfold avg; rw [← ENNReal.tsum_mul_left]; congr 1; funext a; ring
theorem mean_sum {ι : Type} (s : Finset ι) (p : PMF α) (g : ι → α → ℝ≥0∞) :
    avg p (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, avg p (g i) := by
  unfold avg; simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem mean_le (p : PMF α) {g : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, g a ≤ c) : avg p g ≤ c :=
  (mean_mono p (g' := fun _ => c) h).trans (mean_const p c).le
theorem mean_point (p : PMF α) (b : α) : avg p (fun a => if a = b then 1 else 0) = p b := by
  unfold avg; rw [tsum_eq_single b (fun a ha => by simp [ha])]; simp
theorem ext_mean {p p' : PMF α} (h : ∀ g, avg p g = avg p' g) : p = p' := by
  ext b; rw [← mean_point p b, ← mean_point p' b, h]
theorem map_congr {p : PMF α} {f f' : α → β} (h : ∀ a ∈ p.support, f a = f' a) : p.map f = p.map f' :=
  ext_mean fun g => by rw [mean_map, mean_map]; exact mean_congr p fun a ha => by rw [h a ha]

theorem card_ne_zero (α : Type) [Fintype α] [Nonempty α] : (Fintype.card α : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero
section
variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
theorem mean_unif (g : α → ℝ≥0∞) : avg (unif α) g = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a, g a := by
  unfold avg; simp only [PMF.uniformOfFintype_apply, tsum_fintype, mul_sum]
theorem mean_unif_equiv (e : α ≃ β) (g : β → ℝ≥0∞) : avg (unif α) (fun a => g (e a)) = avg (unif β) g := by
  rw [mean_unif, mean_unif, Fintype.card_congr e, e.sum_comp]
theorem mean_unif_add [AddGroup α] (c : α) (g : α → ℝ≥0∞) : avg (unif α) (fun a => g (a + c)) = avg (unif α) g :=
  mean_unif_equiv (Equiv.addRight c) g
theorem mean_unif_add' [AddGroup α] (c : α) (g : α → ℝ≥0∞) : avg (unif α) (fun a => g (c + a)) = avg (unif α) g :=
  mean_unif_equiv (Equiv.addLeft c) g
theorem mean_unif_sub' [AddGroup α] (c : α) (g : α → ℝ≥0∞) : avg (unif α) (fun a => g (a - c)) = avg (unif α) g :=
  mean_unif_equiv (Equiv.subRight c) g
theorem mean_unif_prod (g : α × β → ℝ≥0∞) :
    avg (unif (α × β)) g = avg (unif α) fun a => avg (unif β) fun b => g (a, b) := by
  simp only [mean_unif, Fintype.card_prod, Fintype.sum_prod_type, ← mul_sum]
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (card_ne_zero α)) (Or.inl (by simp)), mul_assoc]
theorem mean_unif_point (b : α) : avg (unif α) (fun a => if a = b then 1 else 0) = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [mean_point, PMF.uniformOfFintype_apply]
theorem mem_support_unif (a : α) : a ∈ (unif α).support := PMF.mem_support_uniformOfFintype a
end
theorem mean_unif_onto [Fintype α] [Fintype β] [AddGroup α] [AddGroup β] (f : α →+ β) (hf : Surjective f)
    (g : β → ℝ≥0∞) : avg (unif α) (fun a => g (f a)) = avg (unif β) g := by
  have h (c : β) : avg (unif α) (fun a => g (f a + c)) = avg (unif α) fun a => g (f a) := by
    obtain ⟨a, rfl⟩ := hf c
    simp only [← map_add]
    exact mean_unif_add a fun x => g (f x)
  rw [← mean_const (unif β) (avg _ fun a => g (f a)), ← mean_congr (unif β) fun c _ => h c, mean_comm]
  simp only [mean_unif_add', mean_const]
theorem each_unif [Fintype α] [Nonempty α] : ∀ n, each n (fun _ => unif α) = unif (Fin n → α)
  | 0 => ext_mean fun g => by
    rw [each, mean_pure', mean_congr _ fun a _ => congrArg g (Subsingleton.elim a Fin.elim0), mean_const]
  | n + 1 => ext_mean fun g => by
    rw [each, ← mean_unif_equiv (Fin.consEquiv fun _ => α), mean_unif_prod]
    simp only [each_unif n, mean_bind', mean_pure']
    rfl

end Moulin.Proof.Up
