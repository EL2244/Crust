import Common.Dist
import Common.Regularity.Proof.Ring
import Moulin.Proof.Circuit.Base1
open Common
noncomputable section
namespace Moulin.Base
open Classical Finset Function
open scoped ENNReal
variable {α β γ : Type}

@[simp] theorem mean_pure (a : α) (g : α → ℝ≥0∞) : mean (PMF.pure a) g = g a := by
  unfold mean; rw [tsum_eq_single a (fun b hb => by simp [PMF.pure_apply, hb])]; simp
@[simp] theorem mean_pure' (a : α) (g : α → ℝ≥0∞) : mean (pure a) g = g a := mean_pure a g
@[simp] theorem mean_bind (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    mean (p.bind f) g = mean p fun a => mean (f a) g := by
  unfold mean
  simp only [PMF.bind_apply, ENNReal.tsum_mul_right.symm, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
@[simp] theorem mean_bind' (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    mean (p >>= f) g = mean p fun a => mean (f a) g := mean_bind p f g
@[simp] theorem mean_map (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) : mean (p.map f) g = mean p fun a => g (f a) := by
  rw [PMF.map, mean_bind]; simp
@[simp] theorem mean_map' (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) : mean (f <$> p) g = mean p fun a => g (f a) :=
  mean_map p f g
@[simp] theorem mean_const (p : PMF α) (c : ℝ≥0∞) : mean p (fun _ => c) = c := by
  unfold mean; rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem mean_comm (p : PMF α) (p' : PMF β) (g : α → β → ℝ≥0∞) :
    mean p (fun a => mean p' fun b => g a b) = mean p' fun b => mean p fun a => g a b := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; funext b; congr 1; funext a; ring
theorem mean_mono (p : PMF α) {g g' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, g a ≤ g' a) : mean p g ≤ mean p g' := by
  unfold mean
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) zero_le
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
theorem mean_congr (p : PMF α) {g g' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, g a = g' a) : mean p g = mean p g' :=
  le_antisymm (mean_mono p fun a ha => (h a ha).le) (mean_mono p fun a ha => (h a ha).ge)
theorem mean_add (p : PMF α) (g g' : α → ℝ≥0∞) : mean p (fun a => g a + g' a) = mean p g + mean p g' := by
  unfold mean; simp only [mul_add]; exact ENNReal.tsum_add
theorem mean_mul (p : PMF α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) : mean p (fun a => c * g a) = c * mean p g := by
  unfold mean; rw [← ENNReal.tsum_mul_left]; congr 1; funext a; ring
theorem mean_sum {ι : Type} (s : Finset ι) (p : PMF α) (g : ι → α → ℝ≥0∞) :
    mean p (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, mean p (g i) := by
  unfold mean; simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem mean_le (p : PMF α) {g : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, g a ≤ c) : mean p g ≤ c :=
  (mean_mono p (g' := fun _ => c) h).trans (mean_const p c).le
theorem mean_le_one (p : PMF α) {g : α → ℝ≥0∞} (h : ∀ a, g a ≤ 1) : mean p g ≤ 1 := mean_le p fun a _ => h a
theorem le_mean (p : PMF α) {g : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, c ≤ g a) : c ≤ mean p g :=
  (mean_const p c).ge.trans (mean_mono p h)
theorem mean_point (p : PMF α) (b : α) : mean p (fun a => if a = b then 1 else 0) = p b := by
  unfold mean; rw [tsum_eq_single b (fun a ha => by simp [ha])]; simp
theorem ext_mean {p p' : PMF α} (h : ∀ g, mean p g = mean p' g) : p = p' := by
  ext b; rw [← mean_point p b, ← mean_point p' b, h]
theorem mean_eq_zero_iff (p : PMF α) (g : α → ℝ≥0∞) : mean p g = 0 ↔ ∀ a ∈ p.support, g a = 0 := by
  unfold mean; rw [ENNReal.tsum_eq_zero]
  refine ⟨fun h a ha => ?_, fun h a => ?_⟩
  · rcases mul_eq_zero.1 (h a) with h0 | h0
    · exact absurd h0 ((PMF.mem_support_iff _ _).1 ha)
    · exact h0
  · by_cases ha : a ∈ p.support
    · rw [h a ha, mul_zero]
    · rw [PMF.mem_support_iff, not_not] at ha; rw [ha, zero_mul]

section
variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
theorem mean_flat_equiv (e : α ≃ β) (g : β → ℝ≥0∞) : mean (unif α) (fun a => g (e a)) = mean (unif β) g := by
  unfold mean; simp only [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  exact e.tsum_eq (fun b => (Fintype.card β : ℝ≥0∞)⁻¹ * g b)
theorem flat_map_equiv (e : α ≃ β) : (unif α).map e = unif β :=
  ext_mean fun g => by rw [mean_map, mean_flat_equiv]
theorem mean_flat_perm (e : α ≃ α) (g : α → ℝ≥0∞) : mean (unif α) (fun a => g (e a)) = mean (unif α) g :=
  mean_flat_equiv e g
theorem mean_flat_add [AddGroup α] (c : α) (g : α → ℝ≥0∞) : mean (unif α) (fun a => g (a + c)) = mean (unif α) g :=
  mean_flat_equiv (Equiv.addRight c) g
theorem mean_flat_add' [AddGroup α] (c : α) (g : α → ℝ≥0∞) : mean (unif α) (fun a => g (c + a)) = mean (unif α) g :=
  mean_flat_equiv (Equiv.addLeft c) g
theorem mean_flat_prod (g : α × β → ℝ≥0∞) :
    mean (unif (α × β)) g = mean (unif α) fun a => mean (unif β) fun b => g (a, b) := by
  unfold mean; simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_prod']; congr 1; funext a; congr 1; funext b
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), mul_assoc]
theorem flat_prod : unif (α × β) = (unif α).bind fun a => (unif β).map fun b => (a, b) :=
  ext_mean fun g => by rw [mean_flat_prod, mean_bind]; simp
end
theorem mean_flat_update {ι : Type} [Fintype ι] [Fintype α] [Nonempty α] (i : ι) (g : (ι → α) → ℝ≥0∞) :
    mean (unif (ι → α)) g = mean (unif (ι → α)) fun v => mean (unif α) fun a => g (update v i a) := by
  let e : (ι → α) × α ≃ (ι → α) × α := Involutive.toPerm (fun x => (update x.1 i x.2, x.1 i)) fun x => by simp
  have := mean_flat_equiv e fun x => g x.1
  simp only [mean_flat_prod, mean_const] at this
  exact this.symm
theorem mean_eq_flat_of_shift [Fintype α] [AddGroup α] (p : PMF α) (g : α → ℝ≥0∞)
    (h : ∀ c, mean p (fun a => g (a + c)) = mean p g) : mean p g = mean (unif α) g := by
  rw [← mean_const (unif α) (mean p g), ← mean_congr (unif α) fun c _ => h c, mean_comm]
  simp only [mean_flat_add', mean_const]
theorem mean_flat_onto [Fintype α] [Fintype β] [AddGroup α] [AddGroup β] (f : α →+ β) (hf : Surjective f)
    (g : β → ℝ≥0∞) : mean (unif α) (fun a => g (f a)) = mean (unif β) g := by
  rw [← mean_map, mean_eq_flat_of_shift]
  intro c
  obtain ⟨a, rfl⟩ := hf c
  simp only [mean_map, ← map_add]
  exact mean_flat_add a fun x => g (f x)
theorem flat_map_onto [Fintype α] [Fintype β] [AddGroup α] [AddGroup β] (f : α →+ β) (hf : Surjective f) :
    (unif α).map f = unif β := ext_mean fun g => by rw [mean_map, mean_flat_onto f hf]
theorem mean_flat_point [Fintype α] [Nonempty α] (b : α) :
    mean (unif α) (fun a => if a = b then 1 else 0) = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [mean_point, PMF.uniformOfFintype_apply]
theorem mem_support_flat [Fintype α] [Nonempty α] (a : α) : a ∈ (unif α).support := PMF.mem_support_uniformOfFintype a
end Moulin.Base
