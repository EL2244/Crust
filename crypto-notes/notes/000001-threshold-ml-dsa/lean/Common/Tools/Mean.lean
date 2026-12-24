import Common.Dist
/-! # Means and indicators

`mean p g` is the expectation of `g` under `p`, in `ℝ≥0∞`, so that no sum needs a proof of convergence. The
probability of an event `E` is `mean p fun a => ind (E a)`. -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {α β γ : Type} {n m : ℕ}

/-- The indicator of a proposition. -/
def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0

/-! ## Means -/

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
theorem mean_law_le {p p' : PMF α} {c : ℝ≥0∞} (h : ∀ a, p a ≤ c * p' a) (g : α → ℝ≥0∞) :
    mean p g ≤ c * mean p' g := by
  unfold mean; rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun a => (mul_le_mul_left (h a) _).trans (by rw [mul_assoc])
theorem mean_ind_true (p : PMF Prop) : mean p ind = p True := by
  unfold mean
  rw [tsum_eq_single True (fun b hb => by
    have : b = False := propext ⟨fun h => hb (propext ⟨fun _ => trivial, fun _ => h⟩), False.elim⟩
    subst this; simp [ind])]
  simp [ind]
theorem mean_ind_eq_zero (p : PMF α) (E : α → Prop) : mean p (fun a => ind (E a)) = 0 ↔ ∀ a ∈ p.support, ¬ E a := by
  unfold mean; rw [ENNReal.tsum_eq_zero]
  refine ⟨fun h a ha hE => ?_, fun h a => ?_⟩
  · have := h a; simp only [ind, hE, if_true, mul_one] at this; exact (PMF.mem_support_iff _ _).1 ha this
  · by_cases ha : a ∈ p.support
    · simp [ind, h a ha]
    · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
theorem ext_mean {p p' : PMF α} (h : ∀ g, mean p g = mean p' g) : p = p' := by
  ext b
  have hb := h fun x => if x = b then 1 else 0
  unfold mean at hb
  rw [tsum_eq_single b (fun a ha => by simp [ha]), tsum_eq_single b (fun a ha => by simp [ha])] at hb
  simpa using hb
theorem mean_unif_equiv [Fintype α] [Nonempty α] (e : α ≃ α) (g : α → ℝ≥0∞) :
    mean (unif α) (fun a => g (e a)) = mean (unif α) g := by
  unfold mean; simp only [PMF.uniformOfFintype_apply]
  exact e.tsum_eq (fun a => (Fintype.card α : ℝ≥0∞)⁻¹ * g a)
theorem mean_unif_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (g : α × β → ℝ≥0∞) :
    mean (unif (α × β)) g = mean (unif α) fun a => mean (unif β) fun b => g (a, b) := by
  unfold mean; simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_prod']; congr 1; funext a; congr 1; funext b
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), mul_assoc]
/-- A uniform value falls in a set of at most k values with chance at most k over the size of the type. -/
theorem mean_unif_set [Fintype α] [Nonempty α] (S : Set α) (k : ℕ) (h : S.encard ≤ k) :
    mean (unif α) (fun a => ind (a ∈ S)) ≤ k / Fintype.card α := by
  unfold mean; simp only [PMF.uniformOfFintype_apply, tsum_fintype, ind, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  refine mul_le_mul_left ?_ _
  have h2 : ((Finset.univ.filter fun a => a ∈ S).card : ℕ∞) ≤ k := by
    have : (Finset.univ.filter fun a => a ∈ S) = S.toFinite.toFinset := by ext; simp
    rw [this, Set.Finite.encard_eq_coe_toFinset_card] at *; exact h
  exact_mod_cast h2
theorem card_Dig : (Fintype.card Dig : ℝ≥0∞) = 2 ^ 512 := by
  have : Fintype.card Dig = 256 ^ 64 := by simp [Dig]
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem card_Seed : (Fintype.card Seed : ℝ≥0∞) = 2 ^ 384 := by
  have : Fintype.card Seed = 256 ^ 48 := by simp [Seed]
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem mean_unif_congr [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) (g : β → ℝ≥0∞) :
    mean (unif α) (fun a => g (e a)) = mean (unif β) g := by
  unfold mean; simp only [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  exact e.tsum_eq (fun b => (Fintype.card β : ℝ≥0∞)⁻¹ * g b)
/-- The first m bytes of a uniform answer fall in a set of at most k strings. -/
theorem mean_take_set (m : ℕ) (hm : m ≤ 256) (S : Set Bytes) (k : ℕ) (h : S.encard ≤ k) :
    mean (unif Out) (fun o => ind (take m o ∈ S)) ≤ k / 2 ^ (8 * m) := by
  have h256 : m + (256 - m) = 256 := by omega
  let e : (Fin m → Fin 256) × (Fin (256 - m) → Fin 256) ≃ Out :=
    (Fin.appendEquiv m (256 - m)).trans (Equiv.arrowCongr (finCongr h256) (Equiv.refl _))
  have hte : ∀ x, take m (e x) = List.ofFn x.1 := by
    intro x
    rw [take, ← Fin.ofFn_take_eq_take_ofFn hm]
    congr 1; funext i
    rw [Fin.take_apply]
    show Fin.append x.1 x.2 ((finCongr h256).symm (Fin.castLE hm i)) = x.1 i
    have : (finCongr h256).symm (Fin.castLE hm i) = Fin.castAdd (256 - m) i := by ext; simp
    rw [this]; exact Fin.append_left _ _ _
  rw [← mean_unif_congr e, mean_unif_prod]
  simp only [hte, mean_const]
  calc mean (unif (Fin m → Fin 256)) (fun a => ind (List.ofFn a ∈ S))
        ≤ k / Fintype.card (Fin m → Fin 256) := by
          refine mean_unif_set {a | List.ofFn a ∈ S} k (le_trans ?_ h)
          exact Set.encard_le_encard_of_injOn (fun a ha => ha) (List.ofFn_injective.injOn)
    _ = k / 2 ^ (8 * m) := by
          congr 1; simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
          rw [Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
@[simp] theorem ind_true : ind True = 1 := if_pos trivial
@[simp] theorem ind_false : ind False = 0 := if_neg id
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> simp
theorem ind_mono {p p' : Prop} (h : p → p') : ind p ≤ ind p' := by
  unfold ind; split_ifs with h1 h2 <;> simp_all
theorem ind_or_le (p p' : Prop) : ind (p ∨ p') ≤ ind p + ind p' := by
  unfold ind; split_ifs <;> simp_all
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem ind_ne_top (p : Prop) : ind p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one p)
theorem ind_congr {p p' : Prop} (h : p ↔ p') : ind p = ind p' := by rw [propext h]
theorem ind_and (p p' : Prop) : ind (p ∧ p') = ind p * ind p' := by
  unfold ind; by_cases p <;> by_cases p' <;> simp [*]
theorem ind_add_ind_not (p : Prop) : ind p + ind (¬ p) = 1 := by unfold ind; by_cases p <;> simp [*]
theorem ind_exists_mem_le {ι : Type} (s : Finset ι) (E : ι → Prop) : ind (∃ i ∈ s, E i) ≤ ∑ i ∈ s, ind (E i) := by
  by_cases h : ∃ i ∈ s, E i
  · obtain ⟨i, hi, e⟩ := h
    exact (ind_le_one _).trans ((ind_pos e).symm.le.trans (single_le_sum (f := fun i => ind (E i)) (fun _ _ => zero_le) hi))
  · simp [ind_neg h]
/-- One coordinate of independent draws may be drawn anew. -/
theorem mean_each_update (p : Fin n → PMF α) (i : Fin n) (g : (Fin n → α) → ℝ≥0∞) :
    mean (each n p) g = mean (p i) fun a => mean (each n p) fun v => g (update v i a) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have he : ∀ (h : (Fin (n + 1) → α) → ℝ≥0∞), mean (each (n + 1) p) h =
        mean (p 0) fun a => mean (each n fun j => p j.succ) fun w => h (Fin.cons a w) := fun h => by
      show mean ((p 0).bind fun a => (each n fun j => p j.succ).bind fun w => PMF.pure (Fin.cons a w)) h = _
      simp
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [he]
      simp only [he, Fin.update_cons_zero, mean_const]
    · rw [he]
      simp only [he]
      rw [mean_comm (p j.succ) (p 0)]
      refine congrArg _ (funext fun a => ?_)
      have := ih (fun k => p k.succ) j (fun w => g (Fin.cons a w))
      rw [this]
      simp only [Fin.cons_update]

/-! ## Probabilities of events -/

theorem mean_le_one (p : PMF α) {g : α → ℝ≥0∞} (h : ∀ a, g a ≤ 1) : mean p g ≤ 1 := mean_le p fun a _ => h a
theorem mean_ne_top (p : PMF α) {g : α → ℝ≥0∞} (h : ∀ a, g a ≤ 1) : mean p g ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one p h)
theorem mean_ind_le_one (p : PMF α) (E : α → Prop) : mean p (fun a => ind (E a)) ≤ 1 :=
  mean_le_one p fun _ => ind_le_one _
theorem mean_ind_ne_top (p : PMF α) (E : α → Prop) : mean p (fun a => ind (E a)) ≠ ⊤ :=
  mean_ne_top p fun _ => ind_le_one _
theorem le_mean (p : PMF α) {g : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, c ≤ g a) : c ≤ mean p g :=
  (mean_const p c).ge.trans (mean_mono p h)
theorem mean_mul_const (p : PMF α) (g : α → ℝ≥0∞) (c : ℝ≥0∞) : mean p (fun a => g a * c) = mean p g * c := by
  simp only [mul_comm _ c, mean_mul]
theorem mean_add_const (p : PMF α) (g : α → ℝ≥0∞) (c : ℝ≥0∞) : mean p (fun a => g a + c) = mean p g + c := by
  rw [mean_add, mean_const]
/-- The mean of an indicator is the probability of the event. -/
theorem mean_ind (p : PMF α) (E : α → Prop) : mean p (fun a => ind (E a)) = p.toOuterMeasure {a | E a} := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases h : E a <;> simp [ind, h, Set.indicator]
theorem mean_ind_eq (p : PMF α) (b : α) : mean p (fun a => ind (a = b)) = p b := by
  rw [mean_ind, ← PMF.toOuterMeasure_apply_singleton]; rfl
theorem mean_ind_mono (p : PMF α) {E E' : α → Prop} (h : ∀ a ∈ p.support, E a → E' a) :
    mean p (fun a => ind (E a)) ≤ mean p fun a => ind (E' a) := mean_mono p fun a ha => ind_mono (h a ha)
theorem mean_ind_add_not (p : PMF α) (E : α → Prop) :
    mean p (fun a => ind (E a)) + mean p (fun a => ind (¬ E a)) = 1 := by
  rw [← mean_add]; simp only [ind_add_ind_not, mean_const]
theorem mean_ind_or_le (p : PMF α) (E E' : α → Prop) :
    mean p (fun a => ind (E a ∨ E' a)) ≤ mean p (fun a => ind (E a)) + mean p fun a => ind (E' a) :=
  (mean_mono p fun _ _ => ind_or_le _ _).trans (mean_add ..).le
/-- The union bound. -/
theorem mean_ind_exists_le {ι : Type} (s : Finset ι) (p : PMF α) (E : ι → α → Prop) :
    mean p (fun a => ind (∃ i ∈ s, E i a)) ≤ ∑ i ∈ s, mean p fun a => ind (E i a) :=
  (mean_mono p fun _ _ => ind_exists_mem_le s _).trans (mean_sum ..).le
/-- A value of at most 1 that is at most `g'` off a bad event. -/
theorem mean_le_add_bad (p : PMF α) {g g' : α → ℝ≥0∞} {B : α → Prop} (h1 : ∀ a, g a ≤ 1)
    (h : ∀ a ∈ p.support, ¬ B a → g a ≤ g' a) : mean p g ≤ mean p g' + mean p fun a => ind (B a) := by
  rw [← mean_add]
  refine mean_mono p fun a ha => ?_
  by_cases b : B a
  · exact (h1 a).trans (ind_pos b ▸ le_add_self)
  · exact (h a ha b).trans le_self_add
/-- Markov's inequality. -/
theorem markov (p : PMF α) (g : α → ℝ≥0∞) (c : ℝ≥0∞) : c * mean p (fun a => ind (c ≤ g a)) ≤ mean p g := by
  rw [← mean_mul]
  refine mean_mono p fun a _ => ?_
  by_cases h : c ≤ g a
  · rwa [ind_pos h, mul_one]
  · simp [ind_neg h]
/-- Some point of the support reaches the mean. -/
theorem exists_mean_le (p : PMF α) (g : α → ℝ≥0∞) {c : ℝ≥0∞} (h : c < mean p g) : ∃ a ∈ p.support, c < g a := by
  by_contra hn
  push Not at hn
  exact absurd (mean_le p hn) (not_le.2 h)
/-- A value whose masses are at most `ε` falls in a set of at most `k` values with probability at most `k ε`. -/
theorem mean_ind_mem_le (p : PMF α) {ε : ℝ≥0∞} (hp : ∀ a, p a ≤ ε) (S : Set α) (k : ℕ) (h : S.encard ≤ k) :
    mean p (fun a => ind (a ∈ S)) ≤ k * ε := by
  have hf : S.Finite := Set.finite_of_encard_le_coe h
  have hc : hf.toFinset.card ≤ k := by
    rw [hf.encard_eq_coe_toFinset_card] at h; exact_mod_cast h
  calc mean p (fun a => ind (a ∈ S)) = mean p (fun a => ind (∃ b ∈ hf.toFinset, a = b)) := by simp
    _ ≤ ∑ b ∈ hf.toFinset, mean p fun a => ind (a = b) := mean_ind_exists_le ..
    _ ≤ ∑ _b ∈ hf.toFinset, ε := sum_le_sum fun b _ => (mean_ind_eq p b).le.trans (hp b)
    _ ≤ k * ε := by rw [sum_const, nsmul_eq_mul]; gcongr
theorem mean_unif [Fintype α] [Nonempty α] (g : α → ℝ≥0∞) : mean (unif α) g = (∑ a, g a) / Fintype.card α := by
  unfold mean
  simp only [PMF.uniformOfFintype_apply, tsum_fintype, ← mul_sum]
  rw [mul_comm, div_eq_mul_inv]
theorem unif_apply [Fintype α] [Nonempty α] (a : α) : unif α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  PMF.uniformOfFintype_apply a
/-- A bijection keeps the uniform distribution. -/
theorem unif_map_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) : (unif α).map e = unif β :=
  ext_mean fun g => by rw [mean_map, mean_unif_congr]
/-- A uniform mask hides what it is added to. -/
theorem unif_map_add [Fintype α] [AddGroup α] (a : α) : (unif α).map (a + ·) = unif α :=
  unif_map_equiv (Equiv.addLeft a)
theorem unif_map_sub [Fintype α] [AddGroup α] (a : α) : (unif α).map (a - ·) = unif α :=
  unif_map_equiv (Equiv.subLeft a)
theorem unif_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    unif (α × β) = (unif α).bind fun a => (unif β).map (a, ·) :=
  ext_mean fun g => by simp only [mean_unif_prod, mean_bind, mean_map]

/-! ## From `ℝ≥0∞` to real numbers -/

theorem toReal_le_add {a b e : ℝ≥0∞} (hb : b ≠ ⊤) (he : e ≠ ⊤) (h : a ≤ b + e) : a.toReal ≤ b.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb he]; exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, he⟩) h
theorem toReal_le_mul_add {a b k e : ℝ≥0∞} (hb : b ≠ ⊤) (hk : k ≠ ⊤) (he : e ≠ ⊤) (h : a ≤ k * b + e) :
    a.toReal ≤ k.toReal * b.toReal + e.toReal := by
  rw [← ENNReal.toReal_mul]; exact toReal_le_add (ENNReal.mul_ne_top hk hb) he h
theorem toReal_le_add_ofReal {a b : ℝ≥0∞} {e : ℝ} (hb : b ≠ ⊤) (he : 0 ≤ e) (h : a ≤ b + .ofReal e) :
    a.toReal ≤ b.toReal + e := by
  simpa [ENNReal.toReal_ofReal he] using toReal_le_add hb ENNReal.ofReal_ne_top h
end Common
