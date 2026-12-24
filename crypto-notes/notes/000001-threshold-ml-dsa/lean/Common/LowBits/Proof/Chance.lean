import Common.LowBits.Proof.Plan
/-! # Rules for probabilities of events -/
noncomputable section
namespace Common.LowBits
open Classical Finset
open scoped BigOperators ENNReal
variable {α β ι : Type} {p : PMF α} {E F : α → Prop} {r : ℝ}

theorem outer_le_one (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x
theorem outer_ne_top (p : PMF α) (s : Set α) : p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one p s)
theorem ofReal_chance (p : PMF α) (E : α → Prop) : ENNReal.ofReal (chance p E) = p.toOuterMeasure {x | E x} :=
  ENNReal.ofReal_toReal (outer_ne_top _ _)

theorem chance_nonneg (p : PMF α) (E : α → Prop) : 0 ≤ chance p E := ENNReal.toReal_nonneg
theorem chance_le_one (p : PMF α) (E : α → Prop) : chance p E ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using outer_le_one p _)
theorem chance_le_iff (hr : 0 ≤ r) : chance p E ≤ r ↔ p.toOuterMeasure {x | E x} ≤ ENNReal.ofReal r :=
  (ENNReal.le_ofReal_iff_toReal_le (outer_ne_top _ _) hr).symm
theorem le_chance_iff : r ≤ chance p E ↔ ENNReal.ofReal r ≤ p.toOuterMeasure {x | E x} :=
  (ENNReal.ofReal_le_iff_le_toReal (outer_ne_top _ _)).symm

/-- An event that implies another on the support is at most as likely. -/
theorem chance_mono (h : ∀ x ∈ p.support, E x → F x) : chance p E ≤ chance p F :=
  ENNReal.toReal_mono (outer_ne_top _ _) (p.toOuterMeasure_mono fun x hx => h x hx.2 hx.1)
theorem chance_congr (h : ∀ x ∈ p.support, (E x ↔ F x)) : chance p E = chance p F :=
  le_antisymm (chance_mono fun x hx => (h x hx).1) (chance_mono fun x hx => (h x hx).2)
theorem chance_false (p : PMF α) : chance p (fun _ => False) = 0 := by simp [chance]
theorem chance_true (p : PMF α) : chance p (fun _ => True) = 1 := by
  simp [chance, PMF.toOuterMeasure_apply]
theorem chance_eq_zero (h : ∀ x ∈ p.support, ¬ E x) : chance p E = 0 :=
  (chance_congr fun x hx => iff_false_intro (h x hx)).trans (chance_false p)
theorem chance_eq_one (h : ∀ x ∈ p.support, E x) : chance p E = 1 :=
  (chance_congr fun x hx => iff_true_intro (h x hx)).trans (chance_true p)

/-- An event splits into its parts inside and outside another. -/
theorem chance_split (p : PMF α) (E F : α → Prop) :
    chance p E = chance p (fun x => E x ∧ F x) + chance p fun x => E x ∧ ¬ F x := by
  unfold chance
  rw [← ENNReal.toReal_add (outer_ne_top _ _) (outer_ne_top _ _)]
  congr 1
  simp only [PMF.toOuterMeasure_apply]
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun x => ?_
  by_cases h : E x <;> by_cases h' : F x <;> simp [Set.indicator, h, h']
theorem chance_not (p : PMF α) (E : α → Prop) : chance p (fun x => ¬ E x) = 1 - chance p E := by
  have := chance_split p (fun _ => True) E
  simp only [true_and, chance_true] at this
  linarith
theorem chance_or_le (p : PMF α) (E F : α → Prop) : chance p (fun x => E x ∨ F x) ≤ chance p E + chance p F := by
  rw [chance_split p _ E]
  exact add_le_add (chance_mono fun _ _ h => h.2) (chance_mono fun _ _ h => h.1.resolve_left h.2)
theorem chance_le_add (p : PMF α) (E F : α → Prop) : chance p E ≤ chance p (fun x => E x ∧ ¬ F x) + chance p F := by
  rw [chance_split p E F, add_comm]
  exact add_le_add le_rfl (chance_mono fun _ _ h => h.2)
/-- The union bound. -/
theorem chance_exists_mem_le (p : PMF α) (s : Finset ι) (G : ι → α → Prop) :
    chance p (fun x => ∃ i ∈ s, G i x) ≤ ∑ i ∈ s, chance p (G i) := by
  induction s using Finset.induction_on with
  | empty => simp [chance_false]
  | insert a s ha ih =>
    rw [sum_insert ha]
    simp only [exists_mem_insert]
    exact (chance_or_le p _ _).trans (add_le_add le_rfl ih)
theorem chance_exists_le [Fintype ι] (p : PMF α) (G : ι → α → Prop) :
    chance p (fun x => ∃ i, G i x) ≤ ∑ i, chance p (G i) := by
  simpa using chance_exists_mem_le p univ G

theorem chance_pure (a : α) (E : α → Prop) : chance (PMF.pure a) E = if E a then 1 else 0 := by
  unfold chance
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases h : E a <;> simp [h]
theorem chance_map (p : PMF α) (f : α → β) (G : β → Prop) : chance (p.map f) G = chance p fun x => G (f x) := by
  unfold chance
  rw [PMF.toOuterMeasure_map_apply]
  rfl
/-- The mass of `True` under a distribution on propositions. -/
theorem toReal_apply_true (p : PMF Prop) : (p True).toReal = chance p fun x => x := by
  unfold chance
  rw [← PMF.toOuterMeasure_apply_singleton]
  congr 2
  ext x
  simp
theorem chance_bind (p : PMF α) (f : α → PMF β) (G : β → Prop) :
    chance (p.bind f) G = ∑' a, (p a).toReal * chance (f a) G := by
  unfold chance
  rw [PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq fun a =>
    ENNReal.mul_ne_top (p.apply_ne_top a) (outer_ne_top _ _)]
  simp only [ENNReal.toReal_mul]
theorem chance_bind_mono {γ : Type} {f : α → PMF β} {g : α → PMF γ} {G : β → Prop} {G' : γ → Prop}
    (h : ∀ a ∈ p.support, chance (f a) G ≤ chance (g a) G') : chance (p.bind f) G ≤ chance (p.bind g) G' := by
  refine ENNReal.toReal_mono (outer_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · exact mul_le_mul_right ((ENNReal.toReal_le_toReal (outer_ne_top _ _) (outer_ne_top _ _)).1 (h a ha)) _
theorem chance_bind_congr {γ : Type} {f : α → PMF β} {g : α → PMF γ} {G : β → Prop} {G' : γ → Prop}
    (h : ∀ a ∈ p.support, chance (f a) G = chance (g a) G') : chance (p.bind f) G = chance (p.bind g) G' :=
  le_antisymm (chance_bind_mono fun a ha => (h a ha).le) (chance_bind_mono fun a ha => (h a ha).ge)
/-- An affine bound on each branch is a bound on the whole. -/
theorem chance_bind_affine {γ : Type} {f : α → PMF β} {g : α → PMF γ} {G : β → Prop} {G' : γ → Prop} {c d : ℝ}
    (h : ∀ a ∈ p.support, chance (f a) G ≤ c * chance (g a) G' + d) :
    chance (p.bind f) G ≤ c * chance (p.bind g) G' + d := by
  have hp : HasSum (fun a => (p a).toReal) 1 := by
    have := ENNReal.hasSum_toReal (f := p) (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
    rwa [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] at this
  have sm {δ : Type} (k : α → PMF δ) (K : δ → Prop) : Summable fun a => (p a).toReal * chance (k a) K :=
    hp.summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (chance_nonneg _ _)) fun a =>
      mul_le_of_le_one_right ENNReal.toReal_nonneg (chance_le_one _ _)
  have hs : HasSum (fun a => c * ((p a).toReal * chance (g a) G') + (p a).toReal * d)
      (c * chance (p.bind g) G' + d) := by
    have := ((sm g G').hasSum.mul_left c).add (hp.mul_right d)
    rwa [one_mul, ← chance_bind] at this
  rw [chance_bind, ← hs.tsum_eq]
  refine (sm f G).tsum_le_tsum (fun a => ?_) hs.summable
  by_cases ha : p a = 0
  · simp [ha]
  · nlinarith [mul_le_mul_of_nonneg_left (h a ha) (ENNReal.toReal_nonneg (a := p a))]
theorem chance_bind_le {f : α → PMF β} {G : β → Prop} (h : ∀ a ∈ p.support, chance (f a) G ≤ r) :
    chance (p.bind f) G ≤ r := by
  simpa using chance_bind_affine (g := f) (G' := G) (c := 0) (d := r) (by simpa using h)
theorem le_chance_bind {f : α → PMF β} {G : β → Prop} (h : ∀ a ∈ p.support, r ≤ chance (f a) G) :
    r ≤ chance (p.bind f) G := by
  have := chance_bind_le (p := p) (f := f) (G := fun x => ¬ G x) (r := 1 - r) fun a ha => by
    rw [chance_not]; linarith [h a ha]
  rw [chance_not] at this
  linarith
/-- A bound that holds off a bad event of the first draw. -/
theorem chance_bind_le_bad {f : α → PMF β} {G : β → Prop} (hr : 0 ≤ r)
    (h : ∀ a ∈ p.support, ¬ E a → chance (f a) G ≤ r) : chance (p.bind f) G ≤ chance p E + r := by
  have := chance_bind_affine (p := p) (f := f) (g := PMF.pure) (G := G) (G' := E) (c := 1) (d := r) fun a ha => by
    rw [chance_pure]
    split_ifs with hE
    · linarith [chance_le_one (f a) G]
    · linarith [h a ha hE]
  rwa [PMF.bind_pure, one_mul] at this
/-- Markov's inequality for the chance on each branch. -/
theorem chance_markov (p : PMF α) (f : α → PMF β) (G : β → Prop) (hr : 0 < r) :
    chance p (fun a => r < chance (f a) G) ≤ chance (p.bind f) G / r := by
  have := chance_bind_affine (p := p) (f := PMF.pure) (g := f) (G := fun a => r < chance (f a) G) (G' := G)
    (c := 1 / r) (d := 0) fun a _ => by
    rw [chance_pure, add_zero, one_div_mul_eq_div]
    split_ifs with hE
    · exact (one_le_div hr).2 hE.le
    · exact div_nonneg (chance_nonneg _ _) hr.le
  rwa [PMF.bind_pure, add_zero, one_div_mul_eq_div] at this
theorem chance_unif_bind [Fintype α] [Nonempty α] (f : α → PMF β) (G : β → Prop) :
    chance ((unif α).bind f) G = 𝔼 a, chance (f a) G := by
  rw [chance_bind, tsum_fintype, expect_eq_sum_div_card, card_univ, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
theorem chance_unif [Fintype α] [Nonempty α] (E : α → Prop) : chance (unif α) E = 𝔼 a, if E a then (1 : ℝ) else 0 := by
  rw [← PMF.bind_pure (unif α), chance_unif_bind]
  simp only [chance_pure]

/-! ## Independent draws -/
theorem each_zero (f : Fin 0 → PMF α) : each 0 f = PMF.pure Fin.elim0 := rfl
theorem each_succ {n : ℕ} (f : Fin (n + 1) → PMF α) :
    each (n + 1) f = (f 0).bind fun a => (each n fun i => f i.succ).map (Fin.cons a) := rfl
theorem mem_support_each {n : ℕ} {f : Fin n → PMF α} {v : Fin n → α} :
    v ∈ (each n f).support ↔ ∀ i, v i ∈ (f i).support := by
  induction n with
  | zero => simp [each_zero, Subsingleton.elim v Fin.elim0]
  | succ n ih =>
    rw [each_succ, Fin.forall_fin_succ]
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    constructor
    · rintro ⟨a, ha, w, hw, rfl⟩
      exact ⟨ha, ih.1 hw⟩
    · exact fun h => ⟨v 0, h.1, Fin.tail v, ih.2 h.2, Fin.cons_self_tail v⟩
/-- A map applied to each draw. -/
theorem each_map {n : ℕ} (f : Fin n → PMF α) (g : α → β) :
    each n (fun i => (f i).map g) = (each n f).map fun v i => g (v i) := by
  induction n with
  | zero => rw [each_zero, each_zero, PMF.pure_map]; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    rw [each_succ, each_succ, ih, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    simp only [Function.comp, PMF.map_comp]
    congr 1
    funext v i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
end Common.LowBits
