import Quantum.Extract.Proof.InductionBase
/-! # Gentle

The run that measures at each extraction holds a family of vectors a g, one for each list g of answers. The run that
never measures holds one vector ψ. The distance is that of a g to the part of ψ on the databases with the label g. An
extraction keeps it, and a query adds the norm of a commutator. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract.Induct
open Classical Common Matrix Function Textbook Reset
open scoped ENNReal
variable {C T Q Y α σ G ι : Type} {R : Q → Type} {S : Regs}

/-- The inequality of Leaf between chances x and y, with masses u and w and an error e. -/
def Ineq (K L a b a' b' x y u w e : ℝ≥0∞) : Prop := x + (a * u + b * w) ≤ K * y + (a' * u + b' * w) + L * e
section
variable {K L a b a' b' : ℝ≥0∞}
theorem Ineq.sum [Fintype ι] {x y u w e : ι → ℝ≥0∞} (h : ∀ i, Ineq K L a b a' b' (x i) (y i) (u i) (w i) (e i)) :
    Ineq K L a b a' b' (∑ i, x i) (∑ i, y i) (∑ i, u i) (∑ i, w i) (∑ i, e i) := by
  unfold Ineq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i
theorem Ineq.mean (p : PMF ι) {x y : ι → ℝ≥0∞} {u w e} (h : ∀ i ∈ p.support, Ineq K L a b a' b' (x i) (y i) u w e) :
    Ineq K L a b a' b' (∑' i, p i * x i) (∑' i, p i * y i) u w e := by
  unfold Ineq
  rw [← psum_const p (a * u + b * w), ← psum_const p (a' * u + b' * w), ← psum_const p e]
  simp only [← wsum_add, ← wsum_mul]
  exact wsum_le h
theorem Ineq.more {x y u w e e'} (h : Ineq K L a b a' b' x y u w e) (l : e ≤ e') : Ineq K L a b a' b' x y u w e' :=
  h.trans (add_le_add_right (mul_le_mul_right l _) _)
/-- The inequality in both directions. -/
def Both (K L a b a' b' x y u w e : ℝ≥0∞) : Prop := Ineq K L a b a' b' x y u w e ∧ Ineq K L a b a' b' y x w u e
theorem Both.sum [Fintype ι] {x y u w e : ι → ℝ≥0∞} (h : ∀ i, Both K L a b a' b' (x i) (y i) (u i) (w i) (e i)) :
    Both K L a b a' b' (∑ i, x i) (∑ i, y i) (∑ i, u i) (∑ i, w i) (∑ i, e i) := ⟨.sum fun i => (h i).1, .sum fun i => (h i).2⟩
theorem Both.mean (p : PMF ι) {x y : ι → ℝ≥0∞} {u w e} (h : ∀ i ∈ p.support, Both K L a b a' b' (x i) (y i) u w e) :
    Both K L a b a' b' (∑' i, p i * x i) (∑' i, p i * y i) u w e := ⟨.mean p fun i hi => (h i hi).1, .mean p fun i hi => (h i hi).2⟩
theorem Both.more {x y u w e e'} (h : Both K L a b a' b' x y u w e) (l : e ≤ e') : Both K L a b a' b' x y u w e' :=
  ⟨h.1.more l, h.2.more l⟩
end
theorem sum_wsum [Fintype G] (w : ι → ℝ≥0∞) (F : G → ι → ℝ≥0∞) : ∑ g, ∑' b, w b * F g b = ∑' b, w b * ∑ g, F g b := by
  simp only [Finset.mul_sum]; exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
theorem sum_M [Fintype ι] (φ : ι → S.Basis → ℂ) : ∑ i, M (φ i) = .ofReal (∑ i, mass (φ i)) :=
  (ENNReal.ofReal_sum_of_nonneg fun _ _ => mass_nonneg _).symm

variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T)
/-- The label reads a cell only where its value has one of the listed marks. -/
def Sees (E : List T) (lab : DB C Y → G) : Prop :=
  ∀ c (D : DB C Y) y, (¬ ∃ τ ∈ E, mark c y = τ) → lab (update D c (some y)) = lab (update D c none)
theorem Sees.reads {E : List T} {lab : DB C Y → G} (h : Sees mark E lab) {γ : ℝ} (rare : Rare mark γ) {l : ℕ} (hl : E.length ≤ l) :
    Reads lab (l * γ) := fun c => ⟨_, (share_le_sum E _ fun τ _ => rare.2 c τ).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) rare.1), h c⟩
theorem Sees.more {E : List T} {lab : DB C Y → G} (h : Sees mark E lab) (τ : T) :
    Sees mark (τ :: E) fun D => (lab D, first mark τ D) := fun c D y n => by
  refine Prod.ext (h c D y fun ⟨τ', a, b⟩ => n ⟨τ', List.mem_cons_of_mem _ a, b⟩) (congrArg Finset.min (Finset.filter_congr fun c' _ => ?_))
  by_cases e : c' = c
  · subst e
    simpa using fun e => n ⟨τ, List.mem_cons_self, e⟩
  · simp only [update_of_ne e]
/-- The squared distance of the family to the parts of ψ. -/
def dist [Fintype G] (lab : DB C Y → G) (a : G → (regs S C Y).Basis → ℂ) (ψ : (regs S C Y).Basis → ℂ) : ℝ :=
  ∑ g, mass (a g - pj (lab · = g) ψ)
theorem dist_nonneg [Fintype G] (lab : DB C Y → G) (a : G → (regs S C Y).Basis → ℂ) (ψ) : 0 ≤ dist lab a ψ :=
  Finset.sum_nonneg fun _ _ => mass_nonneg _
/-- A step whose branches keep the norm moves the distance by the commutator at most. -/
theorem dist_step [Fintype G] [Fintype ι] (lab : DB C Y → G) (a : G → (regs S C Y).Basis → ℂ) (ψ)
    (U : ι → Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ) (hU : ∀ φ, ∑ i, mass (U i *ᵥ φ) = mass φ) :
    √(∑ i, dist lab (fun g => U i *ᵥ a g) (U i *ᵥ ψ)) ≤ √(dist lab a ψ) +
      √(∑ g, ∑ i, mass (U i *ᵥ pj (lab · = g) ψ - pj (lab · = g) (U i *ᵥ ψ))) := by
  have := sqrt_sum_mass_add_le Finset.univ (fun p : G × ι => U p.2 *ᵥ (a p.1 - pj (lab · = p.1) ψ))
    fun p => U p.2 *ᵥ pj (lab · = p.1) ψ - pj (lab · = p.1) (U p.2 *ᵥ ψ)
  simp only [Fintype.sum_prod_type, hU] at this
  simp only [mulVec_sub, sub_add_sub_cancel] at this
  unfold dist
  rwa [Finset.sum_comm]

theorem gentle_run (pass : Pass) {K L₀ a₁ b₁ a₂ b₂ : ℝ≥0∞} (leaf : Leaf (regs S C Y) K L₀ a₁ b₁ a₂ b₂) {γ : ℝ} (rare : Rare mark γ)
    (l : ℕ) {ok} (host : (x : Q) → σ → PMF (R x × σ)) (val) {φ : α × σ → ℝ≥0∞} (hφ : ∀ y, φ y ≤ 1) (t : Player S C T Y R α) :
    ∀ {q d h q' d' l' : ℕ} (G : Type) [Fintype G] (lab : DB C Y → G) E L (a : G → (regs S C Y).Basis → ℂ) ψ s,
    t.Caps (· matches .hash _) ok q d h → t.Caps (· matches .extract _) ok q' d' l' → Blind t → Sees mark E lab →
    E.length + l' ≤ l → Both K L₀ a₁ b₁ a₂ b₂ (∑ g, (compress mark t L).form host val φ (a g) s)
      ((compress mark (skip t) L).form host val φ ψ s) (.ofReal (∑ g, mass (a g))) (.ofReal (mass ψ))
      (.ofReal ((√(dist lab a ψ) + (q + h) * (8 * √(l * γ)) * √(mass ψ)) ^ 2)) := by
  set κ := 8 * √(l * γ)
  have hκ : 0 ≤ κ := by positivity
  have split {G ι : Type} [Fintype G] [Fintype ι] (lab : DB C Y → G) (a : G → (regs S C Y).Basis → ℂ) (ψ)
      (U : ι → Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ) (hU : ∀ φ, ∑ i, mass (U i *ᵥ φ) = mass φ) {x y : ι → ℝ≥0∞}
      {r c Z : ℝ} (hr : 0 ≤ r) (hc : √(∑ g, ∑ i, mass (U i *ᵥ pj (lab · = g) ψ - pj (lab · = g) (U i *ᵥ ψ))) ≤ c)
      (hZ : √(dist lab a ψ) + c + r * √(mass ψ) ≤ Z)
      (h : ∀ i, Both K L₀ a₁ b₁ a₂ b₂ (x i) (y i) (.ofReal (∑ g, mass (U i *ᵥ a g))) (.ofReal (mass (U i *ᵥ ψ)))
        (.ofReal ((√(dist lab (fun g => U i *ᵥ a g) (U i *ᵥ ψ)) + r * √(mass (U i *ᵥ ψ))) ^ 2))) :
      Both K L₀ a₁ b₁ a₂ b₂ (∑ i, x i) (∑ i, y i) (.ofReal (∑ g, mass (a g))) (.ofReal (mass ψ)) (.ofReal (Z ^ 2)) := by
    have := Both.sum h
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mass_nonneg _, Finset.sum_comm,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => mass_nonneg _, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _] at this
    simp only [hU] at this
    have step := (dist_step lab a ψ U hU).trans (add_le_add_right hc _)
    exact this.more (ENNReal.ofReal_le_ofReal ((sum_sq_le _ _ (fun _ => dist_nonneg _ _ _) (fun _ => mass_nonneg _) hr step
      (hU ψ)).trans (pow_le_pow_left₀ (add_nonneg ((Real.sqrt_nonneg _).trans step) (by positivity)) hZ 2)))
  induction t with
  | ret y =>
    intro q d h q' d' l' G _ lab E L a ψ s _ _ _ _ _
    have := Both.sum (K := K) (L := L₀) (a := a₁) (b := b₁) (a' := a₂) (b' := b₂) (x := fun g => φ (y, s) * M (a g))
      (y := fun g => φ (y, s) * M (pj (lab · = g) ψ)) (u := fun g => M (a g)) (w := fun g => M (pj (lab · = g) ψ))
      (e := fun g => M (a g - pj (lab · = g) ψ)) fun g => ⟨leaf.2 _ (hφ _) _ _, by
        have := leaf.2 _ (hφ (y, s)) (pj (lab · = g) ψ) (a g)
        rwa [show M (pj (lab · = g) ψ - a g) = M (a g - pj (lab · = g) ψ) by unfold M; rw [mass_sub_comm]] at this⟩
    rw [← Finset.mul_sum (f := fun g => M (pj (lab · = g) ψ))] at this
    simp only [sum_M, sum_mass_pj] at this
    refine Both.more this (ENNReal.ofReal_le_ofReal ((Real.sq_sqrt (dist_nonneg lab a ψ)).symm.le.trans ?_))
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) 2
  | draw p k ih =>
    intro q d h q' d' l' G _ lab E L a ψ s c1 c2 bl sees len
    simp only [skip, compress, Tree.form, sum_wsum]
    exact .mean p fun x hx => ih x G lab E L a ψ s (c1 x hx) (c2 x hx) (bl x) sees len
  | ask x k ih =>
    intro q d h q' d' l' G _ lab E L a ψ s c1 c2 bl sees len
    cases x with
    | other x =>
      simp only [skip, compress, Tree.form, sum_wsum]
      exact .mean (host x s) fun r _ => ih r.1 G lab E L a ψ r.2 (c1.2 _) (c2.2 _) (bl _) sees len
    | hash c =>
      obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h from c1.1)
      simp only [skip, compress, form_measuring]
      rw [Finset.sum_comm]
      refine split lab a ψ (look L c) (sum_mass_look L c) (by positivity)
        ((pass C T Q Y G R S lab _ L ψ (sees.reads mark rare (l := l) (by omega))).2 c) (le_of_eq ?_)
        fun v => ih _ G lab E _ _ _ s (c1.2 _) (c2.2 _) (bl _) sees len
      simp only [κ]; push_cast; simp; ring
    | extract τ =>
      obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l' from c2.1)
      simp only [skip, compress, form_measuring, bl.1]
      have := ih none (G × Option C) _ (τ :: E) L (fun g => pj (first mark τ · = g.2) (a g.1)) ψ s (c1.2 _) (c2.2 _) bl.2
        (sees.more mark τ) (by simp; omega)
      have e : dist (fun D => (lab D, first mark τ D)) (fun g => pj (first mark τ · = g.2) (a g.1)) ψ = dist lab a ψ := by
        unfold dist
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← sum_mass_pj (first mark τ) (a g - _)]
        refine Finset.sum_congr rfl fun v _ => congrArg _ (funext fun z => ?_)
        simp only [Pi.sub_apply, pj_apply, Prod.mk.injEq]
        by_cases e1 : lab (db z) = g <;> by_cases e2 : first mark τ (db z) = v <;> simp [e1, e2]
      simp only [Fintype.sum_prod_type, sum_mass_pj, e] at this
      exact this
  | act m op k ih =>
    intro q d h q' d' l' G _ lab E L a ψ s c1 c2 bl sees len
    simp only [skip, compress, Tree.form]
    rw [Finset.sum_comm]
    refine split lab a ψ (fun i => onOwn (op i)) (sum_mass_onOwn c1.1) (c := 0) (by positivity) (le_of_eq ?_) (le_of_eq (by rw [add_zero]))
      fun i => ih i G lab E L _ _ s (c1.2 _) (c2.2 _) (bl _) sees len
    simp [pj_onOwn, mass_eq_zero.2]
  | layer l₀ f k ih =>
    intro q d h q' d' l' G _ lab E L a ψ s c1 c2 bl sees len
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' c1.2.1
    simp only [skip, form_layer]
    have hc := (pass C T Q Y G R S lab _ L ψ (sees.reads mark rare (l := l) (by omega))).1 l₀ f
    have next := ih G lab E L (fun g => shift (S := regs S C Y) l₀ (fun x => val s (rest (f x))) (query L l₀ f *ᵥ a g))
      (shift (S := regs S C Y) l₀ (fun x => val s (rest (f x))) (query L l₀ f *ᵥ ψ)) s c1.2.2.2 c2.2.2.2 bl sees len
    simp only [dist, pj_shift, ← shift_sub, mass_shift, Nat.add_sub_cancel] at next
    have := split (ι := Unit) lab a ψ (fun _ => query L l₀ f) (fun φ => (Fintype.sum_unique _).trans (mass_query φ l₀ f L))
      (r := (q + h) * κ) (c := l₀.card * κ * √(mass ψ)) (Z := √(dist lab a ψ) + ((q + l₀.card : ℕ) + h) * κ * √(mass ψ))
      (by positivity) (by simp only [Fintype.sum_unique]; exact hc) (le_of_eq (by push_cast; ring)) fun _ => next
    simp only [Fintype.sum_unique] at this
    exact this
theorem close_of {X Y' : ℝ≥0∞} (hX : X ≤ 1) (hY : Y' ≤ 1) {x : ℝ} (hx : 0 ≤ x)
    (root : ∀ t : ℝ, 0 < t → Both (.ofReal (1 + t)) (.ofReal (1 + 1 / t)) 0 0 0 0 X Y' 1 1 (.ofReal (x ^ 2)))
    (add : ∀ t : ℝ, 0 < t → Both 1 (.ofReal (1 / (4 * t))) 0 (.ofReal (1 / 2)) (.ofReal (1 / 2 + t / 2)) (.ofReal (t / 2))
      X Y' 1 1 (.ofReal (x ^ 2))) : Close Y'.toReal X.toReal x 0 := by
  lift X to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hX
  lift Y' to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hY
  have r (u w : NNReal) (h : ∀ t : ℝ, 0 < t → Ineq (.ofReal (1 + t)) (.ofReal (1 + 1 / t)) 0 0 0 0 u w 1 1 (.ofReal (x ^ 2))) :
      √(u : ℝ) ≤ √((w : ℝ) + 0) + x := by
    have := sqrt_le_of_linear (x := u) (a := w) w.coe_nonneg (sq_nonneg x) fun t ht => by
      have := h t ht
      simp only [Ineq, zero_mul, add_zero, ← ENNReal.ofReal_coe_nnreal] at this
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
    rwa [Real.sqrt_sq hx, ← add_zero (w : ℝ)] at this
  have s (u w : NNReal) (h : ∀ t : ℝ, 0 < t → Ineq 1 (.ofReal (1 / (4 * t))) 0 (.ofReal (1 / 2)) (.ofReal (1 / 2 + t / 2))
      (.ofReal (t / 2)) u w 1 1 (.ofReal (x ^ 2))) : (u : ℝ) - w ≤ x := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ht : 0 < x / 2 + ε := by positivity
    have := h _ ht
    simp only [Ineq, zero_add, one_mul, mul_one, ← ENNReal.ofReal_coe_nnreal] at this
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at this
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
    have e : 1 / (4 * (x / 2 + ε)) * x ^ 2 ≤ x / 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hx hε.le]
    linarith
  exact ⟨abs_sub_le_iff.2 ⟨by simpa using s _ _ fun t ht => (add t ht).2, by simpa using s _ _ fun t ht => (add t ht).1⟩,
    r _ _ fun t ht => (root t ht).2, r _ _ fun t ht => (root t ht).1⟩
theorem gentleStep : GentleStep := by
  intro pass stays exact C T Q Y α σ R S _ _ _ _ mark t ψ o j q d h l γ host s E one fits rare still bl
  have un := fits.1.unmark
  have caps {t : Player S C T Y R α} (u : t.Caps (fun _ => false) (Slot o j) q d 0) :=
    (stays C T Q Y α R S mark t ψ o (fun _ => false) j q d 0 ∅).2 (caps_unmark (fun x => by cases x <;> rfl) u)
  have m : mass (empty (C := C) (Y := Y) ψ) = 1 := (mass_empty ψ).trans one
  have le {t : Player S C T Y R α} (u : t.Caps (fun _ => false) (Slot o j) q d 0) :
      (compress mark t ∅).form host (value host) (ind E) (empty ψ) s ≤ 1 := by
    simpa [m] using form_le_mass host (value host) (caps u) (ind_le E) (empty ψ) s
  have run {K L₀ a₁ b₁ a₂ b₂} (leaf : Leaf (regs S C Y) K L₀ a₁ b₁ a₂ b₂) := gentle_run mark pass leaf rare l host (value host)
    (ind_le E) t Unit (fun _ => ()) [] ∅ (fun _ => empty ψ) (empty ψ) s fits.1 fits.2 bl (fun _ _ _ _ => rfl) (by simp)
  have zero : dist (fun _ : DB C Y => ()) (fun _ => (empty ψ : (regs S C Y).Basis → ℂ)) (empty ψ) = 0 := by
    simp only [dist, Fintype.sum_unique]
    exact mass_eq_zero.2 (funext fun z => by simp [pj_apply])
  simp only [Fintype.sum_unique, m, zero, Real.sqrt_zero, Real.sqrt_one, zero_add, mul_one, ENNReal.ofReal_one] at run
  rw [chance, exact C T Q Y α σ R S mark t ψ o j q d host s one un still, ← chance,
    simulated_form stays mark still (caps_skip un) one, simulated_form stays mark still un one,
    show 8 * ((q : ℝ) + h) * √(l * γ) = (q + h) * (8 * √(l * γ)) by ring]
  exact close_of (le un) (le (caps_skip un)) (by positivity) (fun t ht => run (leaf_root ht)) fun t ht => run (leaf_add ht)
end Quantum.Extract.Induct
