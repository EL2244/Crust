import Common.Tools.Mean
/-! # Tools for Ahead

General facts on laws of finite draws that the proof of Ahead uses: a bijection of the draws that moves one value's fiber
onto another's gives the two values the same mass; the independence of two values that follows from such bijections;
conditioning a two-stage draw on a test that reads only the first stage; and independent draws with `each`. -/
noncomputable section
namespace GyreHelped.Ahead
open Classical Finset Function Common
open scoped BigOperators ENNReal

/-- If a bijection of the draws moves the fiber of `y` onto the fiber of `y'`, the two values have the same mass. -/
theorem map_unif_fiber {X Y : Type} [Fintype X] [Nonempty X] (f : X → Y) (y y' : Y) (e : X ≃ X)
    (he : ∀ x, f x = y ↔ f (e x) = y') : (unif X).map f y = (unif X).map f y' := by
  rw [PMF.map_apply, PMF.map_apply]
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := y), eq_comm (a := y'), he x]

/-- A value `g` is uniform and independent of `f` if, for each value of `f`, bijections of the draws keep `f` there and move
any value of `g` to any other. -/
theorem indep_of_fibers {X S β : Type} [Fintype X] [Nonempty X] [Fintype β] [Nonempty β] (f : X → S) (g : X → β)
    (h : ∀ s b b', ∃ e : X ≃ X, ∀ x, (f x = s ∧ g x = b) ↔ (f (e x) = s ∧ g (e x) = b')) :
    (unif X).map (fun x => (f x, g x)) = ((unif X).map f).bind fun s => (unif β).map (s, ·) := by
  ext ⟨s, b⟩
  set c : β → ℝ≥0∞ := fun b => (unif X).map (fun x => (f x, g x)) (s, b) with hc
  have flat : ∀ b b', c b = c b' := by
    intro b b'
    obtain ⟨e, he⟩ := h s b b'
    exact map_unif_fiber _ _ _ e fun x => by simpa only [Prod.ext_iff] using he x
  have marg : ((unif X).map f) s = ∑ b, c b := by
    simp only [hc, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hs : s = f x
    · rw [if_pos hs, Finset.sum_eq_single (g x) (fun b _ hb => if_neg fun e => hb (Prod.ext_iff.1 e).2) (by simp)]
      rw [if_pos (by rw [hs])]
    · rw [if_neg hs]
      exact (Finset.sum_eq_zero fun b _ => if_neg fun e => hs (Prod.ext_iff.1 e).1).symm
  have hsum : ∑ b', c b' = Fintype.card β * c b := by
    rw [Finset.sum_congr rfl fun b' _ => flat b' b, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hβ : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp
  have hβ' : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  show c b = _
  rw [PMF.bind_apply, tsum_eq_single s]
  · have hu : (unif β).map (s, ·) (s, b) = (Fintype.card β : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_eq_single b]
      · simp [PMF.uniformOfFintype_apply]
      · intro b' hb'
        exact if_neg fun e => hb' (Prod.ext_iff.1 e).2.symm
    rw [hu, marg, hsum, mul_comm (Fintype.card β : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hβ hβ', mul_one]
  · intro s' hs'
    have hu : (unif β).map (s', ·) (s, b) = 0 := by
      rw [PMF.map_apply]
      exact ENNReal.tsum_eq_zero.2 fun b' => if_neg fun e => hs' (Prod.ext_iff.1 e).1.symm
    rw [hu, mul_zero]

/-- Conditioning a two-stage draw on a test that reads only the first stage conditions the first stage. -/
theorem given_bind {α β : Type} (p : PMF α) (K : α → PMF β) (E : β → Prop) (E' : α → Prop)
    (hK : ∀ a, ∀ y ∈ (K a).support, E y ↔ E' a) (hp : ∃ a ∈ p.support, E' a) :
    given (p.bind K) E = (given p E').bind K := by
  obtain ⟨a0, ha0, hE0⟩ := hp
  have hpb : ∃ y ∈ {y | E y}, y ∈ (p.bind K).support := by
    obtain ⟨y, hy⟩ := (K a0).support_nonempty
    exact ⟨y, (hK a0 y hy).2 hE0, (PMF.mem_support_bind_iff _ _ _).2 ⟨a0, ha0, hy⟩⟩
  have hp' : ∃ a ∈ {a | E' a}, a ∈ p.support := ⟨a0, hE0, ha0⟩
  have key : ∀ a y, {y | E y}.indicator (K a) y = (if E' a then K a y else 0) := by
    intro a y
    by_cases hy : K a y = 0
    · simp [Set.indicator, hy]
    · have := hK a y ((PMF.mem_support_iff _ _).2 hy)
      by_cases h : E' a
      · simp [Set.indicator, this.2 h, h]
      · simp [Set.indicator, h, mt this.1 h]
  have ind : ∀ y, {y | E y}.indicator (p.bind K) y = ∑' a, {a | E' a}.indicator p a * K a y := by
    intro y
    rw [Set.indicator_apply, PMF.bind_apply]
    split_ifs with hy
    · refine tsum_congr fun a => ?_
      by_cases h : E' a
      · simp [Set.indicator, h]
      · have := key a y
        simp only [Set.indicator, hy, if_true, h, if_false] at this
        simp [Set.indicator, h, this]
    · symm
      refine ENNReal.tsum_eq_zero.2 fun a => ?_
      by_cases h : E' a
      · have := key a y
        simp only [Set.indicator, hy, if_false, h, if_true] at this
        simp [Set.indicator, h, ← this]
      · simp [Set.indicator, h]
  have total : ∑' y, {y | E y}.indicator (p.bind K) y = ∑' a, {a | E' a}.indicator p a := by
    simp only [ind]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun a => ?_
    rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  ext y
  rw [given, dif_pos hpb, given, dif_pos hp', PMF.filter_apply, PMF.bind_apply, ind, total]
  simp only [PMF.filter_apply]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  ring

/-- Two continuations that agree on the support give the same law. -/
theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β) (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext y
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff _ _).2 ha)]

/-! ## Independent draws -/

theorem each_succ {β : Type} {n : ℕ} (f : Fin (n + 1) → PMF β) :
    each (n + 1) f = (f 0).bind fun a => (each n fun i => f i.succ).map (Fin.cons a) := rfl

/-- A map applied to each draw, by place. -/
theorem each_map {α β : Type} {n : ℕ} (f : Fin n → PMF α) (g : Fin n → α → β) :
    each n (fun i => (f i).map (g i)) = (each n f).map fun v i => g i (v i) := by
  induction n with
  | zero =>
    show PMF.pure Fin.elim0 = (PMF.pure Fin.elim0).map _
    rw [PMF.pure_map]; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    rw [each_succ, each_succ, ih fun i => f i.succ, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    simp only [Function.comp, PMF.map_comp]
    congr 1
    funext v i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- Independent draws of two-stage draws are two rounds of independent draws. -/
theorem each_bind {α β : Type} {n : ℕ} (p : Fin n → PMF α) (f : Fin n → α → PMF β) :
    each n (fun i => (p i).bind (f i)) = (each n p).bind fun v => each n fun i => f i (v i) := by
  induction n with
  | zero => show PMF.pure Fin.elim0 = (PMF.pure Fin.elim0).bind _; rw [PMF.pure_bind]; rfl
  | succ n ih =>
    rw [each_succ, each_succ, ih fun i => p i.succ, PMF.bind_bind, PMF.bind_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [PMF.bind_map]
    simp only [PMF.map_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun v => ?_)
    simp only [Function.comp, each_succ, Fin.cons_zero, Fin.cons_succ]

/-- Independent uniform draws are a uniform draw of the vector. -/
theorem each_unif {X : Type} [Fintype X] [Nonempty X] (n : ℕ) : each n (fun _ => unif X) = unif (Fin n → X) := by
  induction n with
  | zero =>
    show PMF.pure Fin.elim0 = _
    ext v
    rw [PMF.pure_apply, if_pos (Subsingleton.elim _ _), PMF.uniformOfFintype_apply]
    simp
  | succ n ih =>
    rw [each_succ, ih]
    have : (unif X).bind (fun a => (unif (Fin n → X)).map (Fin.cons a)) =
        (unif (X × (Fin n → X))).map (fun p => (Fin.cons p.1 p.2 : Fin (n + 1) → X)) := by
      rw [unif_prod, PMF.map_bind]; simp only [PMF.map_comp]; rfl
    rw [this]
    exact unif_map_equiv (Fin.consEquiv fun _ => X)

/-- Independent draws of pairs are a pair of independent draws. -/
theorem each_pair {α β : Type} {n : ℕ} (p : Fin n → PMF α) (q : Fin n → PMF β) :
    each n (fun i => (p i).bind fun a => (q i).map (a, ·)) =
      (each n p).bind fun v => (each n q).map fun w i => (v i, w i) := by
  rw [each_bind]
  refine congrArg _ (funext fun v => ?_)
  exact each_map q fun i b => (v i, b)

end GyreHelped.Ahead
