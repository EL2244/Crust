import Pingo.Folding.Statement.Fold

/-! # The algebra of the folding: completeness, the counts of bad coins, and points -/
noncomputable section
namespace Pingo.Folding
open Finset Function Classical Common
open scoped ENNReal
variable {F : Type} [Field F]

/-- `G(s)`, the inner product of the folded halves. -/
def G (k : ℕ) (X Y : ℕ → F) (s : F) : F := dot k (halve k s X) (halve k s Y)

theorem G_zero (k : ℕ) (X Y : ℕ → F) : G k X Y 0 = dot k X Y := by simp [G, dot, halve]
theorem G_two (k : ℕ) (X Y : ℕ → F) :
    G k X Y 2 = dot k (fun i => 2 * X (k + i) - X i) (fun i => 2 * Y (k + i) - Y i) := by
  unfold G dot
  exact sum_congr rfl fun i _ => by simp only [halve]; ring
theorem G_zero_add_one (k : ℕ) (X Y : ℕ → F) : G k X Y 0 + G k X Y 1 = dot (2 * k) X Y := by
  simp [G, dot, halve, two_mul, sum_range_add]
theorem G_lagrange (two : (2 : F) ≠ 0) (k : ℕ) (X Y : ℕ → F) (s : F) :
    G k X Y s = (s - 1) * (s - 2) * G k X Y 0 / 2 - s * (s - 2) * G k X Y 1 + s * (s - 1) * G k X Y 2 / 2 := by
  simp only [G, dot, mul_sum, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [halve]; field_simp; ring

theorem step_holds (two : (2 : F) ≠ 0) {k : ℕ} {c : Triple F} (h : c.Holds (2 * k)) (s : F) (μ : F × F) :
    (step k s (sent k c.X c.Y μ) μ c).Holds k := by
  have e : c.Z = G k c.X c.Y 0 + G k c.X c.Y 1 := by rw [G_zero_add_one]; exact h.symm
  show G k c.X c.Y s = _
  rw [G_lagrange two]
  simp only [step, sent, sub_add_cancel, ← G_two]
  simp only [← G_zero, e, add_sub_cancel_left]

theorem holds_one {c : Triple F} : c.Holds 1 ↔ c.X 0 * c.Y 0 = c.Z := by simp [Triple.Holds, dot]

theorem leaves_bind {Z α β : Type} {V : Z → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β}
    (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)

theorem complete : Complete := by
  intro F _ two n
  induction n with
  | zero =>
    intro c μ h γ
    have := holds_one.1 h
    show γ * (c.X 0 - c.X 0) + c.X 0 * c.Y 0 - c.Z = 0
    rw [this]; ring
  | succ n ih =>
    intro c μ h s
    have h' := step_holds two (k := 2 ^ n) (by rwa [← pow_succ']) s (μ 0)
    refine leaves_bind (p := fold n _ _ _) (f := fun t => pure (t.cons _ s)) (ih _ (Fin.tail μ) h') fun t ht γ => ?_
    simpa [Shown.cons, point] using ht γ

/-! ## Counts -/

theorem encard_linear {a b : F} (h : a ≠ 0 ∨ b ≠ 0) : {s : F | a * s + b = 0}.encard ≤ 1 := by
  refine Set.encard_le_one_iff.2 fun s t hs ht => ?_
  simp only [Set.mem_setOf_eq] at hs ht
  by_cases ha : a = 0
  · simp [ha] at hs; simp [ha, hs] at h
  · exact mul_left_cancel₀ ha (by linear_combination hs - ht)

theorem encard_quadratic {a b c : F} (h : a + b + 2 * c ≠ 0) : {s : F | a * s ^ 2 + b * s + c = 0}.encard ≤ 2 := by
  let p : Polynomial F := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have ev : ∀ s, p.eval s = a * s ^ 2 + b * s + c := fun s => by simp [p]
  have hp : p ≠ 0 := fun e => h (by
    have e0 := ev 0; have e1 := ev 1
    rw [e, Polynomial.eval_zero] at e0 e1
    linear_combination -e0 - e1)
  have sub : {s : F | a * s ^ 2 + b * s + c = 0} ⊆ (p.roots.toFinset : Set F) := fun s hs => by
    simpa [hp, ev] using hs
  refine (Set.encard_le_encard sub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans Polynomial.natDegree_quadratic_le)

theorem System.holds_iff {m n : ℕ} (E : System F m n) (w : Fin m → F) :
    (E.claim w).Holds (2 ^ n) ↔ ∑ j, w j * E.gap j = 0 := by rw [← E.weighs, sub_eq_zero]; rfl

theorem encard_weight {m : ℕ} (g w : Fin m → F) {j : Fin m} (hj : g j ≠ 0) :
    {a | ∑ i, update w j a i * g i = 0}.encard ≤ 1 := by
  have : ∀ a, ∑ i, update w j a i * g i = g j * a + ∑ i ∈ univ.erase j, w i * g i := fun a => by
    rw [← add_sum_erase _ _ (mem_univ j), update_self, mul_comm]
    congr 1
    exact sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
  simp only [this]
  exact encard_linear (.inl hj)

/-- Independent weights cancel a vector that is not zero with chance at most the largest mass. -/
theorem mean_weights {m : ℕ} {g : Fin m → F} (hg : ∃ j, g j ≠ 0) {ν : PMF F} {ε : ℝ≥0∞} (hν : ∀ a, ν a ≤ ε) :
    mean (each m fun _ => ν) (fun w => ind (∑ i, w i * g i = 0)) ≤ ε := by
  obtain ⟨j, hj⟩ := hg
  rw [mean_each_update _ j, mean_comm]
  refine mean_le _ fun w _ => ?_
  simpa using mean_ind_mem_le ν hν _ 1 (encard_weight g w hj)

theorem weights : Weights := by
  intro F _ m n E
  refine ⟨fun h w => (E.holds_iff w).2 (by simp [h _]), fun j hj w => ?_, fun h ν ε hν => ?_⟩
  · simp only [E.holds_iff]; exact encard_weight _ w hj
  · simp only [E.holds_iff]; exact mean_weights (not_forall.1 h) hν

theorem level : Level := by
  intro F _ two k c h v μ
  have key : {s | (step k s v μ c).Holds k}.encard ≤ 2 := by
    set d₀ := G k c.X c.Y 0 - (v.1 + μ.1)
    set d₁ := G k c.X c.Y 1 - (c.Z - (v.1 + μ.1))
    set d₂ := G k c.X c.Y 2 - (v.2 + μ.2)
    have hd : d₀ + d₁ ≠ 0 := fun e => h (by
      show dot _ _ _ = _
      rw [← G_zero_add_one]; simp only [d₀, d₁] at e; linear_combination e)
    refine le_trans (Set.encard_le_encard fun s hs => ?_)
      (encard_quadratic (a := d₀ / 2 - d₁ + d₂ / 2) (b := -3 * d₀ / 2 + 2 * d₁ - d₂ / 2) (c := d₀) fun e => hd ?_)
    · have hs' : G k c.X c.Y s = _ := hs
      rw [G_lagrange two] at hs'
      simp only [step] at hs'
      simp only [Set.mem_setOf_eq, d₀, d₁, d₂]
      have i : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ two
      simp only [div_eq_mul_inv] at hs' ⊢
      linear_combination hs' - (G k c.X c.Y 0 - (v.1 + μ.1)) * i
    · have i : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ two
      simp only [div_eq_mul_inv] at e
      linear_combination e + d₀ * i
  exact ⟨key, fun ν ε hν => by simpa using mean_ind_mem_le ν hν _ 2 key⟩

theorem last : Last := by
  intro F _ c h x
  have key : {γ | close x γ c = 0}.encard ≤ 1 := by
    refine le_trans (Set.encard_le_encard fun γ hγ => ?_) (encard_linear (a := c.X 0 - x) (b := x * c.Y 0 - c.Z) ?_)
    · simp only [Set.mem_setOf_eq, close] at hγ ⊢; linear_combination hγ
    · by_contra e
      push Not at e
      exact h (holds_one.2 (by linear_combination e.2 + c.Y 0 * e.1))
  exact ⟨key, fun ν ε hν => by simpa using mean_ind_mem_le ν hν _ 1 key⟩

/-! ## Points -/
section
variable {T : ℕ} {π : Places T F} {S : Finset (Fin T)} {d : ℕ}

theorem shares_const (a : F) : π.Shares S d (fun _ => a) a :=
  ⟨Polynomial.C a, Polynomial.degree_C_le.trans (by exact_mod_cast Nat.zero_le d), by simp, by simp⟩
theorem shares_add {y y' : Fin T → F} {v v' : F} (h : π.Shares S d y v) (h' : π.Shares S d y' v') :
    π.Shares S d (fun j => y j + y' j) (v + v') := by
  obtain ⟨g, a, b, c⟩ := h; obtain ⟨g', a', b', c'⟩ := h'
  exact ⟨g + g', (Polynomial.degree_add_le _ _).trans (max_le a a'), by simp [b, b'], fun j hj => by simp [c j hj, c' j hj]⟩
theorem shares_mul (a : F) {y : Fin T → F} {v : F} (h : π.Shares S d y v) : π.Shares S d (fun j => a * y j) (a * v) := by
  obtain ⟨g, b, c, e⟩ := h
  exact ⟨a • g, (Polynomial.degree_smul_le _ _).trans b, by simp [c], fun j hj => by simp [e j hj]⟩
theorem shares_congr {y y' : Fin T → F} {v v' : F} (h : π.Shares S d y v) (e : ∀ j, y j = y' j) (e' : v = v') :
    π.Shares S d y' v' := by rwa [← funext e, ← e']
theorem shares_halve {k : ℕ} (s : F) {X : ℕ → F} {X' : Fin T → ℕ → F} (h : ∀ i < 2 * k, π.Shares S d (fun j => X' j i) (X i)) :
    ∀ i < k, π.Shares S d (fun j => halve k s (X' j) i) (halve k s X i) := fun i hi =>
  shares_congr (shares_add (shares_mul (1 - s) (h i (by omega))) (shares_mul s (h (k + i) (by omega))))
    (fun j => by simp only [halve]; ring) (by simp only [halve]; ring)
end

theorem affine : Affine := by
  intro F _ T π S d n
  induction n with
  | zero =>
    intro v s x γ μ c μ' c' hX hY hZ _
    exact shares_congr (shares_add (shares_add (shares_add (shares_mul γ (hX 0 (by simp))) (shares_const (-(γ * x))))
      (shares_mul x (hY 0 (by simp)))) (shares_mul (-1) hZ)) (fun j => by simp only [point, close]; ring)
      (by simp only [point, close]; ring)
  | succ n ih =>
    intro v s x γ μ c μ' c' hX hY hZ hμ
    rw [pow_succ'] at hX hY
    refine ih _ _ x γ _ _ (fun j => Fin.tail (μ' j)) (fun j => step (2 ^ n) (s 0) (v 0) (μ' j 0) (c' j))
      (shares_halve _ hX) (shares_halve _ hY) ?_ fun l => hμ l.succ
    refine shares_congr (shares_add (shares_add
      (shares_mul ((s 0 - 1) * (s 0 - 2) / 2 + s 0 * (s 0 - 2)) (shares_add (shares_const (v 0).1) (hμ 0).1))
      (shares_mul (-(s 0 * (s 0 - 2))) hZ)) (shares_mul (s 0 * (s 0 - 1) / 2) (shares_add (shares_const (v 0).2) (hμ 0).2)))
      (fun j => by simp only [step]; ring) (by simp only [step]; ring)

theorem affineTotal : AffineTotal := by
  intro F _ T π S d k γ Δ Δ' h
  simp only [total]
  induction (univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simpa using shares_const 0
  | insert p s hp ih => simpa only [sum_insert hp] using shares_add (shares_mul (γ p) (h p)) ih

end Pingo.Folding
