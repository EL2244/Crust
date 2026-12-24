import LatticeFold.GameLemmas
import LatticeFold.Means
import LatticeFold.Geometry
/-! The lemma on the planted key and the theorem on views. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {X O : Type}
  [Fintype X] [Fintype O]

theorem best_c {g a ψ : ℝ} (a0 : 0 ≤ a) (ψ0 : 0 < ψ) (h : ∀ c, 0 < c → g ≤ (1 + c) * a + (2 + 1 / c) * ψ) :
    g ≤ (√a + √(2 * ψ)) ^ 2 := by
  have p := Real.sq_sqrt a0
  have q := Real.sq_sqrt (show 0 ≤ 2 * ψ by linarith)
  have y0 : 0 < √(2 * ψ) := Real.sqrt_pos.2 (by linarith)
  rcases a0.eq_or_lt with rfl | a1
  · refine le_of_forall_pos_le_add fun ε ε0 => ?_
    have := h (ψ / ε) (by positivity)
    rw [show (2 + 1 / (ψ / ε)) * ψ = 2 * ψ + ε by field_simp] at this
    rw [Real.sqrt_zero, zero_add, q]; linarith
  · have x0 := Real.sqrt_pos.2 a1
    have := h (√(2 * ψ) / √a) (by positivity)
    generalize √a = x at *
    generalize √(2 * ψ) = y at *
    have e : ψ = y ^ 2 / 2 := by linarith
    subst p e
    rw [show (1 + y / x) * x ^ 2 + (2 + 1 / (y / x)) * (y ^ 2 / 2) = x ^ 2 + 3 / 2 * (x * y) + y ^ 2 by field_simp; ring] at this
    nlinarith [mul_pos x0 y0]

theorem push {a x y : ℝ} (a0 : 0 ≤ a) (x0 : 0 ≤ x) (y0 : 0 ≤ y) : (√a + x) ^ 2 + y ≤ (√(a + y) + x) ^ 2 := by
  have := Real.sq_sqrt a0
  have := Real.sq_sqrt (add_nonneg a0 y0)
  have := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_add_of_nonneg_right y0 : a ≤ a + y)) x0
  nlinarith

theorem chain {F : ℕ → ℝ} {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (F0 : ∀ i, 0 ≤ F i) {N : ℕ}
    (h : ∀ i < N, F (i + 1) ≤ (√(F i + y) + x) ^ 2) : √(F N) ≤ √(F 0 + N * y) + N * x := by
  induction N with
  | zero => simp
  | succ N ih =>
    have i := ih fun i hi => h i (by omega)
    have f0 := F0 0
    have a : F N ≤ (√(F 0 + N * y) + N * x) ^ 2 := (Real.sqrt_le_left (by positivity)).1 i
    have b := push (a := F 0 + N * y) (x := N * x) (by positivity) (by positivity) y0
    have d : √(F N + y) ≤ √(F 0 + N * y + y) + N * x := (Real.sqrt_le_left (by positivity)).2 (by linarith)
    have e := (Real.sqrt_le_left (by positivity)).2 (h N (by omega))
    push_cast
    rw [show F 0 + (N + 1) * y = F 0 + N * y + y by ring]
    linarith

namespace Cyc
variable {R Rp : Type} [CommRing R] [CommRing Rp] [Fintype Rp] {p h f Q : ℕ} (c : Cyc R Rp p h f Q) {m n t k : ℕ} {γ : ℝ}
  (χ : Noise γ) (𝒜 : Attack R Rp E X m n t k)

theorem run_unit (ok : 𝒜.Ok) (g : ℕ → X → O) (A) : 0 ≤ c.run 𝒜 g A ∧ c.run 𝒜 g A ≤ 1 := by
  have := Adv.bounds (V := c.valid 𝒜 A) g _ (ok.1 A) 𝒜.ψ
  rwa [ok.2, one_pow] at this
theorem expt_unit (ok : 𝒜.Ok) (ϱ1 : ℝ) (j s e A σ l) :
    0 ≤ c.expt χ 𝒜 ϱ1 j s e A σ l ∧ c.expt χ 𝒜 ϱ1 j s e A σ l ≤ 1 := by
  fin_cases e
  · exact c.run_unit 𝒜 ok _ _
  · exact c.run_unit 𝒜 ok _ _
  · have := Adv.bounds (V := c.valid 𝒜 A) (c.hyb 𝒜 (j * f + s)) _
      ((𝒜.a A).cut_ok j (fun x => c.Loud χ 𝒜.μ2 ϱ1 σ (𝒜.op x)) (ok.1 A)) 𝒜.ψ
    rwa [ok.2, one_pow] at this
theorem reduction_unit (ok : 𝒜.Ok) (ϱ1 : ℝ) (j s e r A b) :
    0 ≤ c.reduction χ 𝒜 ϱ1 j s e r A b ∧ c.reduction χ 𝒜 ϱ1 j s e r A b ≤ 1 := by
  unfold reduction rowTest planted
  simp only [unif_eq]
  exact (law_roww χ).unit fun _ => law_uw.unit fun _ => (law_roww χ).unit fun _ => law_uw.unit fun _ =>
    law_uw.unit fun _ => c.expt_unit χ 𝒜 ok _ _ _ _ _ _ _

/-- On uniform rows the planted part disappears. -/
theorem unplant (s : Fin f) (φ : Matrix (Fin n ⊕ Fin t) (Fin m) Rp → (Fin t → Row χ h m n) → (Fin m → Rp) → ℝ) (A) :
    mean (uw _) (c.planted χ s φ A)
      = mean (uw _) fun B => mean (roww χ) fun σ => mean (uw _) fun l => φ (key A B) σ l := by
  unfold planted
  simp only [unif_eq]
  rw [mean_comm, mean_comm (uw (Fin t → Fin m → Rp))]
  refine congrArg (mean _) (funext fun σ => ?_)
  rw [mean_comm]
  refine Eq.trans (congrArg (mean _) (funext fun Δ => ?_)) ((law_uw (α := Fin t → c.F s)).const _)
  rw [mean_comm, mean_comm (uw (Fin t → Fin m → Rp))]
  exact congrArg (mean _) (funext fun l => mean_shift (fun B => φ (key A B) σ l) _)

/-- The view is fixed by its first part. -/
theorem view_rest {μ2 τ β} {A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp} {U o} (v : c.Opens μ2 τ β A U o) (i) :
    c.view o (.inr i) = U i - ∑ j, A i j * c.view o (.inl j) := by
  have e := congrFun v.2.2.2 i
  simp only [com, Pi.add_apply, Matrix.mulVec, dotProduct] at e
  have u := Ring.inverse_mul_cancel _ v.1
  simp only [view, mul_left_comm (A i _), ← mul_sum]
  linear_combination Ring.inverse (c.red o.2) * e + U i * u

theorem dot_mean {μ2 τ β} {A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp} {U o o'} (v : c.Opens μ2 τ β A U o)
    (v' : c.Opens μ2 τ β A U o') (s : Fin f) :
    mean (uw _) (fun l => if c.dot s l (c.view o) = c.dot s l (c.view o') then 1 else 0)
      = if (fun y => c.e (c.view o y) s) = fun y => c.e (c.view o' y) s then 1 else 1 / (Q : ℝ) := by
  split_ifs with e
  · refine Eq.trans (congrArg (mean _) (funext fun l => if_pos ?_)) ((law_uw (α := Fin m → Rp)).const 1)
    simp only [dot, map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, congrFun e]
  · have ⟨j, hj⟩ : ∃ j, c.e (c.view o (.inl j)) s ≠ c.e (c.view o' (.inl j)) s := by
      by_contra! a
      refine e (funext fun y => ?_)
      rcases y with y | y
      · exact a y
      · simp only [c.view_rest v, c.view_rest v', map_sub, map_sum, map_mul, Pi.sub_apply, Finset.sum_apply,
          Pi.mul_apply, a]
    let φ : (Fin m → Rp) →+ c.F s :=
      { toFun := fun l => c.dot s l (c.view o) - c.dot s l (c.view o')
        map_zero' := by simp [dot]
        map_add' := fun a b => by simp only [dot, Pi.add_apply, add_mul, sum_add_distrib, map_add]; ring }
    have := mean_ker φ fun a => ⟨Pi.single j (c.inJ s (a / (c.e (c.view o (.inl j)) s - c.e (c.view o' (.inl j)) s))), by
      have := sub_ne_zero.2 hj
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dot, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ,
        if_true, map_mul, Pi.mul_apply, inJ, RingEquiv.apply_symm_apply, Pi.single_eq_same]
      field_simp⟩
    rw [c.card] at this
    simpa only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_eq_zero] using this

theorem slots_succ (j : ℕ) (s : Fin f) (x y : X) :
    c.slots 𝒜 (j * f + s + 1) j x = c.slots 𝒜 (j * f + s + 1) j y ↔ c.slots 𝒜 (j * f + s) j x = c.slots 𝒜 (j * f + s) j y ∧
      (fun z => c.e (c.view (𝒜.op x) z) s) = fun z => c.e (c.view (𝒜.op y) z) s := by
  simp only [funext_iff, slots]
  refine ⟨fun a => ⟨fun s' z => ?_, fun z => by simpa using a s z⟩, fun a s' z => ?_⟩
  · have := a s' z
    split_ifs at this ⊢ with u v
    · exact this
    · omega
    · rfl
    · rfl
  · have := a.1 s' z
    split_ifs at this ⊢ with u v
    · exact this
    · obtain rfl : s' = s := Fin.ext (by omega)
      exact a.2 z
    · rfl
    · rfl

theorem hyb_succ (j : ℕ) (s : Fin f) :
    c.hyb 𝒜 (j * f + s + 1) = Function.update (c.hyb 𝒜 (j * f + s)) j (c.hyb 𝒜 (j * f + s + 1) j) := by
  funext i
  by_cases e : i = j
  · subst e; simp
  · rw [Function.update_of_ne e]
    funext x
    refine Prod.ext (funext₂ fun s' z => if_congr ?_ rfl rfl) rfl
    have := s.2
    have := s'.2
    rcases lt_or_gt_of_ne e with a | a
    · have := Nat.mul_le_mul_right f (Nat.succ_le_of_lt a)
      rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right f (Nat.succ_le_of_lt a)
      rw [Nat.succ_mul] at this; omega

/-- The step "switch back": a random linear function acts as the whole slot, except with probability 1/Q. -/
theorem ext_mean (j : ℕ) (s : Fin f) (A) : mean (uw _) (fun l => c.run 𝒜 (c.ext 𝒜 j s l) A)
    = (1 - 1 / Q) * c.run 𝒜 (c.hyb 𝒜 (j * f + s + 1)) A + 1 / Q * c.run 𝒜 (c.hyb 𝒜 (j * f + s)) A := by
  have := Adv.mix (V := c.valid 𝒜 A) (L := (Fin m → Rp) ⊕ Bool) (c.hyb 𝒜 (j * f + s)) j
    (Sum.elim (uw _) fun b => bif b then -(1 - 1 / Q) else -(1 / Q))
    (by rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, law_uw.w1]; simp; ring)
    (Sum.elim (fun l x => (c.slots 𝒜 (j * f + s) j x, Pi.single s (c.dot s l (c.view (𝒜.op x)))))
      fun b => bif b then c.hyb 𝒜 (j * f + s + 1) j else c.hyb 𝒜 (j * f + s) j)
    (fun u x y vx vy => by
      have d := c.dot_mean vx vy s
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, hyb, Prod.mk.injEq, and_true, slots_succ,
        Pi.single_inj]
      by_cases a : c.slots 𝒜 (j * f + s) j x = c.slots 𝒜 (j * f + s) j y
      · simp only [a, true_and, if_true]
        rw [mean] at d
        rw [d]
        split_ifs <;> ring
      · simp [a]) (𝒜.a A) 𝒜.ψ
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at this
  simp only [Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, ← c.hyb_succ, Function.update_eq_self] at this
  simp only [mean, run, ext]
  linarith

/-- The mean over the planted key K(s, ℓ) with its secrets. -/
def overK (s : Fin f) (φ : Matrix (Fin n ⊕ Fin t) (Fin m) Rp → (Fin t → Row χ h m n) → (Fin t → Row χ h m n) →
    (Fin t → c.F s) → (Fin m → Rp) → ℝ) : ℝ :=
  unif fun A => mean (roww χ) fun σ0 => mean (roww χ) fun σ1 => unif fun Δ => unif fun l =>
    φ (key A ((fun r => c.smp χ A (σ0 r)) + c.plant χ A σ1 s Δ l)) σ0 σ1 Δ l
theorem overK_mono (s : Fin f) {φ φ'} (e : ∀ A σ0 σ1 Δ l K,
    K = key A ((fun r => c.smp χ A (σ0 r)) + c.plant χ A σ1 s Δ l) → φ K σ0 σ1 Δ l ≤ φ' K σ0 σ1 Δ l) :
    c.overK (m := m) (n := n) (t := t) χ s φ ≤ c.overK χ s φ' := by
  simp only [overK, unif_eq]
  exact law_uw.mono fun _ => (law_roww χ).mono fun _ => (law_roww χ).mono fun _ => law_uw.mono fun _ =>
    law_uw.mono fun _ => e _ _ _ _ _ _ rfl
theorem overK_swap (s : Fin f) (φ : Matrix (Fin n ⊕ Fin t) (Fin m) Rp → (Fin t → Row χ h m n) → (Fin t → Row χ h m n) →
    (Fin t → c.F s) → (Fin m → Rp) → ℝ) : c.overK χ s φ
    = c.overK χ s fun K σ0 σ1 => φ K σ1 σ0 := by
  refine congrArg unif (funext fun A => (mean_comm _ _ _).trans ?_)
  refine congrArg (mean _) (funext fun σ0 => congrArg (mean _) (funext fun σ1 => congrArg unif (funext fun Δ =>
    congrArg unif (funext fun l => ?_))))
  congr 2
  funext r j
  simp only [Pi.add_apply, plant]; ring

variable (P : Par p h Q t γ) {ε : ℝ}
/-- F_i. -/
def level (i : ℕ) : ℝ := mean (uw _) fun A => mean (uw _) fun B => c.run 𝒜 (c.hyb 𝒜 i) (key A B)

theorem swap_key (j : ℕ) (s : Fin f) (e : Fin 3) (hA : ∀ r, c.advM χ (c.reduction χ 𝒜 P.ϱ1 j s e r) ≤ ε) :
    |c.overK χ s (fun K _ σ _ l => c.expt χ 𝒜 P.ϱ1 j s e K σ l) - mean (uw _) fun A => mean (uw _) fun B =>
      mean (roww χ) fun σ => mean (uw _) fun l => c.expt χ 𝒜 P.ϱ1 j s e (key A B) σ l| ≤ t * ε := by
  have := c.rows χ _ hA
  simp only [unplant] at this
  simpa only [overK, planted, unif_eq] using this

theorem planted_core (ok : 𝒜.Ok) (hτ : 𝒜.τ = P.τ) (hβ : 𝒜.β = P.β) (hl : c.Short P.lam) (j : ℕ) (s : Fin f)
    (hA : ∀ r, c.advM χ (c.reduction χ 𝒜 P.ϱ1 j s 2 r) ≤ ε) :
    ∃ Z : (Fin t → Row χ h m n) → (Fin t → Row χ h m n) → (Fin t → c.F s) → X → Prop,
      (∀ A σ0 σ1 Δ l U x y K, K = key A ((fun r => c.smp χ A (σ0 r)) + c.plant χ A σ1 s Δ l) →
        c.valid 𝒜 K U x → c.valid 𝒜 K U y → ¬ Z σ0 σ1 Δ x → ¬ Z σ0 σ1 Δ y →
        c.dot s l (c.view (𝒜.op x)) = c.dot s l (c.view (𝒜.op y))) ∧
      c.overK χ s (fun K σ0 σ1 Δ _ => ((𝒜.a K).cut j (Z σ0 σ1 Δ)).val (c.valid 𝒜 K) (c.hyb 𝒜 (j * f + s)) 𝒜.ψ)
        ≤ 2 * (t * ε + Real.exp (-P.u)) + P.δ := by
  obtain ⟨Bad, hB, ag⟩ := c.agree (m := m) (n := n) P hl s
  refine ⟨fun σ0 σ1 Δ x => Bad Δ ∨ c.Loud χ 𝒜.μ2 P.ϱ1 σ0 (𝒜.op x) ∨ c.Loud χ 𝒜.μ2 P.ϱ1 σ1 (𝒜.op x), ?_, ?_⟩
  · rintro A σ0 σ1 Δ l U x y K rfl vx vy zx zy
    simp only [not_or] at zx zy
    simp only [valid, hτ, hβ] at vx vy
    exact ag χ _ A σ0 σ1 Δ l U _ _ zx.1 vx vy zx.2.1 zx.2.2 zy.2.1 zy.2.2
  have mass := fun K => by
    have := Adv.cut_mass (V := c.valid 𝒜 K) (c.hyb 𝒜 (j * f + s)) j _ (ok.1 K) 𝒜.ψ
    rw [ok.2, one_pow] at this
    exact this
  have one : c.overK χ s (fun K _ σ _ l => c.expt χ 𝒜 P.ϱ1 j s 2 K σ l) ≤ t * ε + Real.exp (-P.u) := by
    have a := (abs_le.1 (c.swap_key χ 𝒜 P j s 2 hA)).2
    have b : (mean (uw _) fun A => mean (uw _) fun B => mean (roww χ) fun σ => mean (uw _) fun l =>
        c.expt χ 𝒜 P.ϱ1 j s 2 (key A B) σ l) ≤ Real.exp (-P.u) := law_uw.le fun A => law_uw.le fun B => by
      obtain ⟨μ, μ0, μ1, e⟩ := mass (key A B)
      simp only [expt, law_uw.const, e]
      simp only [mean, mul_sum]
      rw [sum_comm]
      refine (sum_le_sum fun x _ => ?_).trans ((sum_mul _ μ _).symm.trans_le (mul_le_of_le_one_left (Real.exp_pos _).le μ1))
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (c.loud_le P χ 𝒜.μ2 (𝒜.op x)) (μ0 x))
      simp only [mean, mul_sum]
      exact sum_congr rfl fun σ _ => by split_ifs <;> ring
    linarith
  have two := one
  rw [overK_swap] at two
  refine (c.overK_mono χ s (φ' := fun K σ0 σ1 Δ l => c.expt χ 𝒜 P.ϱ1 j s 2 K σ0 l + c.expt χ 𝒜 P.ϱ1 j s 2 K σ1 l
    + if Bad Δ then 1 else 0) fun A σ0 σ1 Δ l K _ => ?_).trans ?_
  · obtain ⟨μ, μ0, μ1, e⟩ := mass K
    simp only [expt, e]
    by_cases b : Bad Δ
    · simp only [b, true_or, if_true]
      exact le_add_of_nonneg_of_le (add_nonneg (sum_nonneg fun x _ => ite_nonneg (μ0 x) le_rfl)
        (sum_nonneg fun x _ => ite_nonneg (μ0 x) le_rfl)) μ1
    · simp only [b, false_or, if_false, add_zero, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have := μ0 x
      split_ifs <;> first | linarith | tauto
  · simp only [overK, unif_eq, mean_add, law_uw.const, (law_roww χ).const] at one two hB ⊢
    linarith

theorem measure_ext (ok : 𝒜.Ok) (j : ℕ) (s : Fin f) (l K) (Z : X → Prop) {a : ℝ} (a0 : 0 < a)
    (ag : ∀ u x y, c.valid 𝒜 K u x → c.valid 𝒜 K u y → ¬ Z x → ¬ Z y →
      c.dot s l (c.view (𝒜.op x)) = c.dot s l (c.view (𝒜.op y))) :
    c.run 𝒜 (c.ext 𝒜 j s l) K ≤ (1 + a) * c.run 𝒜 (c.hyb 𝒜 (j * f + s)) K + (2 + 1 / a) *
      ((𝒜.a K).cut j Z).val (c.valid 𝒜 K) (c.hyb 𝒜 (j * f + s)) 𝒜.ψ := by
  refine Adv.measure _ j _ _ a0 (fun x y e => ?_) (fun u x y vx vy zx zy e => ?_) _ (ok.1 K) _
  · simp only [hyb, Prod.mk.injEq, and_true] at e ⊢
    exact e.1
  · simp only [hyb, Prod.mk.injEq, and_true] at e ⊢
    exact ⟨e, by rw [ag u x y vx vy zx zy]⟩

theorem step (ok : 𝒜.Ok) (hτ : 𝒜.τ = P.τ) (hβ : 𝒜.β = P.β) (hl : c.Short P.lam) (j : ℕ) (s : Fin f)
    (hA : ∀ e r, c.advM χ (c.reduction χ 𝒜 P.ϱ1 j s e r) ≤ ε) :
    c.level 𝒜 (j * f + s + 1) ≤ (√(c.level 𝒜 (j * f + s) + (2 * t * ε + 1 / Q))
      + √(2 * (2 * (t * ε + Real.exp (-P.u)) + P.δ))) ^ 2 := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (hA 0 ⟨0, P.t0⟩)
  have lv : ∀ i, 0 ≤ c.level 𝒜 i ∧ c.level 𝒜 i ≤ 1 := fun i => law_uw.unit fun _ => law_uw.unit fun _ => c.run_unit 𝒜 ok _ _
  have δ0 : 0 ≤ P.δ := by unfold Par.δ cnt; positivity
  have a := (abs_le.1 (c.swap_key χ 𝒜 P j s 0 (hA 0))).2
  have b := (abs_le.1 (c.swap_key χ 𝒜 P j s 1 (hA 1))).1
  simp only [expt, law_uw.const, (law_roww χ).const, ext_mean, mean_add, mean_mul] at a b
  obtain ⟨Z, ag, hZ⟩ := c.planted_core χ 𝒜 P ok hτ hβ hl j s (hA 2)
  have d := best_c (g := c.overK χ s fun K _ _ _ l => c.run 𝒜 (c.ext 𝒜 j s l) K) (a := c.level 𝒜 (j * f + s) + t * ε)
    (ψ := 2 * (t * ε + Real.exp (-P.u)) + P.δ) (by have := (lv (j * f + s)).1; positivity) (by positivity) fun x x0 => by
      refine (c.overK_mono χ s (φ' := fun K σ0 σ1 Δ _ => (1 + x) * c.run 𝒜 (c.hyb 𝒜 (j * f + s)) K + (2 + 1 / x) *
        ((𝒜.a K).cut j (Z σ0 σ1 Δ)).val (c.valid 𝒜 K) (c.hyb 𝒜 (j * f + s)) 𝒜.ψ) fun A σ0 σ1 Δ l K hK =>
          c.measure_ext 𝒜 ok j s l K _ x0 fun u x y => ag A σ0 σ1 Δ l u x y K hK).trans ?_
      simp only [overK, unif_eq, mean_add, mean_mul] at a hZ ⊢
      exact add_le_add (mul_le_mul_of_nonneg_left (by unfold level; linarith) (by positivity))
        (mul_le_mul_of_nonneg_left hZ (by positivity))
  have q0 : (0 : ℝ) ≤ 1 / Q := by positivity
  have e := push (a := c.level 𝒜 (j * f + s) + t * ε) (x := √(2 * (2 * (t * ε + Real.exp (-P.u)) + P.δ)))
    (y := t * ε + 1 / Q) (by have := (lv (j * f + s)).1; positivity) (by positivity) (by positivity)
  rw [show c.level 𝒜 (j * f + s) + t * ε + (t * ε + 1 / Q) = c.level 𝒜 (j * f + s) + (2 * t * ε + 1 / Q) by ring] at e
  have u := mul_le_mul_of_nonneg_left (lv (j * f + s + 1)).2 q0
  have v := mul_nonneg q0 (lv (j * f + s)).1
  unfold level at *
  linarith

theorem views_core (ok : 𝒜.Ok) (hτ : 𝒜.τ = P.τ) (hβ : 𝒜.β = P.β) (hl : c.Short P.lam) (ε0 : 0 ≤ ε)
    (hA : ∀ j < k, ∀ s e r, c.advM χ (c.reduction χ 𝒜 P.ϱ1 j s e r) ≤ ε) :
    √(c.world1 𝒜) ≤ √(c.world0 𝒜 + k * f * (2 * t * ε + 1 / Q))
      + k * f * √(2 * (2 * (t * ε + Real.exp (-P.u)) + P.δ)) := by
  have a := chain (F := c.level 𝒜) (N := k * f) (Real.sqrt_nonneg (2 * (2 * (t * ε + Real.exp (-P.u)) + P.δ)))
    (show (0 : ℝ) ≤ 2 * t * ε + 1 / Q by positivity)
    (fun i => law_uw.ge fun _ => law_uw.ge fun _ => (c.run_unit 𝒜 ok _ _).1) fun i hi => by
      have f0 : 0 < f := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
      have := c.step χ 𝒜 P ok hτ hβ hl (i / f) ⟨i % f, Nat.mod_lt _ f0⟩ (hA _ ((Nat.div_lt_iff_lt_mul f0).2 hi) _)
      rwa [Nat.div_add_mod'] at this
  have w0 : c.level 𝒜 0 = c.world0 𝒜 := by
    simp only [level, world0, unif_eq, run]
    refine congrArg (mean _) (funext fun A => congrArg (mean _) (funext fun B => Adv.congr _ (fun j _ _ x y _ _ => ?_) _))
    simp [hyb, funext_iff, slots]
  have w1 : c.level 𝒜 (k * f) = c.world1 𝒜 := by
    simp only [level, world1, unif_eq, run]
    refine congrArg (mean _) (funext fun A => congrArg (mean _) (funext fun B => Adv.congr _ (fun j hj _ x y _ _ => ?_) _))
    have l : ∀ s : Fin f, j * f + s < k * f := fun s => by
      have := Nat.mul_le_mul_right f (Nat.succ_le_of_lt hj)
      have := s.2
      rw [Nat.succ_mul] at *; omega
    simp only [hyb, Prod.mk.injEq, and_true, funext_iff, slots, l, if_true]
    exact ⟨fun a z => c.e.injective (funext fun s => a s z), fun a s z => by rw [a]⟩
  rw [w0, w1] at a
  push_cast at a
  exact a
end Cyc
end LatticeFold
