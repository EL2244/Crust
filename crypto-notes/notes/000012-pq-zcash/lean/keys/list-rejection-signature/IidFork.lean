import RandomOracleHop
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev

/-! The i.i.d. fork (norm 1.46 b instead of 2 b), finite model. -/
set_option linter.unusedSectionVars false
open Finset Function
namespace ListRejectionSig.Fork
open ListRejectionSig.ListSignerMasking

open Classical in
/-- indicator -/
noncomputable def I (p : Prop) : ℝ := if p then 1 else 0
theorem I_pos {p : Prop} (h : p) : I p = 1 := by simp [I, h]
theorem I_neg {p : Prop} (h : ¬ p) : I p = 0 := by simp [I, h]
theorem I_nonneg (p : Prop) : 0 ≤ I p := by unfold I; split_ifs <;> norm_num
theorem I_mono {p q : Prop} (h : p → q) : I p ≤ I q := by
  by_cases hp : p
  · rw [I_pos hp, I_pos (h hp)]
  · rw [I_neg hp]; exact I_nonneg _
theorem I_and (p q : Prop) : I (p ∧ q) = I p * I q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [I, hp, hq]
theorem I_le_add {p q r : Prop} (h : p → q ∨ r) : I p ≤ I q + I r := by
  by_cases hp : p
  · rcases h hp with h | h <;> rw [I_pos hp, I_pos h] <;> linarith [I_nonneg q, I_nonneg r]
  · rw [I_neg hp]; linarith [I_nonneg q, I_nonneg r]
theorem I_exists {ι : Type*} [Fintype ι] (o : Option ι) (P : ι → Prop) :
    I (∃ i, o = some i ∧ P i) = ∑ i, I (o = some i ∧ P i) := by
  cases o with
  | none => simp [I]
  | some j =>
    rw [sum_eq_single j (fun b _ hb => I_neg (by simp [hb.symm])) (by simp)]
    simp

/-- expectation -/
def Ex {X : Type*} [Fintype X] (w F : X → ℝ) : ℝ := ∑ x, w x * F x
section Ex
variable {X X' : Type*} [Fintype X] [Fintype X'] {w : X → ℝ}
theorem Ex_mono (hw : IsLaw w) {F G : X → ℝ} (h : ∀ x, F x ≤ G x) : Ex w F ≤ Ex w G :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw.nonneg x)
theorem Ex_const (hw : IsLaw w) (e : ℝ) : Ex w (fun _ => e) = e := by
  simp [Ex, ← sum_mul, hw.sum]
theorem Ex_nonneg (hw : IsLaw w) {F : X → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ Ex w F :=
  (Ex_const hw 0).symm.le.trans (Ex_mono hw h)
theorem Ex_add (F G : X → ℝ) : Ex w (fun x => F x + G x) = Ex w F + Ex w G := by
  simp [Ex, mul_add, sum_add_distrib]
theorem Ex_mul (e : ℝ) (F : X → ℝ) : Ex w (fun x => e * F x) = e * Ex w F := by
  simp [Ex, mul_sum, mul_left_comm]
theorem Ex_sum (F : X → X' → ℝ) : Ex w (fun x => ∑ i, F x i) = ∑ i, Ex w (fun x => F x i) := by
  simp only [Ex, mul_sum]; exact sum_comm
theorem Ex_comm (v : X' → ℝ) (F : X → X' → ℝ) :
    Ex w (fun x => Ex v (F x)) = Ex v (fun y => Ex w (fun x => F x y)) := by
  simp only [Ex, mul_sum]; rw [sum_comm]; simp only [mul_left_comm]
theorem Ex_sq (hw : IsLaw w) (F : X → ℝ) : Ex w F ^ 2 ≤ Ex w (fun x => F x ^ 2) := by
  have h := Ex_nonneg hw (F := fun x => F x ^ 2 + ((-2 * Ex w F) * F x + Ex w F ^ 2))
    fun x => by nlinarith [sq_nonneg (F x - Ex w F)]
  rw [Ex_add, Ex_add, Ex_mul, Ex_const hw] at h
  nlinarith
end Ex

/-! ### the i.i.d. lemma -/
section iid
variable {X E : Type*} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- unnormalised form: w any nonnegative weight supported on {|a| ≤ b} -/
theorem iid_sq (w : X → ℝ) (a : X → E) (b : ℝ) (hw : ∀ x, 0 ≤ w x) (ha : ∀ x, w x ≠ 0 → ‖a x‖ ≤ b) :
    ∑ x, ∑ y, w x * w y * ‖a x - a y‖ ^ 2 ≤ 2 * b ^ 2 * (∑ x, w x) ^ 2 := by
  have h1 : ∀ x, w x * ‖a x‖ ^ 2 ≤ w x * b ^ 2 := fun x => by
    by_cases h : w x = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha x h) 2) (hw x)
  have h2 : 0 ≤ ∑ x, ∑ y, w x * w y * inner ℝ (a x) (a y) := by
    have := real_inner_self_nonneg (x := ∑ x, w x • a x)
    rw [sum_inner] at this
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right] at this
    exact this.trans_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have h3 : ∑ x, ∑ y, w x * w y * ‖a x - a y‖ ^ 2
      ≤ ∑ x, ∑ y, (2 * b ^ 2 * (w x * w y) - 2 * (w x * w y * inner ℝ (a x) (a y))) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => by
      rw [norm_sub_sq_real]
      nlinarith [mul_le_mul_of_nonneg_left (h1 x) (hw y), mul_le_mul_of_nonneg_left (h1 y) (hw x)]
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul] at h3
  nlinarith

/-- E|a-a'|^2 ≤ 2 b^2 for a, a' i.i.d. in the ball of radius b -/
theorem iid_law {w : X → ℝ} (hw : IsLaw w) (a : X → E) (b : ℝ) (ha : ∀ x, w x ≠ 0 → ‖a x‖ ≤ b) :
    ∑ x, ∑ y, w x * w y * ‖a x - a y‖ ^ 2 ≤ 2 * b ^ 2 := by
  simpa [hw.sum] using iid_sq w a b hw.nonneg ha

/-- Markov at any threshold θ -/
theorem iid_markov (w : X → ℝ) (a : X → E) {b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ) (hw : ∀ x, 0 ≤ w x)
    (ha : ∀ x, w x ≠ 0 → ‖a x‖ ≤ b) :
    (1 - 2 / θ) * (∑ x, w x) ^ 2 ≤ ∑ x, ∑ y, w x * w y * I (‖a x - a y‖ ^ 2 ≤ θ * b ^ 2) := by
  have hp : 0 < θ * b ^ 2 := by positivity
  have h1 : ∑ x, ∑ y, (w x * w y - (θ * b ^ 2)⁻¹ * (w x * w y * ‖a x - a y‖ ^ 2))
      ≤ ∑ x, ∑ y, w x * w y * I (‖a x - a y‖ ^ 2 ≤ θ * b ^ 2) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => by
      rw [mul_left_comm, ← mul_one_sub]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw x) (hw y))
      by_cases h : ‖a x - a y‖ ^ 2 ≤ θ * b ^ 2
      · rw [I_pos h]; exact sub_le_self _ (by positivity)
      · rw [I_neg h, sub_nonpos, le_inv_mul_iff₀ hp]; linarith
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (iid_sq w a b hw ha) (inv_nonneg.mpr hp.le)
  have h3 : (θ * b ^ 2)⁻¹ * (2 * b ^ 2 * (∑ x, w x) ^ 2) = 2 / θ * (∑ x, w x) ^ 2 := by field_simp
  nlinarith

/-- Pr[|a-a'|^2 ≤ (17/8) b^2] ≥ 1/17 -/
theorem iid_17 {w : X → ℝ} (hw : IsLaw w) (a : X → E) {b : ℝ} (hb : 0 < b)
    (ha : ∀ x, w x ≠ 0 → ‖a x‖ ≤ b) :
    1 / 17 ≤ ∑ x, ∑ y, w x * w y * I (‖a x - a y‖ ^ 2 ≤ 17 / 8 * b ^ 2) := by
  have := iid_markov w a hb (θ := 17 / 8) (by norm_num) hw.nonneg ha
  rw [hw.sum] at this
  linarith

theorem le_146 {x b : ℝ} (hb : 0 ≤ b) (h : x ^ 2 ≤ 17 / 8 * b ^ 2) : x ≤ 1.46 * b :=
  (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2
end iid

/-- solving for eps -/
theorem solve {ε n p A : ℝ} (hn : 0 < n) (hp : 0 ≤ p) (h : ε * (ε / n - p) ≤ A) :
    ε ≤ n * p + Real.sqrt (n * A) := by
  rcases le_total ε (n * p) with h1 | h1
  · linarith [Real.sqrt_nonneg (n * A)]
  · have h2 : ε * (ε - n * p) ≤ n * A := by
      have : ε * (ε - n * p) = n * (ε * (ε / n - p)) := by field_simp
      rw [this]; gcongr
    have : ε - n * p ≤ Real.sqrt (n * A) := Real.le_sqrt_of_sq_le (by
      nlinarith [mul_nonneg (mul_nonneg hn.le hp) (sub_nonneg.mpr h1)])
    linarith

/-! ### the fork -/
variable {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C] [Nonempty C] {N : ℕ}

/-- answers before position i from h, the others from h' -/
def mix (i : Fin N) (h h' : Fin N → C) : Fin N → C := fun k => if k < i then h k else h' k
theorem mix_mix (i : Fin N) (g h g' h' : Fin N → C) : mix i (mix i g h) (mix i g' h') = mix i g h' := by
  funext k; unfold mix; split_ifs <;> rfl
theorem mix_mix' (i : Fin N) (g h h' : Fin N → C) : mix i (mix i g h) h' = mix i g h' := by
  funext k; unfold mix; split_ifs <;> rfl
theorem mix_self (i : Fin N) (g : Fin N → C) : mix i g g = g := by funext k; simp [mix]
theorem mix_at (i : Fin N) (g h : Fin N → C) : mix i g h i = h i := by simp [mix]

local notation "U" => unif (Fin N → C)

theorem remix (i : Fin N) (F : (Fin N → C) → ℝ) :
    Ex U F = Ex U fun g => Ex U fun h => F (mix i g h) := by
  have inv : Involutive (fun z : (Fin N → C) × (Fin N → C) => (mix i z.1 z.2, mix i z.2 z.1)) :=
    fun z => by simp [mix_mix, mix_self]
  have h := Equiv.sum_comp inv.toPerm (fun z => F z.1)
  simp only [Involutive.coe_toPerm, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum] at h
  have hN : (Fintype.card (Fin N → C) : ℝ) ≠ 0 := by positivity
  simp only [Ex, unif, ← mul_sum, h]; field_simp

theorem Ex_eval {W : Type*} [Fintype W] [DecidableEq W] (w : W) (F : C → ℝ) :
    Ex (unif (W → C)) (fun H => F (H w)) = Ex (unif C) F := by
  have := resample w (fun H : W → C => F (H w))
  simp only [update_self] at this
  exact this.trans (Ex_const unif_isLaw _)

variable (μ : Ω → ℝ) (J : Ω → (Fin N → C) → Option (Fin N))

/-- success probability of the algorithm: coins (instance included) ω ~ μ, answers uniform;
J = some i means "success, and the challenge comes from answer i" -/
noncomputable def succ : ℝ := Ex μ fun ω => Ex U fun h => I (∃ i, J ω h = some i)

/-- the forking experiment: run on h, get i, rerun on (h_{<i}, h'_{≥i}) with the same coins;
probability that both succeed at i and P holds of the two runs -/
noncomputable def forkPr (P : Ω → (Fin N → C) → (Fin N → C) → Prop) : ℝ :=
  Ex μ fun ω => Ex U fun h => Ex U fun h' =>
    I (∃ i, J ω h = some i ∧ J ω (mix i h h') = some i ∧ P ω h (mix i h h'))

variable {μ J}

theorem succ_eq : succ μ J = ∑ i, Ex μ fun ω => Ex U fun h => I (J ω h = some i) := by
  have : ∀ ω h, I (∃ i, J ω h = some i) = ∑ i, I (J ω h = some i) := fun ω h => by
    simpa using I_exists (J ω h) fun _ => True
  simp only [succ, this, Ex_sum]

theorem forkPr_eq (P : Ω → (Fin N → C) → (Fin N → C) → Prop) : forkPr μ J P =
    ∑ i, Ex μ fun ω => Ex U fun h => Ex U fun h' =>
      I (J ω h = some i ∧ J ω (mix i h h') = some i ∧ P ω h (mix i h h')) := by
  simp only [forkPr, I_exists, Ex_sum]

theorem forkPr_le_add (hμ : IsLaw μ) {P P1 P2 : Ω → (Fin N → C) → (Fin N → C) → Prop}
    (h : ∀ ω i h h', J ω h = some i → J ω (mix i h h') = some i → P ω h (mix i h h') →
      P1 ω h (mix i h h') ∨ P2 ω h (mix i h h')) :
    forkPr μ J P ≤ forkPr μ J P1 + forkPr μ J P2 := by
  simp only [forkPr, ← Ex_add]
  refine Ex_mono hμ fun ω => Ex_mono unif_isLaw fun g => Ex_mono unif_isLaw fun g' => I_le_add ?_
  rintro ⟨i, h1, h2, h3⟩
  exact (h ω i g g' h1 h2 h3).imp (fun x => ⟨i, h1, h2, x⟩) fun x => ⟨i, h1, h2, x⟩

/-- given (coins, prefix) the two runs are i.i.d.; S is the set of possible fork positions -/
theorem fork_core (hμ : IsLaw μ) (S : Finset (Fin N)) (hS : ∀ ω h i, J ω h = some i → i ∈ S)
    {Q γ : ℝ} (hQ : 0 < Q) (hSQ : (S.card : ℝ) ≤ Q) (hγ : 0 ≤ γ) (P : Ω → (Fin N → C) → (Fin N → C) → Prop)
    (hP : ∀ ω i g, γ * (Ex U fun h => I (J ω (mix i g h) = some i)) ^ 2 ≤ Ex U fun h => Ex U fun h' =>
      I (J ω (mix i g h) = some i ∧ J ω (mix i g h') = some i ∧ P ω (mix i g h) (mix i g h'))) :
    γ * succ μ J ^ 2 / Q ≤ forkPr μ J P := by
  have hU : IsLaw U := unif_isLaw
  set e : Fin N → ℝ := fun i => Ex μ fun ω => Ex U fun h => I (J ω h = some i) with he
  have h1 : succ μ J = ∑ i ∈ S, e i := by
    rw [succ_eq]
    refine (sum_subset (subset_univ S) fun i _ hi => ?_).symm
    have : ∀ ω h, I (J ω h = some i) = 0 := fun ω h => I_neg fun x => hi (hS ω h i x)
    simp [this, Ex]
  have h2 : succ μ J ^ 2 ≤ Q * ∑ i, e i ^ 2 := by
    rw [h1]
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul hSQ
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _) hQ.le)
  have h3 : γ * ∑ i, e i ^ 2 ≤ forkPr μ J P := by
    rw [forkPr_eq, mul_sum]
    refine sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (Ex_sq hμ _) hγ).trans ?_
    rw [← Ex_mul]
    refine Ex_mono hμ fun ω => ?_
    conv_rhs => rw [remix i]
    rw [remix i]
    refine (mul_le_mul_of_nonneg_left (Ex_sq hU _) hγ).trans ?_
    rw [← Ex_mul]
    refine Ex_mono hU fun g => ?_
    simpa only [mix_mix'] using hP ω i g
  rw [div_le_iff₀ hQ]
  nlinarith [mul_le_mul_of_nonneg_left h2 hγ, mul_le_mul_of_nonneg_left h3 hQ.le]

variable {E C' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fork_close (hμ : IsLaw μ) (S : Finset (Fin N)) (hS : ∀ ω h i, J ω h = some i → i ∈ S)
    {Q b θ : ℝ} (hQ : 0 < Q) (hSQ : (S.card : ℝ) ≤ Q) (hb : 0 < b) (hθ : 2 ≤ θ)
    (a : Ω → (Fin N → C) → E) (ha : ∀ ω h i, J ω h = some i → ‖a ω h‖ ≤ b) :
    (1 - 2 / θ) * succ μ J ^ 2 / Q ≤ forkPr μ J fun ω h h' => ‖a ω h - a ω h'‖ ^ 2 ≤ θ * b ^ 2 := by
  have hU : IsLaw U := unif_isLaw
  have h0 : 0 < θ := by linarith
  refine fork_core hμ S hS hQ hSQ (by rw [sub_nonneg, div_le_one h0]; exact hθ) _ fun ω i g => ?_
  refine (iid_markov (fun h => U h * I (J ω (mix i g h) = some i)) (fun h => a ω (mix i g h)) hb h0
    (fun h => mul_nonneg (hU.nonneg _) (I_nonneg _)) fun h hh => ?_).trans (le_of_eq ?_)
  · by_contra hc
    exact hh (by rw [I_neg fun x => hc (ha _ _ _ x), mul_zero])
  · simp only [Ex, I_and, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- equal challenges: c is related to the forked answer, and a fresh answer is related to any fixed
value w.p. ≤ p -/
theorem fork_same (hμ : IsLaw μ) (c : Ω → (Fin N → C) → C') (rel : C' → C → Prop) {p : ℝ}
    (hc : ∀ ω h i, J ω h = some i → rel (c ω h) (h i)) (hp : ∀ x, Ex (unif C) (fun y => I (rel x y)) ≤ p) :
    forkPr μ J (fun ω h h' => c ω h = c ω h') ≤ p * succ μ J := by
  have hU : IsLaw U := unif_isLaw
  rw [forkPr_eq, succ_eq, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [← Ex_mul]
  refine Ex_mono hμ fun ω => Ex_mono hU fun h => ?_
  simp only [I_and (J ω h = some i), Ex_mul]
  rw [mul_comm p]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hp (c ω h))) (I_nonneg _)
  rw [← Ex_eval (C := C) i]
  refine Ex_mono hU fun h' => I_mono ?_
  rintro ⟨h1, h2⟩
  have := hc _ _ _ h1
  rwa [← h2, mix_at] at this

/-- **General forking bound with the i.i.d. norm gain**: eps (eps/(17 Q) - p). -/
theorem fork17 (hμ : IsLaw μ) (S : Finset (Fin N)) (hS : ∀ ω h i, J ω h = some i → i ∈ S)
    {Q b p : ℝ} (hQ : 0 < Q) (hSQ : (S.card : ℝ) ≤ Q) (hb : 0 < b)
    (a : Ω → (Fin N → C) → E) (ha : ∀ ω h i, J ω h = some i → ‖a ω h‖ ≤ b)
    (c : Ω → (Fin N → C) → C') (rel : C' → C → Prop)
    (hc : ∀ ω h i, J ω h = some i → rel (c ω h) (h i)) (hp : ∀ x, Ex (unif C) (fun y => I (rel x y)) ≤ p) :
    succ μ J * (succ μ J / (17 * Q) - p)
      ≤ forkPr μ J fun ω h h' => ‖a ω h - a ω h'‖ ^ 2 ≤ 17 / 8 * b ^ 2 ∧ c ω h ≠ c ω h' := by
  have h1 := fork_close hμ S hS hQ hSQ hb (θ := 17 / 8) (by norm_num) a ha
  have h2 := fork_same hμ c rel hc hp
  have h3 := forkPr_le_add (J := J) hμ (P := fun ω h h' => ‖a ω h - a ω h'‖ ^ 2 ≤ 17 / 8 * b ^ 2)
    (P1 := fun ω h h' => ‖a ω h - a ω h'‖ ^ 2 ≤ 17 / 8 * b ^ 2 ∧ c ω h ≠ c ω h')
    (P2 := fun ω h h' => c ω h = c ω h') fun ω i h h' _ _ x => by
      by_cases e : c ω h = c ω (mix i h h')
      exacts [Or.inr e, Or.inl ⟨x, e⟩]
  have : succ μ J * (succ μ J / (17 * Q) - p) = (1 - 2 / (17 / 8)) * succ μ J ^ 2 / Q - p * succ μ J := by
    field_simp; ring
  linarith

/-- orbits of a finite group: p = |G|/|Ch| -/
theorem orbit_prob (G : Type*) [Group G] [Fintype G] [MulAction G C] (x : C) :
    Ex (unif C) (fun y => I (∃ g : G, x = g • y)) ≤ Fintype.card G / Fintype.card C := by
  refine (Ex_mono unif_isLaw (G := fun y => ∑ g : G, I (y = g⁻¹ • x)) fun y => ?_).trans (le_of_eq ?_)
  · by_cases h : ∃ g : G, x = g • y
    · rw [I_pos h]
      obtain ⟨g, hg⟩ := h
      refine le_trans (I_pos (p := y = g⁻¹ • x) (by simp [hg])).ge
        (single_le_sum (f := fun g : G => I (y = g⁻¹ • x)) (fun _ _ => I_nonneg _) (mem_univ g))
    · rw [I_neg h]; exact sum_nonneg fun _ _ => I_nonneg _
  · rw [Ex_sum]; simp [Ex, I, unif, div_eq_mul_inv]

end ListRejectionSig.Fork

#print axioms ListRejectionSig.Fork.iid_law
#print axioms ListRejectionSig.Fork.iid_markov
#print axioms ListRejectionSig.Fork.iid_17
#print axioms ListRejectionSig.Fork.le_146
#print axioms ListRejectionSig.Fork.solve
#print axioms ListRejectionSig.Fork.fork_close
#print axioms ListRejectionSig.Fork.fork_same
#print axioms ListRejectionSig.Fork.fork17
#print axioms ListRejectionSig.Fork.orbit_prob
