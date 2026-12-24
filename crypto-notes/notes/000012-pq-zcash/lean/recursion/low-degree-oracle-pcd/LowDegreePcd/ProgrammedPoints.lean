import LowDegreePcd.DeterminedPoints
/-! Runs with programmed points. The law of the final oracle is the uniform law tilted by wt. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle
variable {F Φ Y : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]

lemma of_filter {α} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {a} (h : a ∈ @filter α p i s) : p a :=
  (mem_filter.1 h).2
lemma Agree.symm {U : Submodule F Φ} {f g : Φ →ₗ[F] Y} (h : Agree U f g) : Agree U g f :=
  fun u hu => (h u hu).symm

lemma exists_dual (U : Submodule F Φ) (φ : Φ) :
    ∃ q : Φ →ₗ[F] F, φ ∉ U → (∀ u ∈ U, q u = 0) ∧ q φ = 1 := by
  by_cases h : φ ∈ U
  · exact ⟨0, fun h' => absurd h h'⟩
  · obtain ⟨g, a, b⟩ := exists_shift (Y := F) (ι := Unit) U (fun _ => φ) (fun c hc => by
      funext i
      by_contra hne
      apply h
      simp only [univ_unique, sum_singleton] at hc
      exact (Submodule.smul_mem_iff _ hne).1 hc) (fun _ => 1)
    exact ⟨g, fun _ => ⟨a, b ()⟩⟩
def dualAt (U : Submodule F Φ) (φ : Φ) : Φ →ₗ[F] F := (exists_dual U φ).choose
/-- reset the value at φ to y without touching U -/
def reset (U : Submodule F Φ) (φ : Φ) (f : Φ →ₗ[F] Y) (y : Y) : Φ →ₗ[F] Y :=
  f + (dualAt U φ).smulRight (y - f φ)
lemma reset_agree {U : Submodule F Φ} {φ} (h : φ ∉ U) (f : Φ →ₗ[F] Y) (y) : Agree U f (reset U φ f y) :=
  fun u hu => by simp [reset, dualAt, ((exists_dual U φ).choose_spec h).1 u hu]
lemma reset_val {U : Submodule F Φ} {φ} (h : φ ∉ U) (f : Φ →ₗ[F] Y) (y) : reset U φ f y φ = y := by
  simp [reset, dualAt, ((exists_dual U φ).choose_spec h).2]
lemma reset_reset {U : Submodule F Φ} {φ} (h : φ ∉ U) (f : Φ →ₗ[F] Y) (y) :
    reset U φ (reset U φ f y) (f φ) = f := by
  conv_lhs => rw [reset, reset_val h, reset]
  ext x; simp only [LinearMap.add_apply, LinearMap.smulRight_apply, smul_sub]; abel

variable [Fintype (Φ →ₗ[F] Y)] [Fintype Y]
/-- mean over Y -/
def mean (ψ : Y → ℝ) : ℝ := (∑ y, ψ y) / Fintype.card Y
lemma cardY_pos : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos

/-- **Line averaging**: on the coset fixed by U, f = f' + q y with y = f φ uniform and independent. -/
theorem line_avg (G : (Φ →ₗ[F] Y) → Prop) (U : (Φ →ₗ[F] Y) → Submodule F Φ) (φ : (Φ →ₗ[F] Y) → Φ)
    (meas : ∀ f g, G f → Agree (U f) f g → G g ∧ U g = U f ∧ φ g = φ f)
    (ind : ∀ f, G f → φ f ∉ U f) (ψ : (Φ →ₗ[F] Y) → ℝ) :
    ∑ f ∈ univ.filter G, ψ f = ∑ f ∈ univ.filter G, mean fun y => ψ (reset (U f) (φ f) f y) := by
  unfold mean
  rw [← sum_div, eq_div_iff cardY_pos.ne', sum_mul, ← sum_product']
  have : ∑ f ∈ univ.filter G, ψ f * Fintype.card Y = ∑ x ∈ univ.filter G ×ˢ (univ : Finset Y), ψ x.1 := by
    rw [sum_product]; simp [mul_comm]
  rw [this]
  have inv : ∀ x ∈ univ.filter G ×ˢ (univ : Finset Y),
      (reset (U (reset (U x.1) (φ x.1) x.1 x.2)) (φ (reset (U x.1) (φ x.1) x.1 x.2))
        (reset (U x.1) (φ x.1) x.1 x.2) (x.1 (φ x.1)),
        (reset (U x.1) (φ x.1) x.1 x.2) (φ (reset (U x.1) (φ x.1) x.1 x.2))) = x := by
    intro x hx
    have a := (mem_filter.1 (mem_product.1 hx).1).2
    obtain ⟨_, m2, m3⟩ := meas _ _ a (reset_agree (ind _ a) x.1 x.2)
    rw [m2, m3, reset_reset (ind _ a), reset_val (ind _ a)]
  have mem : ∀ x ∈ univ.filter G ×ˢ (univ : Finset Y),
      (reset (U x.1) (φ x.1) x.1 x.2, x.1 (φ x.1)) ∈ univ.filter G ×ˢ (univ : Finset Y) := by
    intro x hx
    have a := (mem_filter.1 (mem_product.1 hx).1).2
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (meas _ _ a (reset_agree (ind _ a) x.1 x.2)).1⟩, mem_univ _⟩
  symm
  exact sum_nbij' (fun x => (reset (U x.1) (φ x.1) x.1 x.2, x.1 (φ x.1)))
    (fun x => (reset (U x.1) (φ x.1) x.1 x.2, x.1 (φ x.1))) mem mem inv inv (fun _ _ => rfl)

/-- A run in which step j+1 may program a functional φ: if φ is outside the span, its answer is drawn
with density ν relative to the uniform law (ν = |Y|·1_{y} fixes it). If φ is inside, the step is
refused and (convention) answered from f. -/
structure PRun (F Φ Y : Type*) [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]
    [Fintype Y] extends Run F Φ Y where
  prog : ℕ → (Φ →ₗ[F] Y) → Option (Φ × (Y → ℝ))
  prog_meas : ∀ j f g, Agree (S j f) f g → prog j g = prog j f
  prog_span : ∀ j f φ ν, prog j f = some (φ, ν) → S (j+1) f = S j f ⊔ F ∙ φ
  prog_nonneg : ∀ j f φ ν, prog j f = some (φ, ν) → ∀ y, 0 ≤ ν y
  prog_mean : ∀ j f φ ν, prog j f = some (φ, ν) → mean ν = 1

namespace PRun
variable (R : PRun F Φ Y)
def fac (j : ℕ) (f : Φ →ₗ[F] Y) : ℝ :=
  match R.prog j f with
  | none => 1
  | some (φ, ν) => if φ ∈ R.S j f then 1 else ν (f φ)
def wt (j : ℕ) (f : Φ →ₗ[F] Y) : ℝ := ∏ i ∈ range j, R.fac i f
/-- probability of A when the run stops after j steps and f is the uniform completion -/
def M (j : ℕ) (A : (Φ →ₗ[F] Y) → Prop) : ℝ :=
  (∑ f ∈ univ.filter A, R.wt j f) / Fintype.card (Φ →ₗ[F] Y)

omit [Fintype (Φ →ₗ[F] Y)] in
lemma fac_nonneg (j f) : 0 ≤ R.fac j f := by
  unfold fac
  split
  · exact zero_le_one
  · rename_i h; split_ifs
    · exact zero_le_one
    · exact R.prog_nonneg _ _ _ _ h _
lemma wt_nonneg (j f) : 0 ≤ R.wt j f := prod_nonneg fun i _ => R.fac_nonneg i f
lemma fac_meas (j f g) (h : Agree (R.S (j+1) f) f g) : R.fac j g = R.fac j f := by
  have h0 := h.mono (R.mono j f)
  unfold fac
  rw [R.prog_meas j f g h0, R.meas0 j f g h0]
  split
  · rfl
  · rename_i φ ν hp
    rw [h φ (by rw [R.prog_span _ _ _ _ hp]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))]
lemma wt_meas (j f g) (h : Agree (R.S j f) f g) : R.wt j g = R.wt j f :=
  prod_congr rfl fun i hi => R.fac_meas i f g (h.mono (R.mono' f (mem_range.1 hi)))
lemma wt_succ (j f) : R.wt (j+1) f = R.wt j f * R.fac j f := prod_range_succ _ _

lemma M_eq (j A) : R.M j A = (∑ f, if A f then R.wt j f else 0) / Fintype.card (Φ →ₗ[F] Y) := by
  unfold M; rw [sum_filter]
lemma M_nonneg (j A) : 0 ≤ R.M j A := div_nonneg (sum_nonneg fun f _ => R.wt_nonneg j f) (by positivity)
lemma M_mono {j} {A B : (Φ →ₗ[F] Y) → Prop} (h : ∀ f, A f → B f) : R.M j A ≤ R.M j B := by
  unfold M
  refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_ fun f _ _ => R.wt_nonneg j f)
    (by positivity)
  intro f hf; exact mem_filter.2 ⟨mem_univ _, h f (mem_filter.1 hf).2⟩
lemma M_split (j) (A B : (Φ →ₗ[F] Y) → Prop) :
    R.M j A = R.M j (fun f => A f ∧ B f) + R.M j (fun f => A f ∧ ¬ B f) := by
  simp only [M_eq]; rw [← add_div, ← sum_add_distrib]; congr 1
  refine sum_congr rfl fun ω _ => ?_
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB]
lemma M_or (j) (A B : (Φ →ₗ[F] Y) → Prop) : R.M j (fun f => A f ∨ B f) ≤ R.M j A + R.M j B := by
  rw [R.M_split j _ A]
  exact add_le_add (R.M_mono fun _ h => h.2) (R.M_mono fun _ h => h.1.resolve_left h.2)
lemma M_exists (j) {ι : Type*} (I : Finset ι) (A : ι → (Φ →ₗ[F] Y) → Prop) :
    R.M j (fun f => ∃ i ∈ I, A i f) ≤ ∑ i ∈ I, R.M j (A i) := by
  induction I using Finset.induction_on with
  | empty => simp [M]
  | insert a s ha ih =>
    rw [sum_insert ha]
    refine le_trans (R.M_mono ?_) ((R.M_or j (A a) _).trans (add_le_add le_rfl ih))
    intro ω ⟨i, hi, h⟩
    rcases mem_insert.1 hi with rfl | hi
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, h⟩
lemma M_zero (A) : R.M 0 A = P A := by simp [M, P, wt]
/-- without programs M is the uniform probability -/
lemma M_noprog (h : ∀ j f, R.prog j f = none) (j A) : R.M j A = P A := by
  simp [M, P, wt, fac, h]

/-- the programmed functional and density, as total functions -/
def pφ (j : ℕ) (f : Φ →ₗ[F] Y) : Φ := ((R.prog j f).getD (0, 0)).1
def pν (j : ℕ) (f : Φ →ₗ[F] Y) : Y → ℝ := ((R.prog j f).getD (0, 0)).2
lemma prog_eq {j f} (h : (R.prog j f).isSome) : R.prog j f = some (R.pφ j f, R.pν j f) := by
  unfold pφ pν; cases hp : R.prog j f with
  | none => simp [hp] at h
  | some x => rfl

/-- a fresh programmed value has law ν given any U that misses the point -/
lemma prog_step (j) (A : (Φ →ₗ[F] Y) → Prop) (U : (Φ →ₗ[F] Y) → Submodule F Φ)
    (meas : ∀ f g, A f → Agree (U f) f g → A g ∧ U g = U f) (le : ∀ f, A f → R.S j f ≤ U f)
    (fr : ∀ f, A f → (R.prog j f).isSome ∧ R.pφ j f ∉ U f) (χ : (Φ →ₗ[F] Y) → Y → ℝ)
    (hχ : ∀ f g, A f → Agree (U f) f g → χ g = χ f) :
    ∑ f ∈ univ.filter A, R.wt (j+1) f * χ f (f (R.pφ j f)) =
      ∑ f ∈ univ.filter A, R.wt j f * mean fun y => R.pν j f y * χ f y := by
  have pm : ∀ f g, A f → Agree (U f) f g → R.prog j g = R.prog j f :=
    fun f g a b => R.prog_meas j f g (b.mono (le f a))
  rw [line_avg A U (R.pφ j) (fun f g a b => ⟨(meas f g a b).1, (meas f g a b).2, by
    unfold pφ; rw [pm f g a b]⟩) (fun f a => (fr f a).2)]
  refine sum_congr rfl fun f hf => ?_
  have a := (mem_filter.1 hf).2
  unfold mean
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  have b := reset_agree (fr f a).2 f y
  have b0 := b.mono (le f a)
  have e1 : R.pφ j (reset (U f) (R.pφ j f) f y) = R.pφ j f := by
    conv_lhs => unfold pφ
    erw [pm f _ a b]; rfl
  beta_reduce
  rw [wt_succ, R.wt_meas j f _ b0, e1, reset_val (fr f a).2, hχ f _ a b, mul_assoc]
  congr 2
  unfold fac
  rw [pm f _ a b, R.prog_eq (fr f a).1, R.meas0 j f _ b0]
  simp only
  rw [if_neg fun h => (fr f a).2 (le f a h), reset_val (fr f a).2]

lemma fac_one {j f} (h : ¬ ((R.prog j f).isSome ∧ R.pφ j f ∉ R.S j f)) : R.fac j f = 1 := by
  by_cases c : (R.prog j f).isSome
  · unfold fac; rw [R.prog_eq c]; simp only
    rw [if_pos (by by_contra x; exact h ⟨c, x⟩)]
  · unfold fac; rw [Option.not_isSome_iff_eq_none.1 c]

/-- one step keeps the probability of an event of f|U if the program there misses U -/
lemma M_step (j) (A : (Φ →ₗ[F] Y) → Prop) (U : (Φ →ₗ[F] Y) → Submodule F Φ)
    (meas : ∀ f g, A f → Agree (U f) f g → A g ∧ U g = U f) (le : ∀ f, A f → R.S j f ≤ U f)
    (fr : ∀ f, A f → (R.prog j f).isSome → R.pφ j f ∉ R.S j f → R.pφ j f ∉ U f) :
    R.M (j+1) A = R.M j A := by
  rw [R.M_split (j+1) A (fun f => (R.prog j f).isSome ∧ R.pφ j f ∉ R.S j f),
    R.M_split j A (fun f => (R.prog j f).isSome ∧ R.pφ j f ∉ R.S j f)]
  congr 1
  · have := R.prog_step j (fun f => A f ∧ (R.prog j f).isSome ∧ R.pφ j f ∉ R.S j f) U
      (fun f g a b => by
        have b0 := b.mono (le f a.1)
        refine ⟨⟨(meas f g a.1 b).1, ?_⟩, (meas f g a.1 b).2⟩
        unfold pφ; rw [R.prog_meas j f g b0, R.meas0 j f g b0]; exact a.2)
      (fun f a => le f a.1) (fun f a => ⟨a.2.1, fr f a.1 a.2.1 a.2.2⟩) (fun _ _ => 1) (fun _ _ _ _ => rfl)
    unfold M; congr 1
    simp only [mul_one] at this
    refine Eq.trans (by convert this) (sum_congr (by congr) fun f hf => ?_)
    rw [R.prog_mean j f _ _ (R.prog_eq (of_filter hf).2.1), mul_one]
  · unfold M; congr 1
    refine sum_congr rfl fun f hf => ?_
    rw [wt_succ, R.fac_one (of_filter hf).2, mul_one]

/-- martingale: events of view j keep their probability -/
theorem mart {j n} (h : j ≤ n) (A : (Φ →ₗ[F] Y) → Prop)
    (meas : ∀ f g, A f → Agree (R.S j f) f g → A g) : R.M n A = R.M j A := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [R.M_step n A (R.S n) (fun f g a b => ⟨meas f g a (b.mono (R.mono' f h)), R.meas0 n f g b⟩)
      (fun _ _ => le_rfl) (fun _ _ _ x => x), ih]
theorem total (n) : R.M n (fun _ => True) = 1 := by
  rw [R.mart (Nat.zero_le n) _ (fun _ _ _ _ => trivial), M_zero]
  unfold P; rw [filter_true, card_univ, div_self]
  exact_mod_cast Fintype.card_ne_zero

/-- **Insertion**: an event of f|U, on runs whose later programs miss U, has at most its
probability under the uniform completion at step j -/
theorem ins {j n} (h : j ≤ n) (A : (Φ →ₗ[F] Y) → Prop) (U : (Φ →ₗ[F] Y) → Submodule F Φ)
    (meas : ∀ f g, A f → Agree (U f) f g → A g ∧ U g = U f) :
    R.M n (fun f => A f ∧ ∀ i, j ≤ i → i < n → (R.prog i f).isSome → R.pφ i f ∉ R.S i f ⊔ U f)
      ≤ R.M j A := by
  induction n, h using Nat.le_induction with
  | base => exact R.M_mono fun _ a => a.1
  | succ n h ih =>
    rw [R.M_step n _ (fun f => R.S n f ⊔ U f) ?_ (fun _ _ => le_sup_left)
      (fun f a b _ => a.2 n h (by omega) b)]
    · exact le_trans (R.M_mono fun f a => ⟨a.1, fun i x y => a.2 i x (by omega)⟩) ih
    · intro f g a b
      obtain ⟨m1, m2⟩ := meas f g a.1 (b.mono le_sup_right)
      refine ⟨⟨m1, fun i x y => ?_⟩, by rw [m2, R.meas0 n f g (b.mono le_sup_left)]⟩
      have b0 : Agree (R.S i f) f g := b.mono (le_sup_left.trans' (R.mono' f (by omega)))
      unfold pφ
      rw [m2, R.meas0 i f g b0, R.prog_meas i f g b0]; exact a.2 i x y

theorem masterM (j) (G : (Φ →ₗ[F] Y) → Prop) (U : (Φ →ₗ[F] Y) → Submodule F Φ) (φ : (Φ →ₗ[F] Y) → Φ)
    (Bad : (Φ →ₗ[F] Y) → Y → Prop) (ε : ℝ)
    (meas : ∀ f g, G f → Agree (U f) f g → G g ∧ U g = U f ∧ φ g = φ f ∧ Bad g = Bad f)
    (le : ∀ f, G f → R.S j f ≤ U f)
    (ind : ∀ f, G f → φ f ∉ U f) (den : ∀ f, G f → P (Bad f) ≤ ε) :
    R.M j (fun f => G f ∧ Bad f (f (φ f))) ≤ ε * R.M j G := by
  have := line_avg G U φ (fun f g a b => ⟨(meas f g a b).1, (meas f g a b).2.1, (meas f g a b).2.2.1⟩) ind
    (fun f => if Bad f (f (φ f)) then R.wt j f else 0)
  unfold M
  rw [← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← sum_filter, filter_filter] at this
  refine le_trans (le_of_eq (by convert this)) (sum_le_sum fun f hf => ?_)
  have a := (mem_filter.1 hf).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (den f a) (R.wt_nonneg j f))
  rw [P_eq_sum, div_mul_eq_mul_div, sum_mul]
  unfold mean; congr 1
  refine sum_congr rfl fun y _ => ?_
  have b := reset_agree (ind f a) f y
  obtain ⟨_, _, m3, m4⟩ := meas f _ a b
  beta_reduce
  rw [m3, m4, reset_val (ind f a), R.wt_meas j f _ (b.mono (le f a))]
  split_ifs <;> simp

/-- charging under M: at most B charged (step, item) pairs on every run -/
theorem chargeM {ι : Type*} [Fintype ι] (n B : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (C E : ι → (Φ →ₗ[F] Y) → Prop)
    (hB : ∀ f, (univ.filter fun i => C i f).card ≤ B) (h : ∀ i, R.M n (E i) ≤ ε * R.M n (C i)) :
    R.M n (fun f => ∃ i, E i f) ≤ ε * B := by
  refine le_trans (R.M_mono fun f ⟨i, x⟩ => ⟨i, mem_univ i, x⟩) ((R.M_exists n univ E).trans ?_)
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hε
  have t := R.total n
  simp only [M_eq] at t ⊢
  rw [← sum_div, sum_comm, ← mul_one (B:ℝ), ← t, ← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun f _ => ?_) (by positivity)
  rw [← sum_filter, sum_const, nsmul_eq_mul, if_pos trivial]
  refine mul_le_mul_of_nonneg_right ?_ (R.wt_nonneg n f)
  exact_mod_cast (by convert hB f)
end PRun
end LowDegreeOracle
#print axioms LowDegreeOracle.line_avg
#print axioms LowDegreeOracle.PRun.mart
#print axioms LowDegreeOracle.PRun.ins
#print axioms LowDegreeOracle.PRun.chargeM
