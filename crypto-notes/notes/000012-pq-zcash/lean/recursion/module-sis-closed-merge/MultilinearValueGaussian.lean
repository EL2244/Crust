import Mathlib
import GaussianFourierWeights

set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Finset
namespace MultilinearGauss
open Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F]

abbrev Cube (k : ℕ) := Fin k → Bool
/-- multilinear extension x~(r) -/
def mle {k : ℕ} (x : Cube k → F) (r : Fin k → F) : F :=
  ∑ u, x u * ∏ i, if u i then r i else 1 - r i
def ind (P : Prop) : ℝ := if P then 1 else 0
/-- expectation over uniform r in F^k -/
def avg (k : ℕ) (f : (Fin k → F) → ℝ) : ℝ := (∑ r, f r) / (Fintype.card F : ℝ) ^ k
/-- expectation over x with iid entries of law w -/
def Ex (w : F → ℝ) (I : Type) [Fintype I] (f : (I → F) → ℝ) : ℝ :=
  ∑ x : I → F, (∏ i, w (x i)) * f x

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_forall {J : Type} [Fintype J] (P : J → Prop) : ind (∀ j, P j) = ∏ j, ind (P j) := by
  unfold ind
  by_cases h : ∀ j, P j
  · simp [h]
  · rw [if_neg h]; push Not at h; obtain ⟨j, hj⟩ := h
    exact (Finset.prod_eq_zero (mem_univ j) (by simp [hj])).symm
lemma qpos : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos

lemma avg_mono {k} {f g : (Fin k → F) → ℝ} (h : ∀ r, f r ≤ g r) : avg k f ≤ avg k g := by
  unfold avg; gcongr with r; exact h r
lemma avg_add {k} (f g : (Fin k → F) → ℝ) : avg k (fun r => f r + g r) = avg k f + avg k g := by
  unfold avg; rw [sum_add_distrib, add_div]
lemma avg_mul {k} (c : ℝ) (f : (Fin k → F) → ℝ) : avg k (fun r => c * f r) = c * avg k f := by
  unfold avg; rw [← mul_sum, mul_div_assoc]
lemma avg_const {k} (c : ℝ) : avg (F := F) k (fun _ => c) = c := by
  unfold avg; have := (pow_pos (qpos (F := F)) k).ne'
  simp
lemma avg_succ {k} (f : (Fin (k+1) → F) → ℝ) :
    avg (k+1) f = avg k (fun r => (∑ t, f (Fin.cons t r)) / Fintype.card F) := by
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => F)).sum_comp, Fintype.sum_prod_type_right,
    ← sum_div, div_div, pow_succ']
  rfl

omit [Fintype F] in
lemma mle_cons {k} (x : Cube (k+1) → F) (t : F) (r : Fin k → F) :
    mle x (Fin.cons t r) = (1 - t) * mle (fun u => x (Fin.cons false u)) r
      + t * mle (fun u => x (Fin.cons true u)) r := by
  unfold mle
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, mul_sum, mul_sum, add_comm]
  congr 1 <;> refine sum_congr rfl fun u _ => ?_ <;>
    simp [Fin.consEquiv, Fin.prod_univ_succ] <;> ring

omit [Fintype F] in
lemma mle_vertex {k} (x : Cube k → F) (v : Cube k) :
    mle x (fun i => if v i then 1 else 0) = x v := by
  unfold mle
  rw [sum_eq_single v]
  · rw [prod_eq_one, mul_one]; intro i _; cases h : v i <;> simp [h]
  · intro u _ hu
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    rw [prod_eq_zero (mem_univ i), mul_zero]
    cases h1 : u i <;> cases h2 : v i <;> simp_all
  · simp

def mleP {k} (x : Cube k → F) : MvPolynomial (Fin k) F :=
  ∑ u, MvPolynomial.C (x u) * ∏ i, if u i then MvPolynomial.X i else 1 - MvPolynomial.X i
omit [Fintype F] in
lemma eval_mleP {k} (x : Cube k → F) (r) : MvPolynomial.eval r (mleP x) = mle x r := by
  unfold mleP mle
  simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C]
  refine sum_congr rfl fun u _ => ?_
  congr 1; refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp
omit [Fintype F] in
lemma deg_mleP {k} (x : Cube k → F) : (mleP x).totalDegree ≤ k := by
  unfold mleP
  refine MvPolynomial.totalDegree_finsetSum_le fun u _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin k, 1 := by
        refine sum_le_sum fun i _ => ?_
        split_ifs
        · simp
        · refine (MvPolynomial.totalDegree_sub _ _).trans ?_; simp
    _ = k := by simp

lemma sz_minor {k} (a b c d : Cube k → F) (v : Cube k) (h : a v * d v ≠ b v * c v) :
    avg k (fun r => ind (mle a r * mle d r = mle b r * mle c r)) ≤ 2 * k / Fintype.card F := by
  set p := mleP a * mleP d - mleP b * mleP c with hp
  have he : ∀ r, MvPolynomial.eval r p = mle a r * mle d r - mle b r * mle c r := by
    intro r; simp [hp, eval_mleP]
  have h0 : p ≠ 0 := by
    intro h0; have := he (fun i => if v i then 1 else 0)
    rw [h0] at this; simp only [mle_vertex, map_zero] at this
    exact h (sub_eq_zero.mp this.symm)
  have hd : p.totalDegree ≤ 2 * k := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_ <;>
    linarith [deg_mleP a, deg_mleP b, deg_mleP c, deg_mleP d]
  have hs := MvPolynomial.schwartz_zippel_totalDegree h0 (univ : Finset F)
  have hs' := (NNRat.cast_le (K := ℝ)).mpr hs
  simp only [NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_pow, Fintype.piFinset_univ, card_univ] at hs'
  unfold avg ind
  rw [sum_boole]
  have : (filter (fun r => mle a r * mle d r = mle b r * mle c r) univ) =
      filter (fun r => MvPolynomial.eval r p = 0) univ := by
    ext r; simp [he, sub_eq_zero]
  rw [this]
  refine le_trans (by convert hs') ?_
  have := qpos (F := F)
  gcongr; exact_mod_cast hd

lemma root {ι : Type} (a b : ι → F) :
    (∑ t : F, ind (∀ i, (1 - t) * a i + t * b i = 0)) / Fintype.card F ≤
      ind (∀ i, a i = 0 ∧ b i = 0) + 1 / Fintype.card F * ind (∀ i j, a i * b j = b i * a j) := by
  have hq := qpos (F := F)
  by_cases h : ∀ i, a i = 0 ∧ b i = 0
  · have h1 : (∑ t : F, ind (∀ i, (1 - t) * a i + t * b i = 0)) ≤ Fintype.card F := by
      calc _ ≤ ∑ _t : F, (1:ℝ) := sum_le_sum fun t _ => ind_le_one _
        _ = _ := by simp
    have h2 : ind (∀ i, a i = 0 ∧ b i = 0) = 1 := if_pos h
    have h3 := ind_nonneg (∀ i j, a i * b j = b i * a j)
    rw [h2]
    have := (div_le_one hq).mpr h1
    have : 0 ≤ 1 / (Fintype.card F : ℝ) * ind (∀ i j, a i * b j = b i * a j) := by positivity
    linarith
  · have h2 : ind (∀ i, a i = 0 ∧ b i = 0) = 0 := if_neg h
    rw [h2, zero_add, one_div_mul_eq_div]
    gcongr
    by_cases ht : ∃ t : F, ∀ i, (1 - t) * a i + t * b i = 0
    · obtain ⟨t, ht⟩ := ht
      have h3 : ind (∀ i j, a i * b j = b i * a j) = 1 :=
        if_pos fun i j => by linear_combination (b j - a j) * ht i - (b i - a i) * ht j
      rw [h3, sum_eq_single t]
      · exact ind_le_one _
      · intro s _ hs
        refine if_neg fun hs' => h fun i => ?_
        have e : b i = a i := by
          have : (s - t) * (b i - a i) = 0 := by linear_combination hs' i - ht i
          rcases mul_eq_zero.mp this with e | e
          · exact absurd (sub_eq_zero.mp e) hs
          · exact sub_eq_zero.mp e
        have : a i = 0 := by have := ht i; rw [e] at this; linear_combination this
        exact ⟨this, e.trans this⟩
      · simp
    · exact (sum_eq_zero fun t _ => if_neg fun h' => ht ⟨t, h'⟩).trans_le (ind_nonneg _)

def splitE (ι : Type) (k : ℕ) : (ι × Bool) × Cube k ≃ ι × Cube (k+1) where
  toFun z := (z.1.1, Fin.cons z.1.2 z.2)
  invFun z := ((z.1, z.2 0), Fin.tail z.2)
  left_inv z := by simp
  right_inv z := by simp

/-- all blocks vanish at r -/
def Van {ι : Type} {k} (x : ι × Cube k → F) (r : Fin k → F) : Prop :=
  ∀ i, mle (fun u => x (i, u)) r = 0
/-- the disjoint 2x2 minors all vanish -/
def Deg {κ : Type} {k} (y : ((κ × Bool) × Bool) × Cube k → F) : Prop :=
  ∀ j u, y (((j, false), false), u) * y (((j, true), true), u)
    = y (((j, false), true), u) * y (((j, true), false), u)
/-- number of degenerate levels -/
def ND : (k : ℕ) → (κ : Type) → ((κ × Bool) × Cube k → F) → ℝ
  | 0, _, _ => 0
  | k+1, κ, x => ND k (κ × Bool) (x ∘ splitE _ k) + ind (Deg (x ∘ splitE _ k))

omit [Fintype F] in
lemma ND_cases : ∀ k κ (x : (κ × Bool) × Cube k → F), ND k κ x = 0 ∨ 1 ≤ ND k κ x
  | 0, _, _ => Or.inl rfl
  | k+1, κ, x => by
    have := ND_cases k (κ × Bool) (x ∘ splitE _ k)
    simp only [ND]; unfold ind
    split_ifs
    · right; rcases this with h | h <;> linarith
    · simpa using this

lemma step {ι : Type} {k} (x : ι × Cube (k+1) → F) :
    avg (k+1) (fun r => ind (Van x r)) ≤ avg k (fun r => ind (Van (x ∘ splitE ι k) r))
      + 1 / Fintype.card F * avg k (fun r => ind (∀ i j,
        mle (fun u => x (i, Fin.cons false u)) r * mle (fun u => x (j, Fin.cons true u)) r
        = mle (fun u => x (i, Fin.cons true u)) r * mle (fun u => x (j, Fin.cons false u)) r)) := by
  rw [avg_succ, ← avg_mul, ← avg_add]
  refine avg_mono fun r => ?_
  simp only [Van, mle_cons]
  refine (root _ _).trans ?_
  gcongr
  refine ind_mono fun h i => ?_
  obtain ⟨i, b⟩ := i
  cases b
  · exact (h i).1
  · exact (h i).2

lemma van_bound : ∀ k κ (x : (κ × Bool) × Cube k → F),
    avg k (fun r => ind (Van x r)) ≤ ind (∀ z, x z = 0) + k * (k - 1) / (Fintype.card F)^2
      + ND k κ x / Fintype.card F
  | 0, κ, x => by
    simp only [ND]
    have : avg 0 (fun r => ind (Van x r)) ≤ avg (F := F) 0 (fun _ => ind (∀ z, x z = 0)) := by
      refine avg_mono fun r => ind_mono fun h z => ?_
      obtain ⟨i, u⟩ := z
      have := h i
      rw [show r = fun i => if u i then 1 else 0 from Subsingleton.elim _ _, mle_vertex] at this
      exact this
    rw [avg_const] at this; simpa using this
  | k+1, κ, x => by
    have hq := qpos (F := F)
    have ih := van_bound k (κ × Bool) (x ∘ splitE _ k)
    have h1 := step x
    have h2 : ind (∀ z, (x ∘ splitE _ k) z = 0) ≤ ind (∀ z, x z = 0) :=
      ind_mono fun h z => by simpa using h ((splitE _ k).symm z)
    have h3 : avg k (fun r => ind (∀ i j,
        mle (fun u => x (i, Fin.cons false u)) r * mle (fun u => x (j, Fin.cons true u)) r
        = mle (fun u => x (i, Fin.cons true u)) r * mle (fun u => x (j, Fin.cons false u)) r))
        ≤ 2 * k / Fintype.card F + ind (Deg (x ∘ splitE _ k)) := by
      by_cases hd : Deg (x ∘ splitE _ k)
      · have : ind (Deg (x ∘ splitE _ k)) = 1 := if_pos hd
        rw [this]
        refine ((avg_mono fun r => ind_le_one _).trans_eq (avg_const 1)).trans ?_
        have : 0 ≤ 2 * (k:ℝ) / Fintype.card F := by positivity
        linarith
      · have : ind (Deg (x ∘ splitE _ k)) = 0 := if_neg hd
        rw [this, add_zero]
        unfold Deg at hd; push Not at hd
        obtain ⟨j, v, hv⟩ := hd
        refine le_trans (avg_mono fun r => ind_mono fun h => h (j, false) (j, true)) ?_
        exact sz_minor _ _ _ _ v hv
    simp only [ND]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / (Fintype.card F : ℝ))
    have h5 : (k:ℝ) * (k - 1) / (Fintype.card F)^2 + 1 / Fintype.card F * (2 * k / Fintype.card F)
        ≤ ((k+1 : ℕ):ℝ) * (((k+1 : ℕ):ℝ) - 1) / (Fintype.card F)^2 := by
      rw [show 1 / (Fintype.card F : ℝ) * (2 * k / Fintype.card F) = 2 * k / (Fintype.card F)^2 by
        field_simp, ← add_div]
      gcongr; push_cast; nlinarith
    rw [mul_add] at h4
    rw [add_div, div_eq_mul_one_div (ind (Deg _)), mul_comm (ind (Deg _))]
    linarith

section prob
variable (w : F → ℝ) (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) (μ : ℝ) (hμ : ∀ a, w a ≤ μ)

lemma Ex_equiv {I I' : Type} [Fintype I] [Fintype I'] (e : I' ≃ I) (f : (I' → F) → ℝ) :
    Ex w I (fun x => f (x ∘ e)) = Ex w I' f := by
  unfold Ex
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl F)) _ _ fun x => ?_
  have : (e.symm.arrowCongr (Equiv.refl F)) x = x ∘ e := by ext; simp
  rw [this, ← e.prod_comp]; rfl
lemma Ex_add {I : Type} [Fintype I] (f g : (I → F) → ℝ) :
    Ex w I (fun x => f x + g x) = Ex w I f + Ex w I g := by
  unfold Ex; simp only [mul_add, sum_add_distrib]
lemma Ex_mul {I : Type} [Fintype I] (c : ℝ) (f : (I → F) → ℝ) :
    Ex w I (fun x => c * f x) = c * Ex w I f := by
  unfold Ex; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
include hw in
lemma Ex_mono {I : Type} [Fintype I] {f g : (I → F) → ℝ} (h : ∀ x, f x ≤ g x) :
    Ex w I f ≤ Ex w I g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun _ _ => hw _)
lemma Ex_coord {I : Type} [Fintype I] (g : F → ℝ) :
    Ex w I (fun x => ∏ i, g (x i)) = (∑ a, w a * g a) ^ Fintype.card I := by
  unfold Ex
  simp only [← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ : I => (univ : Finset F)) (fun _ a => w a * g a)]
  simp
include h1 in
lemma Ex_const {I : Type} [Fintype I] (c : ℝ) : Ex w I (fun _ => c) = c := by
  have := Ex_coord (I := I) w (fun _ => 1)
  have h2 := Ex_mul (I := I) w c (fun _ => 1)
  simp [h1] at this h2
  rw [h2, this, mul_one]
lemma Ex_prod {J K : Type} [Fintype J] [Fintype K] (g : (K → F) → ℝ) :
    Ex w (J × K) (fun x => ∏ j, g (fun k => x (j, k))) = (Ex w K g) ^ Fintype.card J := by
  unfold Ex
  rw [← card_univ, ← prod_const, prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_equiv (Equiv.curry J K F) (by simp) fun x _ => ?_
  rw [Fintype.prod_prod_type, prod_mul_distrib]; rfl
lemma avg_Ex {I : Type} [Fintype I] {k} (f : (I → F) → (Fin k → F) → ℝ) :
    avg k (fun r => Ex w I (fun x => f x r)) = Ex w I (fun x => avg k (f x)) := by
  unfold avg Ex
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, mul_div_assoc]

include hw hμ in
lemma Ex_zero {I : Type} [Fintype I] : Ex w I (fun x => ind (∀ z, x z = 0)) ≤ μ ^ Fintype.card I := by
  simp only [ind_forall]
  rw [Ex_coord w (fun a => ind (a = 0))]
  have : ∑ a, w a * ind (a = 0) = w 0 := by simp [ind]
  rw [this]; exact pow_le_pow_left₀ (hw 0) (hμ 0) _

def quad : (Bool × Bool → F) ≃ F × F × F × F where
  toFun y := (y (false, false), y (false, true), y (true, false), y (true, true))
  invFun z := fun b => match b with
    | (false, false) => z.1 | (false, true) => z.2.1 | (true, false) => z.2.2.1
    | (true, true) => z.2.2.2
  left_inv y := by ext ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv _ := rfl

include hw h1 hμ in
lemma Ex_minor : Ex w (Bool × Bool) (fun y => ind (y (false, false) * y (true, true)
    = y (false, true) * y (true, false))) ≤ 2 * μ := by
  have hm : 0 ≤ μ := (hw 0).trans (hμ 0)
  have key : ∀ a b c : F, ∑ d, w d * ind (a * d = b * c) ≤ ind (a = 0) + μ := by
    intro a b c
    by_cases ha : a = 0
    · have : ind (a = 0) = 1 := if_pos ha
      rw [this]
      calc _ ≤ ∑ d, w d := sum_le_sum fun d _ => mul_le_of_le_one_right (hw d) (ind_le_one _)
        _ ≤ _ := by linarith
    · have : ind (a = 0) = 0 := if_neg ha
      rw [this, zero_add, sum_eq_single (b * c / a)]
      · exact (mul_le_of_le_one_right (hw _) (ind_le_one _)).trans (hμ _)
      · intro d _ hd
        have : ind (a * d = b * c) = 0 := if_neg fun h => hd (by field_simp; linear_combination h)
        rw [this, mul_zero]
      · simp
  have e : Ex w (Bool × Bool) (fun y => ind (y (false, false) * y (true, true)
      = y (false, true) * y (true, false)))
      = ∑ a, w a * ∑ b, w b * ∑ c, w c * ∑ d, w d * ind (a * d = b * c) := by
    unfold Ex
    rw [← Finset.sum_equiv (s := univ) quad.symm (by simp) (fun _ _ => rfl)]
    simp only [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    simp [Fintype.prod_prod_type, quad]; ring
  rw [e]
  calc _ ≤ ∑ a, w a * ∑ b, w b * ∑ c, w c * (ind (a = 0) + μ) := by
        gcongr with a _ b _ c _ <;> first | exact hw _ | exact key a b c
    _ = w 0 + μ := by
        simp only [← sum_mul, h1, one_mul, mul_add, sum_add_distrib]; simp [ind]
    _ ≤ _ := by linarith [hμ 0]

def degE (κ : Type) (k : ℕ) : (κ × Cube k) × (Bool × Bool) ≃ ((κ × Bool) × Bool) × Cube k where
  toFun z := (((z.1.1, z.2.1), z.2.2), z.1.2)
  invFun z := ((z.1.1.1, z.2), (z.1.1.2, z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

include hw h1 hμ in
lemma Ex_Deg (κ : Type) [Fintype κ] (k : ℕ) :
    Ex w (((κ × Bool) × Bool) × Cube k) (fun y => ind (Deg y)) ≤ (2 * μ) ^ (Fintype.card κ * 2 ^ k) := by
  let g : (Bool × Bool → F) → ℝ := fun y => ind (y (false, false) * y (true, true)
    = y (false, true) * y (true, false))
  have e := Ex_equiv w (degE κ k) (fun x => ∏ j, g (fun b => x (j, b)))
  rw [Ex_prod] at e
  have : (fun y : ((κ × Bool) × Bool) × Cube k → F => ind (Deg y))
      = fun x => ∏ j, g (fun b => (x ∘ degE κ k) (j, b)) := by
    ext y
    simp only [g]
    rw [← ind_forall]; congr 1
    simp [Deg, degE]
  rw [this, e]
  have hg : 0 ≤ Ex w (Bool × Bool) g :=
    (Ex_const w h1 0).symm.trans_le (Ex_mono w hw fun _ => ind_nonneg _)
  simpa using pow_le_pow_left₀ hg (Ex_minor w hw h1 μ hμ) (Fintype.card (κ × Cube k))

include hw h1 hμ in
lemma Ex_ND : ∀ (k : ℕ) (κ : Type) [Fintype κ],
    Ex w ((κ × Bool) × Cube k) (ND k κ) ≤ k * (2 * μ) ^ (Fintype.card κ * 2 ^ (k - 1))
  | 0, κ, _ => by
    have : ND (F := F) 0 κ = fun _ => 0 := rfl
    rw [this, Ex_const w h1]; simp
  | k+1, κ, _ => by
    have e : Ex w ((κ × Bool) × Cube (k+1)) (ND (k+1) κ) = Ex w _ (ND k (κ × Bool))
        + Ex w (((κ × Bool) × Bool) × Cube k) (fun y => ind (Deg y)) := by
      rw [← Ex_add, ← Ex_equiv w (splitE (κ × Bool) k)]; rfl
    have ih := Ex_ND k (κ × Bool)
    have hd := Ex_Deg w hw h1 μ hμ κ k
    have : (k:ℝ) * (2 * μ) ^ (Fintype.card (κ × Bool) * 2 ^ (k - 1))
        = k * (2 * μ) ^ (Fintype.card κ * 2 ^ k) := by
      cases k with
      | zero => simp
      | succ k => simp [pow_succ, mul_assoc, mul_comm 2]
    rw [e, Nat.add_sub_cancel]; push_cast; linarith

def topE (k : ℕ) : Unit × Cube k ≃ Cube k := Equiv.uniqueProd _ _

include hw h1 hμ in
/-- the fixed-x bound with an exceptional count g -/
lemma fixed (l : ℕ) : ∃ g : (Cube l → F) → ℝ, (∀ x, g x = 0 ∨ 1 ≤ g x) ∧
    Ex w (Cube l) g ≤ l * (2 * μ) ^ (2 ^ (l - 2)) ∧
    ∀ x, avg l (fun r => ind (mle x r = 0)) ≤ 1 / Fintype.card F + ind (∀ z, x z = 0)
      + l * (l - 1) / (Fintype.card F)^2 + g x / Fintype.card F := by
  have hq := qpos (F := F)
  have hm : 0 ≤ μ := (hw 0).trans (hμ 0)
  cases l with
  | zero =>
    refine ⟨fun _ => 0, fun _ => Or.inl rfl, by rw [Ex_const w h1]; simp, fun x => ?_⟩
    have : avg 0 (fun r => ind (mle x r = 0)) ≤ avg (F := F) 0 (fun _ => ind (∀ z, x z = 0)) := by
      refine avg_mono fun r => ind_mono fun h u => ?_
      rwa [show r = fun i => if u i then 1 else 0 from Subsingleton.elim _ _, mle_vertex] at h
    rw [avg_const] at this
    have : 0 ≤ 1 / (Fintype.card F : ℝ) := by positivity
    simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero]; linarith
  | succ k =>
    refine ⟨fun x => ND k Unit (x ∘ ((splitE Unit k).trans (topE (k+1)))),
      fun x => ND_cases _ _ _, ?_, fun x => ?_⟩
    · rw [Ex_equiv w ((splitE Unit k).trans (topE (k+1))) (ND k Unit)]
      refine (Ex_ND w hw h1 μ hμ k Unit).trans ?_
      simp only [Fintype.card_unit, one_mul]
      rw [show k + 1 - 2 = k - 1 by omega]
      gcongr; linarith
    · have hs := step (x ∘ topE (k+1))
      have hQ := van_bound k Unit (x ∘ ((splitE Unit k).trans (topE (k+1))))
      have a1 : avg (k+1) (fun r => ind (mle x r = 0)) ≤
          avg (k+1) (fun r => ind (Van (x ∘ topE (k+1)) r)) :=
        avg_mono fun r => ind_mono fun h _ => h
      have a2 : ind (∀ z, (x ∘ ((splitE Unit k).trans (topE (k+1)))) z = 0) ≤ ind (∀ z, x z = 0) :=
        ind_mono fun h z => by
          have := h (((splitE Unit k).trans (topE (k+1))).symm z)
          rwa [Function.comp_apply, Equiv.apply_symm_apply] at this
      have a3 : (k:ℝ) * (k - 1) / (Fintype.card F)^2
          ≤ ((k+1 : ℕ):ℝ) * (((k+1 : ℕ):ℝ) - 1) / (Fintype.card F)^2 := by
        have : (0:ℝ) ≤ k := by positivity
        refine div_le_div_of_nonneg_right ?_ (by positivity); push_cast; nlinarith
      have a4 := mul_le_mul_of_nonneg_left
        ((avg_mono fun r => ind_le_one (∀ i j : Unit,
        mle (fun u => (x ∘ topE (k+1)) (i, Fin.cons false u)) r
          * mle (fun u => (x ∘ topE (k+1)) (j, Fin.cons true u)) r
        = mle (fun u => (x ∘ topE (k+1)) (i, Fin.cons true u)) r
          * mle (fun u => (x ∘ topE (k+1)) (j, Fin.cons false u)) r)).trans_eq (avg_const 1))
        (by positivity : 0 ≤ 1 / (Fintype.card F : ℝ))
      have a5 : (x ∘ topE (k+1)) ∘ splitE Unit k = x ∘ ((splitE Unit k).trans (topE (k+1))) := rfl
      rw [a5] at hs
      linarith

/-- del(r) = q Pr_x[x~(r)=0] - 1 -/
def del (l : ℕ) (r : Fin l → F) : ℝ :=
  Fintype.card F * Ex w (Cube l) (fun x => ind (mle x r = 0)) - 1

include hw h1 hμ in
/-- One point, sharper constant l(l-1): any finite field, iid entries of point mass ≤ μ (μ = 1/s). -/
theorem mle_zero_sharp (l : ℕ) : avg l (del w l) ≤ l * (l - 1) / Fintype.card F
    + (l * (2 * μ) ^ (2 ^ (l - 2)) + Fintype.card F * μ ^ (2 ^ l)) := by
  have hq := qpos (F := F)
  obtain ⟨g, -, hg, hx⟩ := fixed w hw h1 μ hμ l
  have e : avg l (del w l) = Fintype.card F *
      Ex w (Cube l) (fun x => avg l (fun r => ind (mle x r = 0))) - 1 := by
    rw [← avg_Ex, ← avg_mul, sub_eq_add_neg, ← avg_const (F := F) (k := l) (-1), ← avg_add]; rfl
  have hz := Ex_zero (I := Cube l) w hw μ hμ
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hz
  have h2 := Ex_mono w hw hx
  simp only [div_eq_inv_mul (g _)] at h2
  rw [Ex_add, Ex_add, Ex_add, Ex_const w h1, Ex_const w h1, Ex_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hq.le
  have h4 : (Fintype.card F : ℝ) * (1 / Fintype.card F + Ex w (Cube l) (fun x => ind (∀ z, x z = 0))
      + l * (l - 1) / (Fintype.card F)^2 + (Fintype.card F : ℝ)⁻¹ * Ex w (Cube l) g)
      = 1 + Fintype.card F * Ex w (Cube l) (fun x => ind (∀ z, x z = 0))
        + l * (l - 1) / Fintype.card F + Ex w (Cube l) g := by field_simp
  have h5 := mul_le_mul_of_nonneg_left hz hq.le
  rw [e]; linarith

include hw h1 hμ in
/-- One point, constant 2l². -/
theorem mle_zero_one_point (l : ℕ) : avg l (del w l) ≤ 2 * l^2 / Fintype.card F
    + (l * (2 * μ) ^ (2 ^ (l - 2)) + Fintype.card F * μ ^ (2 ^ l)) := by
  have hq := qpos (F := F)
  refine (mle_zero_sharp w hw h1 μ hμ l).trans (add_le_add ?_ le_rfl)
  have : (0:ℝ) ≤ l := by positivity
  refine div_le_div_of_nonneg_right ?_ hq.le; nlinarith

include hw h1 hμ in
/-- Two independent points (needs l^2 ≤ 3 q). -/
theorem mle_zero_two (l : ℕ) (hl : l^2 ≤ 3 * Fintype.card F) :
    (Fintype.card F : ℝ)^2 * avg l (fun r => avg l (fun r' =>
        Ex w (Cube l) (fun x => ind (mle x r = 0 ∧ mle x r' = 0)))) - 1
      ≤ 5 * l^2 / Fintype.card F
        + (Fintype.card F : ℝ)^2 * (l * (2 * μ) ^ (2 ^ (l - 2)) + μ ^ (2 ^ l)) := by
  have hq := qpos (F := F)
  obtain ⟨g, hg0, hg, hx⟩ := fixed w hw h1 μ hμ l
  have hz := Ex_zero (I := Cube l) w hw μ hμ
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hz
  simp only [avg_Ex]
  set c : ℝ := 1 / Fintype.card F + l^2 / (Fintype.card F)^2 with hc
  have pt : ∀ x : Cube l → F, avg l (fun r => avg l (fun r' => ind (mle x r = 0 ∧ mle x r' = 0)))
      ≤ c^2 + g x + ind (∀ z, x z = 0) := by
    intro x
    have hand : ∀ P Q : Prop, ind (P ∧ Q) = ind P * ind Q := by
      intro P Q; unfold ind; by_cases P <;> by_cases Q <;> simp [*]
    simp only [hand, avg_mul]
    simp only [mul_comm (ind _), avg_mul]
    set A := avg l (fun r => ind (mle x r = 0))
    have A0 : 0 ≤ A := (avg_const 0).symm.trans_le (avg_mono fun _ => ind_nonneg _)
    have A1 : A ≤ 1 := (avg_mono fun _ => ind_le_one _).trans_eq (avg_const 1)
    have hA := hx x
    have i0 := ind_nonneg (∀ z, x z = 0)
    have c2 : 0 ≤ c^2 := sq_nonneg c
    have AA : A * A ≤ 1 := by nlinarith
    rcases hg0 x with g0 | g1
    · by_cases hx0 : ∀ z, x z = 0
      · have : ind (∀ z, x z = 0) = 1 := if_pos hx0
        linarith
      · have : ind (∀ z, x z = 0) = 0 := if_neg hx0
        rw [this, g0] at hA ⊢
        have : A ≤ c := by
          have : (l:ℝ) * (l - 1) / (Fintype.card F)^2 ≤ l^2 / (Fintype.card F)^2 := by
            have : (0:ℝ) ≤ l := by positivity
            refine div_le_div_of_nonneg_right ?_ (by positivity); nlinarith
          rw [zero_div] at hA; linarith
        nlinarith
    · linarith
  have h2 := Ex_mono w hw pt
  rw [Ex_add, Ex_add, Ex_const w h1] at h2
  have h3 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add (add_le_add le_rfl hg) hz))
    (sq_nonneg (Fintype.card F : ℝ))
  have hl' : (l:ℝ)^2 ≤ 3 * Fintype.card F := by exact_mod_cast hl
  have h4 : (Fintype.card F : ℝ)^2 * c^2 ≤ 1 + 5 * l^2 / Fintype.card F := by
    set t : ℝ := l^2 / Fintype.card F with ht
    have t0 : 0 ≤ t := by positivity
    have t1 : t ≤ 3 := by rw [ht, div_le_iff₀ hq]; exact hl'
    have : (Fintype.card F : ℝ)^2 * c^2 = (1 + t)^2 := by rw [hc, ht]; field_simp
    rw [this, mul_div_assoc, ← ht]; nlinarith
  linarith
end prob

section integer
open MeasureTheory
/-- iid integer entries of ANY law D, read in F through φ: the law of φ∘x is the product law. -/
theorem push {I : Type} [Fintype I] (D : Measure ℤ) [IsProbabilityMeasure D] (φ : ℤ → F)
    (P : (I → F) → Prop) :
    (Measure.pi fun _ : I => D).real {x | P (φ ∘ x)}
      = Ex (fun a => D.real (φ ⁻¹' {a})) I (fun y => ind (P y)) := by
  have e : {x : I → ℤ | P (φ ∘ x)} = ⋃ y ∈ univ.filter P, Set.pi Set.univ (fun i => φ ⁻¹' {y i}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and, Set.mem_pi,
      Set.mem_univ, Set.mem_preimage, Set.mem_singleton_iff, forall_true_left, exists_prop]
    constructor
    · exact fun h => ⟨_, h, fun _ => rfl⟩
    · rintro ⟨y, hy, h⟩
      rwa [show φ ∘ x = y from funext h]
  rw [e, measureReal_biUnion_finset]
  · unfold Ex ind
    rw [sum_filter]
    refine sum_congr (by congr) fun y _ => ?_
    by_cases h : P y <;> simp [h, Measure.real, Measure.pi_pi]
  · intro y _ z _ hyz
    refine Set.disjoint_left.mpr fun x hx hz => hyz (funext fun i => ?_)
    exact (hx i trivial).symm.trans (hz i trivial)
  · intro y _; exact MeasurableSet.of_discrete

/-- D is the discrete Gaussian D_{Z,s} -/
def IsGauss (s : ℝ) (D : Measure ℤ) : Prop :=
  ∀ n, D.real {n} = GaussianModPrime.rho s n / ∑' m : ℤ, GaussianModPrime.rho s m

lemma gauss_push {s : ℝ} (D : Measure ℤ) [IsProbabilityMeasure D] (hD : IsGauss s D) (p : ℕ) :
    (fun a : ZMod p => D.real ((fun n : ℤ => (n : ZMod p)) ⁻¹' {a})) = GaussianModPrime.gw s p := by
  ext a
  unfold GaussianModPrime.gw
  rw [← tsum_div_const, Measure.real,
    ← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun n => ?_
    by_cases h : (n : ZMod p) = a
    · rw [Set.indicator_of_mem (by simpa using h), if_pos h]; exact hD n
    · rw [Set.indicator_of_notMem (by simpa using h), if_neg h]; simp
  · intro n
    exact ne_top_of_le_ne_top (measure_ne_top D {n}) (Set.indicator_le_self _ _ n)

theorem gauss_exists {s : ℝ} (hs : 0 < s) : ∃ D : Measure ℤ, IsProbabilityMeasure D ∧ IsGauss s D := by
  have hZ := GaussianModPrime.rho_tsum_pos hs
  have hsum := GaussianModPrime.rho_summ hs
  have nn : ∀ n, 0 ≤ GaussianModPrime.rho s n / ∑' m : ℤ, GaussianModPrime.rho s m :=
    fun n => div_nonneg (GaussianModPrime.rho_pos s n).le hZ.le
  let f : PMF ℤ := ⟨fun n => ENNReal.ofReal (GaussianModPrime.rho s n / ∑' m : ℤ, GaussianModPrime.rho s m), by
    rw [ENNReal.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg nn (hsum.div_const _),
      tsum_div_const, div_self hZ.ne', ENNReal.ofReal_one]⟩
  refine ⟨f.toMeasure, inferInstance, fun n => ?_⟩
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  exact ENNReal.toReal_ofReal (nn n)

/-- Discrete Gaussian entries: x ← D_{Z,s}^(2^l), read mod a prime p ≥ s². -/
theorem mle_zero_gauss (p : ℕ) [Fact p.Prime] (s : ℝ) (hs : 0 < s) (hp : s^2 ≤ p)
    (D : Measure ℤ) [IsProbabilityMeasure D] (hD : IsGauss s D) (l : ℕ) :
    let Pr := (Measure.pi fun _ : Cube l => D).real
    let xt := fun (x : Cube l → ℤ) (r : Fin l → ZMod p) => mle (fun u => (x u : ZMod p)) r
    let dl := fun r => p * Pr {x | xt x r = 0} - 1
    (∀ r, 0 ≤ dl r) ∧
    avg l dl ≤ l * (l - 1) / p + (l * (2 / s) ^ (2 ^ (l - 2)) + p * (1 / s) ^ (2 ^ l)) ∧
    avg l dl ≤ 2 * l^2 / p + (l * (2 / s) ^ (2 ^ (l - 2)) + p * (1 / s) ^ (2 ^ l)) ∧
    (l^2 ≤ 3 * p →
      (p:ℝ)^2 * avg l (fun r => avg l (fun r' => Pr {x | xt x r = 0 ∧ xt x r' = 0})) - 1
      ≤ 5 * l^2 / p + (p:ℝ)^2 * (l * (2 / s) ^ (2 ^ (l - 2)) + (1 / s) ^ (2 ^ l))) := by
  intro Pr xt dl
  have pu := fun P => push (I := Cube l) D (fun n : ℤ => (n : ZMod p)) P
  simp only [gauss_push D hD p] at pu
  have hdl : dl = del (GaussianModPrime.gw s p) l := by
    ext r; simp only [dl, del, ZMod.card]; rw [← pu (fun y => mle y r = 0)]; rfl
  have A := GaussianModPrime.gw_nonneg s p
  have B := GaussianModPrime.gw_sum hs p
  have C := GaussianModPrime.gw_le hs p hp
  have e2 : 2 * (1 / s) = 2 / s := by ring
  refine ⟨fun r => ?_, ?_, ?_, fun hl => ?_⟩
  · rw [hdl]; unfold del
    have := GaussianModPrime.gw_del hs p (fun u : Cube l => ∏ i, if u i then r i else 1 - r i)
    have hp0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    rw [div_le_iff₀ hp0] at this
    rw [ZMod.card, sub_nonneg, mul_comm]
    convert this using 2
    unfold Ex ind mle
    refine sum_congr (by ext; simp) fun x _ => ?_
    simp only [mul_comm (x _)]
  · have := mle_zero_sharp _ A B _ C l
    rwa [ZMod.card, e2, ← hdl] at this
  · have := mle_zero_one_point _ A B _ C l
    rwa [ZMod.card, e2, ← hdl] at this
  · have := mle_zero_two _ A B _ C l (by rwa [ZMod.card])
    rw [ZMod.card, e2] at this
    simp only [← pu] at this
    exact this
open scoped ComplexOrder in
/-- the two-point quantity is nonnegative too -/
theorem two_point_nonneg (p : ℕ) [Fact p.Prime] {s : ℝ} (hs : 0 < s) (D : Measure ℤ)
    [IsProbabilityMeasure D] (hD : IsGauss s D) (l : ℕ) (r r' : Fin l → ZMod p) :
    1 ≤ (p:ℝ) ^ 2 * (Measure.pi fun _ : Cube l => D).real
      {x | mle (fun u => (x u : ZMod p)) r = 0 ∧ mle (fun u => (x u : ZMod p)) r' = 0} := by
  classical
  have pu := push (I := Cube l) D (fun n : ℤ => (n : ZMod p)) (fun y => mle y r = 0 ∧ mle y r' = 0)
  simp only [gauss_push D hD p] at pu
  refine le_of_le_of_eq ?_ (congrArg _ pu.symm)
  let g := GaussianModPrime.gw s p
  let w : ZMod p × ZMod p → ℝ := fun a => if a.1 = a.2 then g a.1 else 0
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : ZMod p × ZMod p → M),
      ∑ a : ZMod p × ZMod p, (if a.1 = a.2 then f a else 0) = ∑ b, f (b, b) := fun f => by
    rw [Fintype.sum_prod_type]; simp
  have h := GaussianModPrime.del_nonneg (I := Cube l) w
    ((hsum fun a => g a.1).trans (GaussianModPrime.gw_sum hs p)) (fun ψ => by
      have := GaussianModPrime.gw_ft hs p
        (ψ.compAddMonoidHom ((AddMonoidHom.id (ZMod p)).prod (AddMonoidHom.id (ZMod p))))
      refine le_of_le_of_eq this ?_
      unfold GaussianModPrime.ft
      refine ((hsum fun a => (g a.1 : ℂ) * ψ a).symm.trans (sum_congr rfl fun a _ => ?_))
      simp only [w]; split_ifs <;> simp)
    fun u => (∏ i, if u i then r i else 1 - r i, ∏ i, if u i then r' i else 1 - r' i)
  have hp0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, div_le_iff₀ (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_comm, ← sq]; congr 1
  unfold Ex
  refine (sum_of_injOn (fun (x : Cube l → ZMod p) u => (x u, x u))
    (fun x _ y _ e => funext fun u => congrArg Prod.fst (congrFun e u)) (by simp) ?_ ?_).symm
  · intro y _ hy
    have : ∃ u, (y u).1 ≠ (y u).2 := by
      by_contra hc; push Not at hc
      exact hy ⟨fun u => (y u).1, by simp, funext fun u => Prod.ext rfl (hc u)⟩
    obtain ⟨u, hu⟩ := this
    rw [prod_eq_zero (mem_univ u) (if_neg hu), zero_mul]
  · intro x _
    simp only [w, if_true, ind, mle, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_zero, Prod.snd_zero, mul_comm (x _)]
    rfl

end integer

set_option exponentiation.threshold 3000 in
/-- the sharper bound for one point at l = 11, s = 5.86, for 2^253 ≤ p ≤ 2^256 -/
theorem numbers (p : ℝ) (h : 2^253 ≤ p) (h' : p ≤ 2^256) :
    11 * (11 - 1) / p + (11 * (2 / 5.86) ^ (2 ^ 9) + p * (1 / 5.86) ^ (2 ^ 11)) ≤ 1 / 2^246 :=
  calc _ ≤ 11 * (11 - 1) / 2^253 + (11 * (2 / 5.86) ^ (2 ^ 9)
        + 2^256 * (1 / 5.86 : ℝ) ^ (2 ^ 11)) := by gcongr
    _ ≤ _ := by norm_num

end
end MultilinearGauss
#print axioms MultilinearGauss.mle_zero_sharp
#print axioms MultilinearGauss.mle_zero_one_point
#print axioms MultilinearGauss.mle_zero_two
#print axioms MultilinearGauss.push
#print axioms MultilinearGauss.gauss_exists
#print axioms MultilinearGauss.mle_zero_gauss
#print axioms MultilinearGauss.numbers
#print axioms MultilinearGauss.two_point_nonneg
