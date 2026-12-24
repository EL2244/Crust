import LowerBounds.Seeds.Proof.Osss
/-! # One round: the seed is nearly fixed by the set-up's data and the coalition's knowledge

Fix the set-up's data and what the coalition knows. The other points of the round carry independent answers. If
redrawing one point changes the seed between two runs in which all quorums agree, the point is wide. So the OSSS
inequality bounds the chance that the seed is not its likeliest value. -/
set_option linter.unusedSectionVars false

namespace LowerBounds.Seeds.Stock
open Finset Function
open scoped Classical

universe u v w

/-- One round after conditioning on (σ, V_{<j}, L_j). -/
structure Atom (P : Type u) [Fintype P] [DecidableEq P] (X : P → Type v) [∀ p, Fintype (X p)]
    (M : Type) [Fintype M] [DecidableEq M] (Z : Type w) where
  μ : ∀ p, X p → ℝ
  hμ : IsProd μ
  f : ℕ
  reads : M → (∀ p, X p) → Finset P
  out : Finset M → (∀ p, X p) → Z
  hO : ∀ A ϖ ϖ', (∀ m, m ∉ A → ∀ p ∈ reads m ϖ, ϖ p = ϖ' p) → out A ϖ = out A ϖ'
  late : Finset M
  card_late : late.card = f
  hf : f ≤ Fintype.card M
  T : Tree P X Z
  hT : ∀ ϖ, T.eval ϖ = out late ϖ
  Tr : ℕ
  hTr : ∀ ϖ, (T.reads ϖ).card ≤ Tr

namespace Atom
variable {P : Type u} [Fintype P] [DecidableEq P] {X : P → Type v} [∀ p, Fintype (X p)]
  {M : Type} [Fintype M] [DecidableEq M] {Z : Type w} (R : Atom P X M Z)

/-- All f-sets agree on the value. -/
def Cons (ϖ : ∀ p, X p) : Prop := ∀ A : Finset M, A.card = R.f → R.out A ϖ = R.out R.late ϖ

/-- Point x is wide on ϖ: more than f parties read it. -/
def Wide (x : P) (ϖ : ∀ p, X p) : Prop := R.f < (univ.filter (fun m => x ∈ R.reads m ϖ)).card

/-- δ' = Pr[the f-sets disagree]. -/
noncomputable def incons : ℝ := ∑ ϖ, pw R.μ ϖ * ind (¬ R.Cons ϖ)

/-- E #{wide points}. -/
noncomputable def wideMass : ℝ := ∑ x, ∑ ϖ, pw R.μ ϖ * ind (R.Wide x ϖ)

/-- The step "so x is wide on ϖ". -/
theorem same_of_not_wide (ϖ : ∀ p, X p) (x : P) (a : X x) (h1 : R.Cons ϖ) (h2 : R.Cons (update ϖ x a))
    (h3 : ¬ R.Wide x ϖ) : R.T.eval (update ϖ x a) = R.T.eval ϖ := by
  unfold Wide at h3
  push Not at h3
  obtain ⟨A, hRA, hA⟩ := Finset.exists_superset_card_eq h3 (by simpa using R.hf)
  have hout : R.out A ϖ = R.out A (update ϖ x a) := by
    refine R.hO A ϖ (update ϖ x a) fun m hm p hp => ?_
    have hpx : p ≠ x := by
      rintro rfl
      exact hm (hRA (by simp [hp]))
    rw [update_of_ne hpx]
  rw [R.hT, R.hT, ← h2 A hA, ← h1 A hA, hout]

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num

theorem infl_le {x} : infl R.μ R.T.eval x ≤ 2 * R.incons + ∑ ϖ, pw R.μ ϖ * ind (R.Wide x ϖ) := by
  have hpt : ∀ ϖ (a : X x), ind (R.T.eval (update ϖ x a) ≠ R.T.eval ϖ) ≤
      ind (¬ R.Cons ϖ) + ind (¬ R.Cons (update ϖ x a)) + ind (R.Wide x ϖ) := by
    intro ϖ a
    by_cases h1 : R.Cons ϖ
    · by_cases h2 : R.Cons (update ϖ x a)
      · by_cases h3 : R.Wide x ϖ
        · have := ind_le_one (R.T.eval (update ϖ x a) ≠ R.T.eval ϖ)
          simp only [ind, h1, h2, h3, not_true_eq_false, if_false, if_true] at this ⊢; linarith
        · simp [ind, R.same_of_not_wide ϖ x a h1 h2 h3, h1, h2, h3]
      · have := ind_le_one (R.T.eval (update ϖ x a) ≠ R.T.eval ϖ)
        have h0 := ind_nonneg (R.Wide x ϖ)
        simp only [ind, h1, h2, not_true_eq_false, not_false_eq_true, if_false, if_true] at this h0 ⊢; linarith
    · have := ind_le_one (R.T.eval (update ϖ x a) ≠ R.T.eval ϖ)
      have h0 := ind_nonneg (R.Wide x ϖ)
      have h0' := ind_nonneg (¬ R.Cons (update ϖ x a))
      simp only [ind, h1, not_false_eq_true, if_true] at this h0 h0' ⊢; linarith
  have hs : infl R.μ R.T.eval x ≤ ∑ ϖ, pw R.μ ϖ * ∑ a, R.μ x a *
      (ind (¬ R.Cons ϖ) + ind (¬ R.Cons (update ϖ x a)) + ind (R.Wide x ϖ)) :=
    sum_le_sum fun ϖ _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hpt ϖ a) (R.hμ.nonneg x a)) (pw_nonneg R.hμ ϖ)
  have hmid : ∑ ϖ, pw R.μ ϖ * ∑ a, R.μ x a * ind (¬ R.Cons (update ϖ x a)) = R.incons := by
    unfold incons
    rw [sum_update R.hμ x (fun ϖ => ind (¬ R.Cons ϖ))]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun ϖ _ => by ring
  have hsum1 : ∀ c : ℝ, ∑ a, R.μ x a * c = c := fun c => by rw [← sum_mul, R.hμ.sum_one x, one_mul]
  simp only [mul_add, sum_add_distrib, hsum1] at hs
  have hdef : R.incons = ∑ ϖ, pw R.μ ϖ * ind (¬ R.Cons ϖ) := rfl
  linarith

end Atom

namespace Atom
variable {P : Type u} [Fintype P] [DecidableEq P] {X : P → Type v} [∀ p, Fintype (X p)]
  {M : Type} [Fintype M] [DecidableEq M] {Z : Type w} (R : Atom P X M Z)

theorem delta_nonneg (x : P) : 0 ≤ delta R.μ R.T (fun _ => none) x :=
  sum_nonneg fun ϖ _ => mul_nonneg (pw_nonneg R.hμ ϖ) (ind_nonneg _)

theorem delta_le_one (x : P) : delta R.μ R.T (fun _ => none) x ≤ 1 := by
  calc delta R.μ R.T (fun _ => none) x ≤ ∑ ϖ, pw R.μ ϖ :=
        sum_le_sum fun ϖ _ => by
          have := mul_le_mul_of_nonneg_left (ind_le_one (x ∈ R.T.reads (ov (fun _ => none) ϖ) ∧
            (fun _ => none : ∀ p, Option (X p)) x = none)) (pw_nonneg R.hμ ϖ)
          simpa using this
    _ = 1 := pw_sum R.hμ

theorem sum_delta_le : ∑ x, delta R.μ R.T (fun _ => none) x ≤ R.Tr := by
  have hov : ∀ ϖ : ∀ p, X p, ov (fun _ => none) ϖ = ϖ := fun ϖ => by funext p; simp [ov]
  unfold delta
  rw [Finset.sum_comm]
  calc _ = ∑ ϖ, pw R.μ ϖ * ((R.T.reads ϖ).card : ℝ) := by
        refine sum_congr rfl fun ϖ _ => ?_
        rw [← mul_sum]; congr 1
        simp [hov, ind, Finset.sum_boole]
    _ ≤ ∑ ϖ, pw R.μ ϖ * R.Tr := sum_le_sum fun ϖ _ =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast R.hTr ϖ) (pw_nonneg R.hμ ϖ)
    _ = R.Tr := by rw [← sum_mul, pw_sum R.hμ, one_mul]

theorem incons_nonneg : 0 ≤ R.incons := sum_nonneg fun ϖ _ => mul_nonneg (pw_nonneg R.hμ ϖ) (ind_nonneg _)

/-- Per atom: Pr[z(ϖ) ≠ z(ϖ')] ≤ 2 T_r δ' + E #{wide points}. -/
theorem atom_fixed : dist2 R.μ R.T.eval R.T.eval ≤ 2 * R.Tr * R.incons + R.wideMass := by
  refine (osss R.hμ R.T).trans ?_
  have hW : ∀ x, 0 ≤ ∑ ϖ, pw R.μ ϖ * ind (R.Wide x ϖ) :=
    fun x => sum_nonneg fun ϖ _ => mul_nonneg (pw_nonneg R.hμ ϖ) (ind_nonneg _)
  calc ∑ x, delta R.μ R.T (fun _ => none) x * infl R.μ R.T.eval x
      ≤ ∑ x, delta R.μ R.T (fun _ => none) x * (2 * R.incons + ∑ ϖ, pw R.μ ϖ * ind (R.Wide x ϖ)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (R.infl_le) (R.delta_nonneg x)
    _ = 2 * R.incons * ∑ x, delta R.μ R.T (fun _ => none) x +
          ∑ x, delta R.μ R.T (fun _ => none) x * ∑ ϖ, pw R.μ ϖ * ind (R.Wide x ϖ) := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
    _ ≤ 2 * R.incons * R.Tr + ∑ x, ∑ ϖ, pw R.μ ϖ * ind (R.Wide x ϖ) := by
        gcongr with x
        · exact mul_nonneg (by norm_num) R.incons_nonneg
        · exact R.sum_delta_le
        · exact mul_le_of_le_one_left (hW x) (R.delta_le_one x)
    _ = 2 * R.Tr * R.incons + R.wideMass := by unfold wideMass; ring

/-- The mode: some value a has Pr[z = a] ≥ 1 - Pr[z(ϖ) ≠ z(ϖ')]. -/
theorem mode_le : ∃ a : Z, 1 - ∑ ϖ, pw R.μ ϖ * ind (R.T.eval ϖ = a) ≤ dist2 R.μ R.T.eval R.T.eval := by
  have hne : (univ : Finset (∀ p, X p)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := pw_sum R.hμ
    rw [h, sum_empty] at this
    norm_num at this
  obtain ⟨ϖs, _, hmax⟩ := Finset.exists_max_image univ
    (fun ϖ => ∑ y, pw R.μ y * ind (R.T.eval y = R.T.eval ϖ)) hne
  refine ⟨R.T.eval ϖs, ?_⟩
  have e : ∀ ϖ, ∑ y, pw R.μ y * ind (R.T.eval ϖ ≠ R.T.eval y) =
      1 - ∑ y, pw R.μ y * ind (R.T.eval y = R.T.eval ϖ) := by
    intro ϖ
    have : ∑ y, pw R.μ y * ind (R.T.eval ϖ ≠ R.T.eval y) + ∑ y, pw R.μ y * ind (R.T.eval y = R.T.eval ϖ) = 1 := by
      rw [← sum_add_distrib, ← pw_sum R.hμ]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : R.T.eval y = R.T.eval ϖ
      · simp [ind, h]
      · have h' : R.T.eval ϖ ≠ R.T.eval y := fun h'' => h h''.symm
        simp [ind, h, h']
    linarith
  unfold dist2
  simp only [e]
  calc 1 - ∑ ϖ, pw R.μ ϖ * ind (R.T.eval ϖ = R.T.eval ϖs)
      = ∑ ϖ, pw R.μ ϖ * (1 - ∑ y, pw R.μ y * ind (R.T.eval y = R.T.eval ϖs)) := by
        rw [← sum_mul, pw_sum R.hμ, one_mul]
    _ ≤ ∑ ϖ, pw R.μ ϖ * (1 - ∑ y, pw R.μ y * ind (R.T.eval y = R.T.eval ϖ)) :=
        sum_le_sum fun ϖ _ => mul_le_mul_of_nonneg_left (by linarith [hmax ϖ (mem_univ ϖ)]) (pw_nonneg R.hμ ϖ)

end Atom

/-- The likeliest value of the seed in an atom. -/
noncomputable def modeOf {P : Type u} [Fintype P] [DecidableEq P] {X : P → Type v} [∀ p, Fintype (X p)]
    {M : Type} [Fintype M] [DecidableEq M] {ZT : Type} (R : Atom P X M ZT) : ZT := Classical.choose R.mode_le

end LowerBounds.Seeds.Stock
