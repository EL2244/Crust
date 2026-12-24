import LowerBounds.Joint.Proof.PairsMeans

/-! # Pairwise correlations: mixed differences over edges

Over two disjoint edges or a triangle, the mixed difference of every piece vanishes, so only single edges and stars
survive, and a star's part is a function of what its centre sees. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Pairs

open LowerBounds.Joint.Var

structure Model (S ε : Type*) [Fintype S] [DecidableEq S] [Fintype ε] [DecidableEq ε]
    (X : S → Type*) [∀ i, Fintype (X i)] (U : ε → Type*) [∀ e, Fintype (U e)] (R : Type*) (Q : ℤ) where
  wx : ∀ i, X i → ℝ
  wu : ∀ e, U e → ℝ
  hx : IsDist wx
  hu : IsDist wu
  pos : ∀ e a, 0 < wu e a
  ends : ε → Finset S
  card_ends : ∀ e, (ends e).card ≤ 2
  simple : ∀ e e' i j, i ∈ ends e → i ∈ ends e' → j ∈ ends e → j ∈ ends e' → i ≠ j → e = e'
  ρ : ∀ e, S → (∀ j, X j) → U e → R
  reads : ∀ e i u j, j ∉ ends e → ∀ x a, ρ e i (update x j a) u = ρ e i x u
  silent : ∀ e i, i ∉ ends e → ∀ x x' u u', ρ e i x u = ρ e i x' u'
  priv : ∀ e i, i ∈ ends e → ∀ x x', x i = x' i → ∀ φ : R → ℝ,
    ∑ u, wu e u * φ (ρ e i x u) = ∑ u, wu e u * φ (ρ e i x' u)
  y : ∀ i, X i × (ε → R) → ℤ
  Y : (∀ j, X j) → (∀ e, U e) → ℤ
  cong : ∀ x u, Y x u ≡ ∑ i, y i (x i, fun e => ρ e i x (u e)) [ZMOD Q]

variable {S ε : Type*} [Fintype S] [DecidableEq S] [Fintype ε] [DecidableEq ε]
  {X : S → Type*} [∀ i, Fintype (X i)] {U : ε → Type*} [∀ e, Fintype (U e)] {R : Type*} {Q : ℤ}

def dd (e : ε) (a : U e) (e' : ε) (a' : U e') (u : ∀ e, U e) (f : (∀ e, U e) → ℤ) : ℤ :=
  f u - f (update u e a) - f (update u e' a') + f (update (update u e' a') e a)

theorem dd_zero {e e' : ε} (h : e ≠ e') (a : U e) (a' : U e') (u) (f : (∀ e, U e) → ℤ)
    (hf : (∀ u a, f (update u e a) = f u) ∨ (∀ u a, f (update u e' a) = f u)) : dd e a e' a' u f = 0 := by
  unfold dd
  rcases hf with hf | hf
  · simp [hf]
  · rw [update_comm h.symm]; simp [hf]

theorem dd_sum {α : Type*} (s : Finset α) (e a e' a' u) (f : α → (∀ e, U e) → ℤ) :
    dd e a e' a' u (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, dd e a e' a' u (f i) := by
  simp [dd, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem dd_abs {lo wd : ℝ} (e a e' a' u) (f : (∀ e, U e) → ℤ) (hf : ∀ u, lo ≤ f u ∧ f u ≤ lo + wd) :
    |(dd e a e' a' u f : ℝ)| ≤ 2 * wd := by
  have h1 := hf u; have h2 := hf (update u e a); have h3 := hf (update u e' a')
  have h4 := hf (update (update u e' a') e a)
  unfold dd; push_cast; rw [abs_le]; constructor <;> linarith

theorem small {n : ℤ} {B : ℝ} (h : Q ∣ n) (h1 : |(n : ℝ)| ≤ B) (h2 : B < Q) : n = 0 :=
  Int.eq_zero_of_abs_lt_dvd h (by exact_mod_cast lt_of_le_of_lt h1 h2)

theorem dvd_of_eq {a b : ℤ} (h : Q ∣ a) (e : b = a) : Q ∣ b := e ▸ h

namespace Model
variable (M : Model S ε X U R Q)

def view (i : S) (x : ∀ j, X j) (u : ∀ e, U e) : X i × (ε → R) := (x i, fun e => M.ρ e i x (u e))

def coalitionView (h : S) (ω : (∀ j, X j) × (∀ e, U e)) : ∀ i : {i // i ≠ h}, X i × (ε → R) :=
  fun i => M.view i ω.1 ω.2

def W (ω : (∀ j, X j) × (∀ e, U e)) : ℝ := pw M.wx ω.1 * pw M.wu ω.2

noncomputable def V (h : S) : ℝ := condVar M.W (M.coalitionView h) (fun ω => (M.Y ω.1 ω.2 : ℝ))

theorem priv' (e i) (x x' : ∀ j, X j) (h : x i = x' i) (φ : R → ℝ) :
    ∑ u, M.wu e u * φ (M.ρ e i x u) = ∑ u, M.wu e u * φ (M.ρ e i x' u) := by
  by_cases hi : i ∈ M.ends e
  · exact M.priv e i hi x x' h φ
  · exact Finset.sum_congr rfl fun u _ => by rw [M.silent e i hi x x' u u]

theorem supp (e i) (x x' : ∀ j, X j) (h : x i = x' i) (a : U e) : ∃ a', M.ρ e i x' a' = M.ρ e i x a := by
  classical
  by_contra hc
  push Not at hc
  have := M.priv' e i x x' h (fun r => if r = M.ρ e i x a then 1 else 0)
  simp only [hc, if_false, mul_zero, Finset.sum_const_zero] at this
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => mul_nonneg (M.pos e u).le (by split_ifs <;> norm_num))).1
    this a (mem_univ a)
  simp at h2
  exact (M.pos e a).ne' h2

noncomputable def x0 : ∀ j, X j := fun j => (dist_nonempty M.hx.sum_one j).some
noncomputable def u0 : ∀ e, U e := fun e => (dist_nonempty M.hu.sum_one e).some

open Classical in
noncomputable def sec (e : ε) (i : S) (xi : X i) (r : R) : U e :=
  if h : ∃ a, M.ρ e i (update M.x0 i xi) a = r then h.choose else M.u0 e

noncomputable def cu (i : S) (v : X i × (ε → R)) : ∀ e, U e :=
  fun e => if i ∈ M.ends e then M.sec e i v.1 (v.2 e) else M.u0 e

noncomputable def cx (i : S) (v : X i × (ε → R)) : ∀ j, X j := update M.x0 i v.1

theorem view_cfg (i x u) : M.view i (M.cx i (M.view i x u)) (M.cu i (M.view i x u)) = M.view i x u := by
  refine Prod.ext (by simp [view, cx]) ?_
  funext e
  simp only [view, cx, cu]
  by_cases hi : i ∈ M.ends e
  · have h := M.supp e i x (update M.x0 i (x i)) (by simp) (u e)
    simp only [hi, if_true, sec, dif_pos h]
    exact h.choose_spec
  · exact M.silent e i hi _ _ _ _

noncomputable def φ (i : S) (v : X i × (ε → R)) : ℤ := M.Y (M.cx i v) (M.cu i v)
noncomputable def t (i : S) (x : ∀ j, X j) (u : ∀ e, U e) : ℤ := M.φ i (M.view i x u)
noncomputable def P (i j : S) (x : ∀ j, X j) (u : ∀ e, U e) : ℤ := M.y j (M.view j (M.cx i (M.view i x u)) (M.cu i (M.view i x u)))
noncomputable def Z (x : ∀ j, X j) (u : ∀ e, U e) : ℤ := M.Y x u - ∑ i, M.t i x u

theorem cong' (x u) : Q ∣ M.Y x u - ∑ i, M.y i (M.view i x u) := (M.cong x u).symm.dvd

theorem Zcong (x u) : Q ∣ M.Z x u + ∑ i, ∑ j ∈ univ.erase i, M.P i j x u := by
  have h1 := M.cong' x u
  have h2 : ∀ i, Q ∣ M.t i x u - (M.y i (M.view i x u) + ∑ j ∈ univ.erase i, M.P i j x u) := by
    intro i
    have := M.cong' (M.cx i (M.view i x u)) (M.cu i (M.view i x u))
    rw [← Finset.add_sum_erase _ _ (mem_univ i), view_cfg] at this
    exact this
  have h3 := Finset.dvd_sum (s := univ) fun i _ => h2 i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h3
  have := dvd_sub h1 h3
  refine dvd_of_eq this ?_
  unfold Z; ring

theorem view_upd {i e} (h : i ∉ M.ends e) (x u a) : M.view i x (update u e a) = M.view i x u := by
  refine Prod.ext rfl ?_
  funext e'
  simp only [view]
  by_cases he : e' = e
  · subst he; exact M.silent _ i h _ _ _ _
  · rw [update_of_ne he]

theorem P_upd {i j e} (h : i ∉ M.ends e ∨ j ∉ M.ends e) (x u a) :
    M.P i j x (update u e a) = M.P i j x u := by
  rcases h with h | h
  · simp only [P, M.view_upd h]
  · unfold P; congr 1
    refine Prod.ext rfl ?_
    funext e'
    by_cases he : e' = e
    · subst he; exact M.silent _ j h _ _ _ _
    · simp only [view, cx, cu, update_of_ne he]

theorem P_updx {i j k : S} (hij : j ≠ i) (hi : k ≠ i) (hj : k ≠ j) (x u b) :
    M.P i j (update x k b) u = M.P i j x u := by
  unfold P; congr 1
  have e0 : update x k b i = x i := update_of_ne hi.symm _ _
  refine Prod.ext (by simp only [view, cx, e0]) ?_
  funext e
  by_cases hje : j ∈ M.ends e
  · by_cases hie : i ∈ M.ends e
    · have hk : k ∉ M.ends e := by
        intro hk
        have h3 : ({i, j, k} : Finset S) ⊆ M.ends e := by
          intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have h4 := Finset.card_le_card h3
        rw [Finset.card_eq_three.2 ⟨i, j, k, hij.symm, hi.symm, hj.symm, rfl⟩] at h4
        have := M.card_ends e; omega
      simp only [view, cx, cu, e0, M.reads e i _ k hk]
    · simp only [view, cx, cu, e0, hie, if_false]
  · exact M.silent _ j hje _ _ _ _

variable {M} {lo wd : ℝ} (hI : ∀ x u, lo ≤ M.Y x u ∧ M.Y x u ≤ lo + wd) (hq : 4 * wd < Q)
include hI hq

theorem wd_nonneg : 0 ≤ wd := by have := hI M.x0 M.u0; linarith

theorem Z2 (x) {e e' : ε} (h : e ≠ e') (u a a') : dd e a e' a' u (M.Z x) = 0 := by
  have hw := wd_nonneg hI hq
  have hP : dd e a e' a' u (fun u => ∑ i, ∑ j ∈ univ.erase i, M.P i j x u) = 0 := by
    rw [dd_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dd_sum]
    refine Finset.sum_eq_zero fun j hj => dd_zero h _ _ _ _ ?_
    by_cases h1 : i ∈ M.ends e ∧ j ∈ M.ends e
    · right; intro u a
      refine M.P_upd ?_ _ _ _
      by_contra hc; push Not at hc
      exact h (M.simple e e' i j h1.1 hc.1 h1.2 hc.2 (ne_of_mem_erase hj).symm)
    · left; intro u a; exact M.P_upd (not_and_or.1 h1) _ _ _
  have hd : Q ∣ dd e a e' a' u (M.Z x) := by
    have := dvd_add (dvd_sub (dvd_sub (M.Zcong x u) (M.Zcong x (update u e a))) (M.Zcong x (update u e' a')))
      (M.Zcong x (update (update u e' a') e a))
    refine dvd_of_eq this ?_
    unfold dd at hP ⊢; linarith
  have ht0 : ∀ i, ¬ (i ∈ M.ends e ∧ i ∈ M.ends e') → dd e a e' a' u (M.t i x) = 0 := by
    intro i hi
    refine dd_zero h _ _ _ _ ?_
    rcases not_and_or.1 hi with hi | hi
    · left; intro u a; simp only [t, M.view_upd hi]
    · right; intro u a; simp only [t, M.view_upd hi]
  have ht : |((∑ i, dd e a e' a' u (M.t i x) : ℤ) : ℝ)| ≤ 2 * wd := by
    by_cases hc : ∃ i, i ∈ M.ends e ∧ i ∈ M.ends e'
    · obtain ⟨i, hi⟩ := hc
      rw [Finset.sum_eq_single i]
      · exact dd_abs _ _ _ _ _ _ fun u => hI _ _
      · intro j _ hj
        exact ht0 j fun hh => h (M.simple e e' j i hh.1 hh.2 hi.1 hi.2 hj)
      · simp
    · rw [Finset.sum_eq_zero fun i _ => ht0 i fun hh => hc ⟨i, hh⟩]; simpa using hw
  have e1 : dd e a e' a' u (M.Z x) = dd e a e' a' u (M.Y x) - ∑ i, dd e a e' a' u (M.t i x) := by
    rw [← dd_sum]; unfold dd Z; ring
  refine small hd (B := 4 * wd) ?_ hq
  rw [e1, Int.cast_sub]
  have := dd_abs e a e' a' u (M.Y x) (hI x)
  exact (abs_sub _ _).trans (by linarith)

theorem Zadd (x) :
    (∀ e a b u u', (M.Z x (update u e a) : ℝ) - M.Z x (update u e b) =
      M.Z x (update u' e a) - M.Z x (update u' e b)) ∧
    ∀ u0 u, (M.Z x u : ℝ) = M.Z x u0 + ∑ e, ((M.Z x (update u0 e (u e)) : ℝ) - M.Z x u0) :=
  additive (fun u => (M.Z x u : ℝ)) fun e e' h u a a' => by
    have := Z2 hI hq x h u a a'
    unfold dd at this; exact_mod_cast this

theorem ZX {h : S} {e : ε} (he : h ∉ M.ends e) (x k a b) :
    (M.Z (update x h k) (update M.u0 e a) : ℝ) - M.Z (update x h k) (update M.u0 e b) =
      M.Z x (update M.u0 e a) - M.Z x (update M.u0 e b) := by
  have hw := wd_nonneg hI hq
  have hv : ∀ e', ∃ a' : U e', e' ≠ e → ∀ i ∈ M.ends e,
      M.ρ e' i (update x h k) a' = M.ρ e' i x (M.u0 e') := by
    intro e'
    by_cases hc : ∃ i, i ∈ M.ends e ∧ i ∈ M.ends e'
    · obtain ⟨i, hi⟩ := hc
      have hih : i ≠ h := fun hh => he (hh ▸ hi.1)
      obtain ⟨a', ha'⟩ := M.supp e' i x (update x h k) (update_of_ne hih _ _).symm (M.u0 e')
      refine ⟨a', fun hne j hj => ?_⟩
      by_cases hj' : j ∈ M.ends e'
      · by_cases hji : j = i
        · subst hji; exact ha'
        · exact absurd (M.simple e' e j i hj' hj hi.2 hi.1 hji) hne
      · exact M.silent _ j hj' _ _ _ _
    · exact ⟨M.u0 e', fun _ j hj => M.silent _ j (fun hh => hc ⟨j, hj, hh⟩) _ _ _ _⟩
  choose v hv using hv
  rw [(Zadd hI hq (update x h k)).1 e a b M.u0 v]
  have hview : ∀ i ∈ M.ends e, ∀ c, M.view i (update x h k) (update v e c) = M.view i x (update M.u0 e c) := by
    intro i hi c
    have hih : i ≠ h := fun hh => he (hh ▸ hi)
    refine Prod.ext (update_of_ne hih _ _) ?_
    funext e'
    simp only [view]
    by_cases hee : e' = e
    · subst hee; simp only [update_self]; exact M.reads _ i _ h he _ _
    · rw [update_of_ne hee, update_of_ne hee]; exact hv e' hee i hi
  have key : ∀ F : ∀ i, X i × (ε → R) → ℤ,
      (∑ i, F i (M.view i (update x h k) (update v e a))) - ∑ i, F i (M.view i (update x h k) (update v e b)) =
      (∑ i, F i (M.view i x (update M.u0 e a))) - ∑ i, F i (M.view i x (update M.u0 e b)) := by
    intro F
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ M.ends e
    · rw [hview i hi, hview i hi]
    · simp only [M.view_upd hi, sub_self]
  have hY : M.Y (update x h k) (update v e a) - M.Y (update x h k) (update v e b) -
      (M.Y x (update M.u0 e a) - M.Y x (update M.u0 e b)) = 0 := by
    refine small (Q := Q) (B := 4 * wd) ?_ ?_ hq
    · have := dvd_sub (dvd_sub (M.cong' (update x h k) (update v e a)) (M.cong' (update x h k) (update v e b)))
        (dvd_sub (M.cong' x (update M.u0 e a)) (M.cong' x (update M.u0 e b)))
      refine dvd_of_eq this ?_
      have := key M.y; linarith
    · have h1 := hI (update x h k) (update v e a); have h2 := hI (update x h k) (update v e b)
      have h3 := hI x (update M.u0 e a); have h4 := hI x (update M.u0 e b)
      push_cast; rw [abs_le]; constructor <;> linarith
  have h5 := key M.φ
  have : M.Z (update x h k) (update v e a) - M.Z (update x h k) (update v e b) =
      M.Z x (update M.u0 e a) - M.Z x (update M.u0 e b) := by
    simp only [Z, t]; linarith
  exact_mod_cast this

theorem Zeq (x u u') (h : ∀ i, M.view i x u = M.view i x u') : M.Z x u = M.Z x u' := by
  have hw := wd_nonneg hI hq
  have : M.Y x u - M.Y x u' = 0 := by
    refine small (Q := Q) (B := 4 * wd) ?_ ?_ hq
    · have := dvd_sub (M.cong' x u) (M.cong' x u')
      simp only [h] at this
      exact dvd_of_eq this (by ring)
    · have h1 := hI x u; have h2 := hI x u'
      push_cast; rw [abs_le]; constructor <;> linarith
  simp only [Z, t, h]; linarith

end Model

end LowerBounds.Joint.Pairs
