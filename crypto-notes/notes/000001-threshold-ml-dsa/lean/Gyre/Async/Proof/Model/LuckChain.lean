import Gyre.Async.Statement.Sumcheck.Chain

set_option linter.unusedSectionVars false

namespace Gyre.Async.Luck

open Gyre.Async.Whole.Chain Polynomial

open scoped Classical

section Roots

variable {K A : Type} [Field K] [Fintype K] [DecidableEq K] [CommRing A] [Algebra K A]

theorem quad_card {a0 a1 a2 : A} (h : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0) :
    (Finset.univ.filter fun z : K =>
      a0 + algebraMap K A z * a1 + algebraMap K A z ^ 2 * a2 = 0).card ≤ 2 := by
  classical
  obtain ⟨v, hv, hvh⟩ : ∃ v : A, v ≠ 0 ∧ (v = a0 ∨ v = a1 ∨ v = a2) := by
    rcases h with h | h | h
    · exact ⟨a0, h, Or.inl rfl⟩
    · exact ⟨a1, h, Or.inr (Or.inl rfl)⟩
    · exact ⟨a2, h, Or.inr (Or.inr rfl)⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K A, ℓ v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv ((Module.forall_dual_apply_eq_zero_iff K v).1 hall)
  set p : K[X] := C (ℓ a0) + C (ℓ a1) * X + C (ℓ a2) * X ^ 2 with hp
  have hc0 : p.coeff 0 = ℓ a0 := by simp [hp]
  have hc1 : p.coeff 1 = ℓ a1 := by simp [hp]
  have hc2 : p.coeff 2 = ℓ a2 := by simp [hp]
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hc0 hc1 hc2
    rcases hvh with rfl | rfl | rfl
    · exact hℓ hc0.symm
    · exact hℓ hc1.symm
    · exact hℓ hc2.symm
  have hdeg : p.natDegree ≤ 2 := by
    rw [hp]
    compute_degree!
  have hev : ∀ z : K, ℓ (a0 + algebraMap K A z * a1 + algebraMap K A z ^ 2 * a2) = p.eval z := by
    intro z
    rw [← map_pow, ← Algebra.smul_def, ← Algebra.smul_def, map_add, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, hp]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  calc _ ≤ p.roots.toFinset.card := by
        refine Finset.card_le_card fun z hz => ?_
        have hz := (Finset.mem_filter.1 hz).2
        rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, ← hev, hz, map_zero]
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' _
    _ ≤ 2 := hdeg

theorem throughThree_eq {h : A} (h2 : 2 * h = 1) (d0 d1 d2 Z : A) :
    throughThree h d0 d1 d2 Z = d0 + Z * (2 * d1 - 3 * h * d0 - h * d2) + Z ^ 2 * (h * d0 - d1 + h * d2) := by
  simp only [throughThree, smul_eq_mul]
  linear_combination d0 * h2

theorem three_card {h : A} (h2 : 2 * h = 1) {d0 d1 d2 : A} (hd : d0 ≠ 0 ∨ d1 ≠ 0 ∨ d2 ≠ 0) :
    (Finset.univ.filter fun z : K => throughThree h d0 d1 d2 (algebraMap K A z) = 0).card ≤ 2 := by
  have hc : d0 ≠ 0 ∨ 2 * d1 - 3 * h * d0 - h * d2 ≠ 0 ∨ h * d0 - d1 + h * d2 ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨e0, e1, e2⟩ := hall
    have f1 : d1 = 0 := by linear_combination e1 + e2 + 2 * h * e0
    have f2 : d2 = 0 := by linear_combination 2 * e2 + 2 * f1 - 2 * h * e0 - d2 * h2
    rcases hd with hd | hd | hd
    · exact hd e0
    · exact hd f1
    · exact hd f2
  have e : (Finset.univ.filter fun z : K => throughThree h d0 d1 d2 (algebraMap K A z) = 0) =
      Finset.univ.filter fun z : K => d0 + algebraMap K A z * (2 * d1 - 3 * h * d0 - h * d2) +
        algebraMap K A z ^ 2 * (h * d0 - d1 + h * d2) = 0 := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, throughThree_eq h2]
  rw [e]
  exact quad_card hc

theorem throughThree_sub (h g0 g1 g2 e0 e1 e2 Z : A) :
    throughThree h g0 g1 g2 Z - throughThree h e0 e1 e2 Z = throughThree h (g0 - e0) (g1 - e1) (g2 - e2) Z := by
  simp only [throughThree, smul_eq_mul]
  ring

end Roots

section Chain

variable {K A : Type} [Field K] [Fintype K] [DecidableEq K] [CommRing A] [Algebra K A]

def lift {m : ℕ} (r : Fin m → K) : Fin m → A := fun b => algebraMap K A (r b)

variable (h : A) (m : ℕ) (x y : ℕ → A) (S0 : A) (g : (Fin m → K) → ℕ → A)

def pS (k : ℕ) (r : Fin m → K) : A := sumAfter h m (lift (A := A) r) S0 (g r) k

def tS (k : ℕ) (r : Fin m → K) : A := trueSum m (lift (A := A) r) x y k

def ReadsEarlier : Prop := ∀ k < m, ∀ r r' : Fin m → K, (∀ b : Fin m, b.1 < k → r b = r' b) →
  g r (2 * k) = g r' (2 * k) ∧ g r (2 * k + 1) = g r' (2 * k + 1)

def Meets (al be : A) (r : Fin m → K) (ζ : K) : Prop :=
  ends h m (lift (A := A) r) (algebraMap K A ζ) x y S0 (g r) al be 0 * ends h m (lift (A := A) r) (algebraMap K A ζ) x y S0 (g r) al be 1 =
    ends h m (lift (A := A) r) (algebraMap K A ζ) x y S0 (g r) al be 2

variable {h m x y S0 g}

theorem pS_local (hg : ReadsEarlier m g) : ∀ k ≤ m, ∀ r r' : Fin m → K, (∀ b : Fin m, b.1 < k → r b = r' b) →
    pS h m S0 g k r = pS h m S0 g k r'
  | 0, _, _, _, _ => rfl
  | k + 1, hk, r, r', hr => by
    have hk' : k < m := by omega
    have ih := pS_local hg k (by omega) r r' fun b hb => hr b (by omega)
    obtain ⟨e1, e2⟩ := hg k hk' r r' fun b hb => hr b (by omega)
    simp only [pS] at ih ⊢
    simp only [sumAfter, dif_pos hk']
    rw [ih, e1, e2]
    simp only [lift]
    rw [hr ⟨k, hk'⟩ (by simp)]

theorem tS_local (k : ℕ) (r r' : Fin m → K) (hr : ∀ b : Fin m, b.1 < k → r b = r' b) :
    tS m x y k r = tS m x y k r' := by
  simp only [tS, trueSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : ptAt m (lift (A := A) r) k t = ptAt m (lift (A := A) r') k t := by
    funext b
    simp only [ptAt, lift]
    split_ifs with hb <;> first | rw [hr b hb] | rfl
  rw [e]

theorem roundValue_local {k : ℕ} (r r' : Fin m → K) (hr : ∀ b : Fin m, b.1 < k → r b = r' b) (Z : A) :
    roundValue m (lift (A := A) r) x y k Z = roundValue m (lift (A := A) r') x y k Z :=
  roundValue_congr m x y Z fun b hb => by simp only [lift]; rw [hr b hb]

theorem step_diff (h2 : 2 * h = 1) {k : ℕ} (hk : k < m) (r : Fin m → K) :
    pS h m S0 g (k + 1) r - tS m x y (k + 1) r = throughThree h
      (g r (2 * k) - roundValue m (lift (A := A) r) x y k 0)
      ((pS h m S0 g k r - g r (2 * k)) - roundValue m (lift (A := A) r) x y k 1)
      (g r (2 * k + 1) - roundValue m (lift (A := A) r) x y k 2) (algebraMap K A (r ⟨k, hk⟩)) := by
  rw [← throughThree_sub]
  have e1 : pS h m S0 g (k + 1) r = throughThree h (g r (2 * k)) (pS h m S0 g k r - g r (2 * k))
      (g r (2 * k + 1)) (algebraMap K A (r ⟨k, hk⟩)) := by
    simp only [pS, sumAfter, dif_pos hk, lift]
  have e2 : tS m x y (k + 1) r = throughThree h (roundValue m (lift (A := A) r) x y k 0) (roundValue m (lift (A := A) r) x y k 1)
      (roundValue m (lift (A := A) r) x y k 2) (algebraMap K A (r ⟨k, hk⟩)) := by
    rw [tS, ← roundValue_at m (lift (A := A) r) x y hk, roundValue_three h2 m (lift (A := A) r) x y hk]
    rfl
  rw [e1, e2]

theorem round_call (h2 : 2 * h = 1) (hg : ReadsEarlier m g) (k : Fin m) (r : Fin m → K) :
    (Finset.univ.filter fun z : K => pS h m S0 g k r ≠ tS m x y k r ∧
      pS h m S0 g (k + 1) (Function.update r k z) = tS m x y (k + 1) (Function.update r k z)).card ≤ 2 := by
  classical
  by_cases hne : pS h m S0 g k r = tS m x y k r
  · simp [hne]
  have hagree : ∀ z : K, ∀ b : Fin m, b.1 < k.1 → Function.update r k z b = r b := fun z b hb =>
    Function.update_of_ne (fun e => by rw [e] at hb; exact lt_irrefl _ hb) _ _
  set d0 := g r (2 * k) - roundValue m (lift (A := A) r) x y k 0
  set d1 := (pS h m S0 g k r - g r (2 * k)) - roundValue m (lift (A := A) r) x y k 1
  set d2 := g r (2 * k + 1) - roundValue m (lift (A := A) r) x y k 2
  have hd : d0 ≠ 0 ∨ d1 ≠ 0 ∨ d2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have e := roundValue_split m (lift (A := A) r) x y k.2
    have : d0 + d1 = 0 := by rw [hall.1, hall.2.1, add_zero]
    rw [show tS m x y k r = trueSum m (lift (A := A) r) x y k from rfl, ← e]
    linear_combination this
  refine (Finset.card_le_card fun z hz => ?_).trans (three_card (K := K) h2 hd)
  obtain ⟨-, hz⟩ := (Finset.mem_filter.1 hz).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have e := step_diff (S0 := S0) (g := g) (x := x) (y := y) h2 k.2 (Function.update r k z)
  obtain ⟨g1, g2⟩ := hg k k.2 _ _ (hagree z)
  rw [hz, sub_self, g1, g2, pS_local hg k k.2.le _ r (hagree z), roundValue_local _ r (hagree z),
    roundValue_local _ r (hagree z), roundValue_local _ r (hagree z)] at e
  have hk : (⟨k.1, k.2⟩ : Fin m) = k := rfl
  rw [hk, Function.update_self] at e
  exact e.symm

theorem first_true (hS : S0 ≠ ∑ s ∈ Finset.range (2 ^ m), x s * y s) (r : Fin m → K)
    (hr : pS h m S0 g m r = tS m x y m r) :
    ∃ k : Fin m, pS h m S0 g k r ≠ tS m x y k r ∧ pS h m S0 g (k + 1) r = tS m x y (k + 1) r := by
  by_contra hall
  push Not at hall
  have hk : ∀ k, k ≤ m → pS h m S0 g k r ≠ tS m x y k r := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [pS, tS, sumAfter, trueSum_zero]
      exact hS
    | succ k ih => intro hk; exact hall ⟨k, by omega⟩ (ih (by omega))
  exact hk m le_rfl hr

theorem meets_diff (h2 : 2 * h = 1) (al be : A) (r : Fin m → K) (ζ : K) :
    ends h m (lift (A := A) r) (algebraMap K A ζ) x y S0 (g r) al be 0 * ends h m (lift (A := A) r) (algebraMap K A ζ) x y S0 (g r) al be 1 -
      ends h m (lift (A := A) r) (algebraMap K A ζ) x y S0 (g r) al be 2 = throughThree h
        (quad al (extendAt m x (lift (A := A) r)) be (extendAt m y (lift (A := A) r)) 0 - g r (2 * m))
        (tS m x y m r - pS h m S0 g m r)
        (quad al (extendAt m x (lift (A := A) r)) be (extendAt m y (lift (A := A) r)) 2 - g r (2 * m + 1)) (algebraMap K A ζ) := by
  rw [← throughThree_sub]
  have e1 : tS m x y m r = quad al (extendAt m x (lift (A := A) r)) be (extendAt m y (lift (A := A) r)) 1 := by
    rw [tS, trueSum_last, quad]
    ring
  rw [e1, throughThree_quad h2]
  simp only [ends, smul_eq_mul, quad, pS]

theorem end_call (h2 : 2 * h = 1) (al be : A) (r : Fin m → K) :
    (Finset.univ.filter fun ζ : K => pS h m S0 g m r ≠ tS m x y m r ∧ Meets h m x y S0 g al be r ζ).card ≤ 2 := by
  classical
  by_cases hne : pS h m S0 g m r = tS m x y m r
  · simp [hne]
  have hd : quad al (extendAt m x (lift (A := A) r)) be (extendAt m y (lift (A := A) r)) 0 - g r (2 * m) ≠ 0 ∨
      tS m x y m r - pS h m S0 g m r ≠ 0 ∨
      quad al (extendAt m x (lift (A := A) r)) be (extendAt m y (lift (A := A) r)) 2 - g r (2 * m + 1) ≠ 0 :=
    Or.inr (Or.inl (sub_ne_zero.2 (Ne.symm hne)))
  refine (Finset.card_le_card fun z hz => ?_).trans (three_card (K := K) h2 hd)
  obtain ⟨-, hz⟩ := (Finset.mem_filter.1 hz).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [← meets_diff h2 al be r z]
  exact sub_eq_zero.2 hz

theorem first_lucky (hS : S0 ≠ ∑ s ∈ Finset.range (2 ^ m), x s * y s) (al be : A) (r : Fin m → K) (ζ : K)
    (hM : Meets h m x y S0 g al be r ζ) :
    (∃ k : Fin m, pS h m S0 g k r ≠ tS m x y k r ∧ pS h m S0 g (k + 1) r = tS m x y (k + 1) r) ∨
      (pS h m S0 g m r ≠ tS m x y m r ∧ Meets h m x y S0 g al be r ζ) := by
  by_cases he : pS h m S0 g m r = tS m x y m r
  · exact Or.inl (first_true hS r he)
  · exact Or.inr ⟨he, hM⟩

end Chain

end Gyre.Async.Luck
