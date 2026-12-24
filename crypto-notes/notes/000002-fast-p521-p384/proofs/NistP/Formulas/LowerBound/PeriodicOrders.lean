import NistP.Formulas.LowerBound.PeriodicDefs
import NistP.Formulas.LowerBound.Places
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Periodic programs: orders of the values, and the values sorted by weight
-/
namespace NistP.LowerBound

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {σ : F →ₐ[k] F}

namespace Places
variable (E : Places σ) (Q : E.P) {f g : F}

theorem ord_one : E.ord Q 1 = 0 := by simpa using E.ord_const Q (c := 1) one_ne_zero

theorem ord_pow (hf : f ≠ 0) (n : ℕ) : E.ord Q (f ^ n) = n * E.ord Q f := by
  induction n with
  | zero => simp [ord_one]
  | succ n ih => rw [pow_succ, E.ord_mul Q (pow_ne_zero n hf) hf, ih]; push_cast; ring

theorem ord_div (hf : f ≠ 0) (hg : g ≠ 0) : E.ord Q (f / g) = E.ord Q f - E.ord Q g := by
  have := E.ord_mul Q (div_ne_zero hf hg) hg
  rw [div_mul_cancel₀ _ hg] at this
  omega

theorem ord_smul {c : k} (hc : c ≠ 0) (hf : f ≠ 0) : E.ord Q (c • f) = E.ord Q f := by
  rw [Algebra.smul_def, E.ord_mul Q ((map_ne_zero _).2 hc) hf, E.ord_const Q hc, zero_add]

theorem ord_add_of_lt (hf : f ≠ 0) (h : g ≠ 0 → E.ord Q f < E.ord Q g) :
    f + g ≠ 0 ∧ E.ord Q (f + g) = E.ord Q f := by
  by_cases hg : g = 0
  · simp [hg, hf]
  have lt := h hg
  have neg : E.ord Q (-g) = E.ord Q g := by
    simpa using E.ord_smul Q (c := -1) (by simp) hg
  have hne : f + g ≠ 0 := fun h0 => by
    rw [eq_neg_of_add_eq_zero_left h0, neg] at lt
    omega
  have a := E.ord_add Q hf hg hne
  have b := E.ord_add Q hne (neg_ne_zero.2 hg) (by simpa using hf)
  rw [add_neg_cancel_right, neg] at b
  exact ⟨hne, by omega⟩

/-- A combination vanishes to the order of one of its terms at least. -/
theorem exists_le_of_mem_span {S : Set F} (h : f ∈ Submodule.span k S) (hf : f ≠ 0) :
    ∃ s ∈ S, E.ord Q s ≤ E.ord Q f := by
  induction h using Submodule.span_induction with
  | mem s hs => exact ⟨s, hs, le_rfl⟩
  | zero => exact absurd rfl hf
  | add f g _ _ ihf ihg =>
    by_cases h1 : f = 0
    · subst h1; simpa using ihg (by simpa using hf)
    by_cases h2 : g = 0
    · subst h2; simpa using ihf h1
    obtain ⟨s, hs, l⟩ := ihf h1
    obtain ⟨s', hs', l'⟩ := ihg h2
    rcases min_le_iff.1 (E.ord_add Q h1 h2 hf) with m | m
    exacts [⟨s, hs, l.trans m⟩, ⟨s', hs', l'.trans m⟩]
  | smul c f _ ih =>
    have hc : c ≠ 0 := left_ne_zero_of_smul hf
    have h1 : f ≠ 0 := right_ne_zero_of_smul hf
    rw [E.ord_smul Q hc h1]
    exact ih h1

end Places

namespace Run
variable {ι : Type*} (R : Run σ ι)

/-- The value of the same class in the next period. -/
def sh (j : ι × ℕ) : ι × ℕ := (j.1, j.2 + 1)

theorem wt_sh (j : ι × ℕ) : R.wt (sh j) = R.D * R.wt j := by simp only [wt, sh, pow_succ]; ring

theorem val_sh (j : ι × ℕ) : R.val (sh j) = σ (R.val j) * R.ψ ^ R.wt j := R.next j.1 j.2

theorem wt_pos (j : ι × ℕ) : 0 < R.wt j := Nat.mul_pos (R.w_pos _) (pow_pos (by linarith [R.two_le]) _)

theorem lt_wt (j : ι × ℕ) : j.2 < R.wt j :=
  (Nat.lt_pow_self R.two_le).trans_le (Nat.le_mul_of_pos_left _ (R.w_pos _))

theorem ψ_ne (j : ι × ℕ) : R.ψ ≠ 0 := fun h => R.val_ne (sh j) (by
  rw [val_sh, h, zero_pow (R.wt_pos j).ne', mul_zero])

theorem sh_injective : Function.Injective (sh : ι × ℕ → ι × ℕ) := fun a b h => by
  simp only [sh, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
  exact Prod.ext h.1 h.2

theorem wt_iterate (m : ℕ) (j : ι × ℕ) : R.wt (sh^[m] j) = R.D ^ m * R.wt j := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', wt_sh, ih]; ring

theorem products_sh {d : ℕ} {f : F} (h : f ∈ R.products d) : σ f * R.ψ ^ d ∈ R.products (R.D * d) := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, l, rfl, rfl⟩ := hf
    exact Submodule.subset_span ⟨sh j, sh l, by rw [wt_sh, wt_sh, mul_add], by
      rw [val_sh, val_sh, map_mul, pow_add]; ring⟩
  | zero => simp
  | add f g _ _ hf hg => rw [map_add, add_mul]; exact add_mem hf hg
  | smul c f _ hf => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ c hf

theorem mem_products_of_le {i : ι} {r s : ℕ} (h : R.val (i, r) ∈ R.products (R.wt (i, r))) (hs : r ≤ s) :
    R.val (i, s) ∈ R.products (R.wt (i, s)) := by
  induction hs with
  | refl => exact h
  | step _ ih => exact (R.val_sh (i, _)).symm ▸ (R.wt_sh (i, _)).symm ▸ R.products_sh ih

variable [Fintype ι]

/-- The values of weight `t` or more in the order of their weights; each of them is a sum of products. -/
structure Sorted where
  t : ℕ
  u : ℕ → ι × ℕ
  u_add : ∀ c, u (c + Fintype.card ι) = sh (u c)
  mono : Monotone fun c => R.wt (u c)
  le_wt : ∀ c, t ≤ R.wt (u c)
  early_or : ∀ j, R.wt j < t ∨ ∃ c, u c = j
  late : ∀ c, R.val (u c) ∈ R.products (R.wt (u c))
  first : ∀ i, R.wt (i, 0) < t

theorem nonempty_sorted [Nonempty ι] (h : R.Computes) : Nonempty R.Sorted := by
  choose r hr using h
  have hD : 0 < R.D := by linarith [R.two_le]
  obtain ⟨t, ht⟩ : ∃ t, ∀ i, R.wt (i, r i) < t :=
    ⟨(Finset.univ.sup fun i => R.wt (i, r i)) + 1, fun i =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun i => R.wt (i, r i)) (Finset.mem_univ i))⟩
  have up : ∀ i {a b}, a ≤ b → R.wt (i, a) ≤ R.wt (i, b) := fun i a b h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD h)
  have ex : ∀ i, ∃ s, t ≤ R.wt (i, s) := fun i => ⟨t, (R.lt_wt (i, t)).le⟩
  let ρ i := Nat.find (ex i)
  have hρ : ∀ i, t ≤ R.wt (i, ρ i) := fun i => Nat.find_spec (ex i)
  have lt : ∀ i, r i < ρ i := fun i => by
    by_contra hle
    exact absurd ((hρ i).trans (up i (not_lt.1 hle))) (not_le.2 (ht i))
  have hρ' : ∀ i, R.wt (i, ρ i) < R.D * t := fun i => by
    obtain ⟨s, hs⟩ : ∃ s, ρ i = s + 1 := ⟨ρ i - 1, by have := lt i; omega⟩
    have := not_le.1 (Nat.find_min (ex i) (show s < ρ i by omega))
    rw [hs]
    exact (R.wt_sh (i, s)).trans_lt (Nat.mul_lt_mul_of_pos_left this hD)
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  let e := (Fintype.equivFin ι).symm
  let f : Fin (Fintype.card ι) → ℕ := fun a => R.wt (e a, ρ (e a))
  let cl : ℕ → ι := fun c => e (Tuple.sort f ⟨c % Fintype.card ι, Nat.mod_lt _ hn⟩)
  have w : ∀ c, R.wt (cl c, ρ (cl c) + c / Fintype.card ι)
      = R.wt (cl c, ρ (cl c)) * R.D ^ (c / Fintype.card ι) := fun c => by
    simp only [wt, pow_add, mul_assoc]
  refine ⟨t, fun c => (cl c, ρ (cl c) + c / Fintype.card ι), fun c => ?_, fun c c' hc => ?_,
    fun c => (hρ _).trans (up _ (Nat.le_add_right ..)), fun ⟨i, s⟩ => ?_,
    fun c => R.mem_products_of_le (hr _) ((lt _).le.trans (Nat.le_add_right ..)),
    fun i => (up i (Nat.zero_le _)).trans_lt (ht i)⟩
  · have : cl (c + Fintype.card ι) = cl c := by simp only [cl, Nat.add_mod_right]
    simp only [sh, this, Nat.add_div_right _ hn, add_assoc]
  · simp only [w]
    rcases (Nat.div_le_div_right (c := Fintype.card ι) hc).eq_or_lt with q | q
    · rw [q]
      refine Nat.mul_le_mul_right _ (Tuple.monotone_sort f (show c % _ ≤ c' % _ from ?_))
      have a := Nat.div_add_mod c (Fintype.card ι)
      have b := Nat.div_add_mod c' (Fintype.card ι)
      rw [q] at a
      omega
    · calc _ ≤ R.D * t * R.D ^ (c / Fintype.card ι) := Nat.mul_le_mul_right _ (hρ' _).le
        _ = t * R.D ^ (c / Fintype.card ι + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul (hρ _) (Nat.pow_le_pow_right hD q)
  · by_cases hs : R.wt (i, s) < t
    · exact .inl hs
    have hle : ρ i ≤ s := Nat.find_min' (ex i) (not_lt.1 hs)
    let a := (Tuple.sort f).symm (e.symm i)
    have : cl (a + Fintype.card ι * (s - ρ i)) = i := by
      simp only [cl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2, Fin.eta]
      simp [a]
    refine .inr ⟨a + Fintype.card ι * (s - ρ i), ?_⟩
    simp only [this, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt a.2]
    congr 1
    omega

end Run
end NistP.LowerBound
