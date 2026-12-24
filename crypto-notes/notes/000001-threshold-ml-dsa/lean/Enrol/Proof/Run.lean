import Enrol.Proof.Deal
import Enrol.Statement.Run
import Reshare.Proof.Shift

/-! The polynomial `∏ (1 - X / z)`, the first sharing, and what equal views and shifted coins give. -/

namespace Enrol

open Polynomial Finset

variable {F P Q : Type} [Field F] [DecidableEq P] [DecidableEq Q]

section Vanisher

variable {ι : Type} (S : Finset ι) (pt : ι → F)

theorem eval_vanisher (z : F) : (vanisher S pt).eval z = ∏ i ∈ S, (1 - (pt i)⁻¹ * z) := by
  simp [vanisher, eval_prod]

theorem vanisher_eval_zero : (vanisher S pt).eval 0 = 1 := by simp [eval_vanisher]

theorem vanisher_eval_root {i : ι} (hi : i ∈ S) (h : pt i ≠ 0) : (vanisher S pt).eval (pt i) = 0 := by
  rw [eval_vanisher]
  exact prod_eq_zero hi (by rw [inv_mul_cancel₀ h, sub_self])

theorem vanisher_eval_ne {z : F} (hS : ∀ i ∈ S, pt i ≠ 0) (hz : ∀ i ∈ S, pt i ≠ z) :
    (vanisher S pt).eval z ≠ 0 := by
  rw [eval_vanisher, prod_ne_zero_iff]
  intro i hi h
  apply hz i hi
  have h' : (pt i)⁻¹ * z = 1 := by linear_combination -h
  calc pt i = pt i * ((pt i)⁻¹ * z) := by rw [h', mul_one]
    _ = z := by rw [← mul_assoc, mul_inv_cancel₀ (hS i hi), one_mul]

theorem natDegree_vanisher_le : (vanisher S pt).natDegree ≤ S.card := by
  have hfac : ∀ i ∈ S, (1 - C (pt i)⁻¹ * X).natDegree ≤ 1 := fun i _ =>
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  calc (vanisher S pt).natDegree = (∏ i ∈ S, (1 - C (pt i)⁻¹ * X)).natDegree := rfl
    _ ≤ ∑ i ∈ S, (1 - C (pt i)⁻¹ * X).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ S, 1 := sum_le_sum (f := fun i => (1 - C (pt i)⁻¹ * X).natDegree) hfac
    _ = S.card := by simp

omit [Field F] in
theorem degree_lt_of_natDegree_le {K : Type} [Field K] {g : K[X]} {n : ℕ} (h : g.natDegree ≤ n) :
    g.degree < (n + 1 : ℕ) :=
  lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le h)

omit [Field F] in
theorem natDegree_le_of_degree_lt {K : Type} [Field K] {g : K[X]} {n : ℕ} (h : g.degree < n) :
    g.natDegree ≤ n - 1 := by
  by_cases hg : g = 0
  · simp [hg]
  · have := (natDegree_lt_iff_degree_lt hg).mpr h
    omega

/-- A polynomial of degree at most `#S` that vanishes at the points of `S` is a multiple of
`vanisher S pt`, by its value at 0. -/
theorem eq_C_mul_vanisher {S : Finset ι} {pt : ι → F} (hinj : Set.InjOn pt S)
    (hne : ∀ i ∈ S, pt i ≠ 0) {g : F[X]} (hg : g.natDegree ≤ S.card)
    (hz : ∀ i ∈ S, g.eval (pt i) = 0) : g = C (g.eval 0) * vanisher S pt := by
  classical
  have h0 : (0 : F) ∉ S.image pt := by
    simp only [mem_image, not_exists, not_and]
    exact fun i hi h => hne i hi h
  apply eq_of_degree_sub_lt_of_eval_finset_eq (insert 0 (S.image pt))
  · rw [card_insert_of_notMem h0, card_image_of_injOn hinj]
    refine degree_lt_of_natDegree_le ?_
    exact (natDegree_sub_le _ _).trans
      (max_le hg ((natDegree_C_mul_le _ _).trans (natDegree_vanisher_le S pt)))
  · intro z hz'
    rw [mem_insert, mem_image] at hz'
    rcases hz' with rfl | ⟨i, hi, rfl⟩
    · simp [vanisher_eval_zero]
    · rw [hz i hi, eval_mul, vanisher_eval_root S pt hi (hne i hi), mul_zero]

end Vanisher

section First

theorem first_eq (A : Old F P) (s : F) (a : Fin (A.T - 1) → F) :
    A.first s a = C s + Reshare.Shift.asPoly a := rfl

theorem natDegree_first (A : Old F P) (s : F) (a : Fin (A.T - 1) → F) :
    (A.first s a).natDegree ≤ A.T - 1 := by
  rw [first_eq]
  exact (natDegree_add_le _ _).trans (max_le (by simp) (Reshare.Shift.natDegree_asPoly a))

theorem first_eval_zero (A : Old F P) (s : F) (a : Fin (A.T - 1) → F) : (A.first s a).eval 0 = s := by
  simp [first_eq, Reshare.Shift.eval_asPoly, Reshare.Shift.poly_zero]

theorem asPoly_add {d : ℕ} (c c' : Fin d → F) :
    Reshare.Shift.asPoly (c + c') = Reshare.Shift.asPoly c + Reshare.Shift.asPoly c' := by
  simp [Reshare.Shift.asPoly, add_mul, sum_add_distrib]

theorem asPoly_higher {d : ℕ} {L : F[X]} (h : L.natDegree ≤ d) :
    Reshare.Shift.asPoly (higher d L) = L - C (L.eval 0) := by
  have hL : L = ∑ i ∈ range (d + 1), monomial i (L.coeff i) :=
    L.as_sum_range' (d + 1) (Nat.lt_succ_of_le h)
  rw [← coeff_zero_eq_eval_zero]
  have hs : Reshare.Shift.asPoly (higher d L) = ∑ i ∈ range d, monomial (i + 1) (L.coeff (i + 1)) := by
    simp only [Reshare.Shift.asPoly, higher, C_mul_X_pow_eq_monomial]
    exact Fin.sum_univ_eq_sum_range (fun i => monomial (i + 1) (L.coeff (i + 1))) d
  rw [hs, eq_sub_iff_add_eq]
  conv_rhs => rw [hL]
  rw [sum_range_succ', monomial_zero_left]

/-- The first sharing moves by `w V` when `s` moves by `w` and its coefficients by those of `w V`. -/
theorem first_shift (A : Old F P) (s w : F) (a : Fin (A.T - 1) → F) {V : F[X]}
    (hV : V.natDegree ≤ A.T - 1) (hV0 : V.eval 0 = 1) :
    A.first (s + w) (a + higher (A.T - 1) (C w * V)) = A.first s a + C w * V := by
  have hd : (C w * V).natDegree ≤ A.T - 1 := (natDegree_C_mul_le _ _).trans hV
  rw [first_eq, first_eq, asPoly_add, asPoly_higher hd, eval_mul, eval_C, hV0, mul_one, C_add]
  ring

end First

section Views

variable (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q)
  {s s' : F} {a a' : Fin (A.T - 1) → F} {pad pad' : Q → P → F}

theorem view_share (h : view A com dealers E s a pad = view A com dealers E s' a' pad') {j : P}
    (hj : j ∈ E.old) : (A.first s a).eval (A.x j) = (A.first s' a').eval (A.x j) := by
  have := congrFun (congrArg Prod.fst h) j
  simpa [view, runView, hj] using this

theorem view_pad (h : view A com dealers E s a pad = view A com dealers E s' a' pad') {k : Q} {j : P}
    (hk : E.knows k j) : pad k j = pad' k j := by
  have := congrFun (congrFun (congrArg (fun v => v.2.1) h) k) j
  simpa [view, runView, hk] using this

theorem view_offset (h : view A com dealers E s a pad = view A com dealers E s' a' pad') {j : P} {k : Q}
    (hj : j ∈ dealers) (hk : k ∈ com.members) (hB : k ∉ com.B) :
    offsetOf com A.x (A.first s a) pad j k = offsetOf com A.x (A.first s' a') pad' j k := by
  have := congrFun (congrFun (congrArg (fun v => v.2.2) h) j) k
  simpa [view, runView, hj, hk, hB] using this

/-- Equal views give equal values of a dealer's polynomial at each member whose pad is known. -/
theorem view_deal (h : view A com dealers E s a pad = view A com dealers E s' a' pad') {j : P} {k : Q}
    (hj : j ∈ dealers) (hk : k ∈ com.members) (hkn : E.knows k j) :
    (dealOf com A.x (A.first s a) pad j).eval (com.y k)
      = (dealOf com A.x (A.first s' a') pad' j).eval (com.y k) := by
  have hp := view_pad A com dealers E h hkn
  by_cases hB : k ∈ com.B
  · simp only [dealOf, com.poly_eval_base _ _ hB]
    exact hp
  · have ho := view_offset A com dealers E h hj hk hB
    simp only [offsetOf] at ho
    simp only [dealOf, com.poly_eval, ho, hp]

end Views

section Shift

/-- A shift of one deal: when the share of `j` moves by `g₀(x j)` and its pads by the values of a
polynomial `g` of degree below `T'` with `g(0) = g₀(x j)`, its polynomial moves by `g`. -/
theorem deal_shift (com : Committee F Q) (x : P → F) (f g₀ : F[X]) (pad Δ : Q → P → F) (j : P)
    {g : F[X]} (hg : g.degree < com.T') (h0 : g.eval 0 = g₀.eval (x j))
    (hK : ∀ k ∈ com.members, Δ k j = g.eval (com.y k)) :
    dealOf com x (f + g₀) (pad + Δ) j = dealOf com x f pad j + g := by
  have hv : (fun k => (pad + Δ) k j) = (fun k => pad k j) + (fun k => Δ k j) := rfl
  simp only [dealOf, eval_add]
  rw [hv, com.poly_add, com.poly_of_eval hg h0 (fun b hb => (hK b (com.B_sub hb)).symm)]

/-- Under the same shift the offsets at the members stay. -/
theorem offset_shift (com : Committee F Q) (x : P → F) (f g₀ : F[X]) (pad Δ : Q → P → F) (j : P)
    {g : F[X]} (hg : g.degree < com.T') (h0 : g.eval 0 = g₀.eval (x j))
    (hK : ∀ k ∈ com.members, Δ k j = g.eval (com.y k)) {k : Q} (hk : k ∈ com.members) :
    offsetOf com x (f + g₀) (pad + Δ) j k = offsetOf com x f pad j k := by
  have hv : (fun k => (pad + Δ) k j) = (fun k => pad k j) + (fun k => Δ k j) := rfl
  simp only [offsetOf, eval_add]
  rw [hv, com.offset_add, com.offset_of_eval hg h0 (fun b hb => (hK b (com.B_sub hb)).symm) (hK k hk).symm,
    add_zero]

/-- A shift keeps the view of a run from any source when the source moves by `g₀` with zeros at
exposed old parties, known pads do not move, and each dealer's pads move along a polynomial of
degree below `T'` through the move of its share. -/
theorem runView_shift (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q)
    (f g₀ : F[X]) (pad Δ : Q → P → F) (hold : ∀ j ∈ E.old, g₀.eval (A.x j) = 0)
    (hknown : ∀ k j, E.knows k j → Δ k j = 0)
    (hdeal : ∀ j ∈ dealers, ∃ g : F[X], g.degree < com.T' ∧ g.eval 0 = g₀.eval (A.x j) ∧
      ∀ k ∈ com.members, Δ k j = g.eval (com.y k)) :
    runView A com dealers E (f + g₀) (pad + Δ) = runView A com dealers E f pad := by
  unfold runView
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j
    by_cases hj : j ∈ E.old
    · simp [hj, hold j hj]
    · simp [hj]
  · funext k j
    by_cases hk : E.knows k j
    · simp [hk, hknown k j hk]
    · simp [hk]
  · funext j k
    by_cases hc : j ∈ dealers ∧ k ∈ com.members ∧ k ∉ com.B
    · simp only [if_pos hc]
      obtain ⟨g, hg, h0, hK⟩ := hdeal j hc.1
      exact offset_shift com A.x _ _ pad Δ j hg h0 hK hc.2.1
    · simp only [if_neg hc]

/-- The same from the first sharing, when it moves by `w V`. -/
theorem view_shift (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q) (s w : F)
    (a : Fin (A.T - 1) → F) (pad Δ : Q → P → F) {V : F[X]} (hV : V.natDegree ≤ A.T - 1)
    (hV0 : V.eval 0 = 1) (hold : ∀ j ∈ E.old, V.eval (A.x j) = 0)
    (hknown : ∀ k j, E.knows k j → Δ k j = 0)
    (hdeal : ∀ j ∈ dealers, ∃ g : F[X], g.degree < com.T' ∧ g.eval 0 = w * V.eval (A.x j) ∧
      ∀ k ∈ com.members, Δ k j = g.eval (com.y k)) :
    view A com dealers E (s + w) (a + higher (A.T - 1) (C w * V)) (pad + Δ)
      = view A com dealers E s a pad := by
  have h := runView_shift A com dealers E (A.first s a) (C w * V) pad Δ
    (fun j hj => by rw [eval_mul, eval_C, hold j hj, mul_zero]) hknown
    (fun j hj => by
      obtain ⟨g, hg, h0, hK⟩ := hdeal j hj
      exact ⟨g, hg, by rw [h0, eval_mul, eval_C], hK⟩)
  unfold view
  rw [first_shift A s w a hV hV0]
  exact h

end Shift

/-- A shift by `w`: a bijection of the coins that keeps the view and moves the secret by `w`. -/
def ShiftsBy {Ω V : Type*} (see : F → Ω → V) (w : F) : Prop :=
  ∃ σ : Ω ≃ Ω, ∀ s ω, see (s + w) (σ ω) = see s ω

theorem sameLaw_of_shift {Ω V : Type*} [Fintype Ω] {see : F → Ω → V}
    (h : ∀ w, ShiftsBy see w) : SameLaw see := by
  classical
  intro s s' v
  obtain ⟨σ, hσ⟩ := h (s' - s)
  refine Finset.card_equiv σ fun ω => ?_
  have := hσ s ω
  rw [add_sub_cancel] at this
  simp [this]

end Enrol
