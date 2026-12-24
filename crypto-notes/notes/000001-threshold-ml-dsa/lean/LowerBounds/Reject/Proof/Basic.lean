import LowerBounds.Reject.Statement
/-! # Sums over the states of all parties

Facts on sums in `ℝ≥0∞` over tuples of states: a sum of products is a product of sums, the product distribution
`each T σ` has the product of masses, and a sum over all tuples can be taken over party `j`'s state last. -/
noncomputable section
namespace LowerBounds.Reject
open Classical Common Function Finset
open scoped ENNReal

variable {U R Z Y : Type} {T : ℕ}

/-- A sum over tuples of a product is the product of the sums. -/
theorem tsum_pi_prod : ∀ {T : ℕ} (f : Fin T → Y → ℝ≥0∞), ∑' x : Fin T → Y, ∏ j, f j (x j) = ∏ j, ∑' y, f j y
  | 0, f => by
    simp only [univ_eq_empty, prod_empty]
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → Y)]
    intro b hb; exact absurd (Subsingleton.elim b _) hb
  | T + 1, f => by
    rw [← (Fin.consEquiv fun _ : Fin (T + 1) => Y).tsum_eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    rw [ENNReal.tsum_prod', Fin.prod_univ_succ]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, tsum_pi_prod (fun j => f j.succ)]

/-- The product distribution gives each tuple the product of the masses. -/
theorem each_apply : ∀ {T : ℕ} (σ : Fin T → PMF Y) (x : Fin T → Y), each T σ x = ∏ j, σ j (x j)
  | 0, σ, x => by
    simp only [univ_eq_empty, prod_empty]
    show (PMF.pure Fin.elim0 : PMF (Fin 0 → Y)) x = 1
    rw [PMF.pure_apply, if_pos (Subsingleton.elim _ _)]
  | T + 1, σ, x => by
    show ((σ 0).bind fun a => (each T fun i => σ i.succ).bind fun v => PMF.pure (Fin.cons a v)) x = _
    rw [PMF.bind_apply, tsum_eq_single (x 0)]
    · rw [PMF.bind_apply, tsum_eq_single (Fin.tail x)]
      · rw [PMF.pure_apply, if_pos (Fin.cons_self_tail x).symm, mul_one, each_apply, Fin.prod_univ_succ]
        rfl
      · intro v hv
        rw [PMF.pure_apply, if_neg, mul_zero]
        intro h; apply hv; rw [h, Fin.tail_cons]
    · intro a ha
      rw [mul_eq_zero]; right
      rw [PMF.bind_apply]
      refine ENNReal.tsum_eq_zero.2 fun v => ?_
      rw [PMF.pure_apply, if_neg, mul_zero]
      intro h; apply ha; rw [h, Fin.cons_zero]

theorem mean_each (σ : Fin T → PMF Y) (f : (Fin T → Y) → ℝ≥0∞) :
    mean (each T σ) f = ∑' x, (∏ j, σ j (x j)) * f x := by
  simp only [mean, each_apply]

/-- A sum over all tuples can hold party `j` at `y₀` and then sum over party `j`'s state. -/
theorem tsum_split (j : Fin T) (y₀ : Y) (F : (Fin T → Y) → ℝ≥0∞) :
    ∑' x, F x = ∑' x, if x j = y₀ then ∑' y, F (update x j y) else 0 := by
  let s : Set ((Fin T → Y) × Y) := {p | p.1 j = y₀}
  let e : s ≃ (Fin T → Y) :=
    { toFun := fun p => update p.1.1 j p.1.2
      invFun := fun x => ⟨(update x j y₀, x j), by simp [s]⟩
      left_inv := by
        rintro ⟨⟨x, y⟩, hx⟩
        simp only [update_idem, update_self]
        congr
        simp only [s, Set.mem_ofPred_eq] at hx
        rw [← hx, update_eq_self]
      right_inv := by intro x; simp [update_idem, update_eq_self] }
  calc ∑' x, F x = ∑' c : s, F (e c) := (e.tsum_eq _).symm
    _ = ∑' p, s.indicator (fun p => F (update p.1 j p.2)) p := tsum_subtype s (fun p => F (update p.1 j p.2))
    _ = _ := by
      rw [ENNReal.tsum_prod']
      refine tsum_congr fun x => ?_
      by_cases hx : x j = y₀
      · simp [s, Set.indicator, hx]
      · simp [s, Set.indicator, hx]

namespace Party
variable (A : Party U R Z)

theorem state_apply (y : U × R) : A.state y = A.key y.1 * A.nonce y.1 y.2 := by
  rw [state, PMF.bind_apply, tsum_eq_single y.1]
  · rw [PMF.map_apply, tsum_eq_single y.2]
    · simp
    · intro r hr; rw [if_neg]; intro h; exact hr (Prod.ext_iff.1 h).2.symm
  · intro u hu
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
    intro r; rw [if_neg]; intro h; exact hu (Prod.ext_iff.1 h).1.symm

/-- The mass of the state `y` when the key part is `u` and the response is `z`, and 0 otherwise. -/
def cut (u : U) (z : Z) (y : U × R) : ℝ≥0∞ := if y.1 = u ∧ A.resp y.1 y.2 = z then A.nonce u y.2 else 0

theorem tsum_cut (ψ : U × R → ℝ≥0∞) (u : U) (z : Z) : ∑' y, A.cut u z y * ψ y = A.shown ψ u z := by
  rw [ENNReal.tsum_prod', tsum_eq_single u]
  · unfold shown cut
    refine tsum_congr fun r => ?_
    by_cases h : A.resp u r = z <;> simp [h]
  · intro a ha
    refine ENNReal.tsum_eq_zero.2 fun r => ?_
    simp [cut, ha]

theorem key_cut (y : U × R) : ∑' u, ∑' z, A.key u * A.cut u z y = A.state y := by
  rw [state_apply, tsum_eq_single y.1, tsum_eq_single (A.resp y.1 y.2)]
  · simp [cut]
  · intro z hz; simp [cut, Ne.symm hz]
  · intro u hu
    refine ENNReal.tsum_eq_zero.2 fun z => ?_
    simp [cut, Ne.symm hu]

theorem cut_ne_zero {u : U} {z : Z} {y : U × R} (h : A.cut u z y ≠ 0) :
    y.1 = u ∧ A.resp y.1 y.2 = z ∧ A.nonce u y.2 ≠ 0 := by
  unfold cut at h
  split_ifs at h with hc
  · exact ⟨hc.1, hc.2, h⟩
  · exact absurd rfl h

theorem cut_le_one (u : U) (z : Z) (y : U × R) : A.cut u z y ≤ 1 := by
  unfold cut; split_ifs
  · exact PMF.coe_le_one _ _
  · exact zero_le_one

theorem shown_le (ψ : U × R → ℝ≥0∞) (hψ : ∀ y, ψ y ≤ 1) (u : U) (z : Z) : A.shown ψ u z ≤ A.shown 1 u z := by
  unfold shown
  refine ENNReal.tsum_le_tsum fun r => ?_
  split_ifs
  · simpa using mul_le_mul_of_nonneg_left (hψ (u, r)) (zero_le : (0 : ℝ≥0∞) ≤ A.nonce u r)
  · exact le_rfl

theorem shown_one_le (u : U) (z : Z) : A.shown 1 u z ≤ 1 := by
  calc A.shown 1 u z ≤ ∑' r, A.nonce u r := by
        unfold shown; refine ENNReal.tsum_le_tsum fun r => ?_
        split_ifs <;> simp
    _ = 1 := PMF.tsum_coe _

theorem envelope_le (z : Z) (u : U) (hu : u ∈ A.key.support) : A.envelope z ≤ A.shown 1 u z :=
  iInf_le (fun u : A.key.support => A.shown 1 u z) ⟨u, hu⟩

end Party

end LowerBounds.Reject
