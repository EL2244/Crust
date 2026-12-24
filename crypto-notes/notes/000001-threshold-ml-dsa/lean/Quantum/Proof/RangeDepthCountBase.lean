import Quantum.Proof.RangeDepthPlan
/-! # The fibres of lift, and iota as an isometry -/
noncomputable section
namespace Quantum.Deep.Count
open Classical Finset Matrix
variable {B C Y U A V : Type} [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A] [Fintype V]

/-- The number of filled cells. -/
def nfill (D : DB C V) : ℕ := #{c | D c ≠ none}
/-- The entry of iota at a database. -/
def wt (U A : Type) [Fintype U] [Fintype A] (D : DB C Y) : ℝ :=
  √((Fintype.card U : ℝ) ^ nfill D / Fintype.card U ^ Fintype.card A)
variable {a : C → Y → A}
omit [Fintype Y] in
theorem wt_sq (D : DB C Y) : wt U A D ^ 2 = (Fintype.card U : ℝ) ^ nfill D / Fintype.card U ^ Fintype.card A :=
  Real.sq_sqrt (by positivity)
omit [Fintype Y] in
theorem wt_nonneg (D : DB C Y) : 0 ≤ wt U A D := Real.sqrt_nonneg _
omit [Fintype C] [Fintype Y] [Fintype U] [Fintype A] in
theorem lift_eq_iff (D : DB C Y) (Γ : A → U) (E : DB C (Y × U)) :
    lift a D Γ = E ↔ D = (fun x => (E x).map Prod.fst) ∧ ∀ x p, E x = some p → Γ (a x p.1) = p.2 := by
  constructor
  · rintro rfl
    refine ⟨funext fun x => ?_, fun x p h => ?_⟩
    · unfold lift; cases D x <;> rfl
    · unfold lift at h; cases hD : D x with
      | none => rw [hD] at h; cases h
      | some u => rw [hD] at h; cases h; rfl
  · rintro ⟨rfl, h⟩
    funext x; unfold lift
    cases hE : E x with
    | none => simp only [hE, Option.map_none]
    | some p => simp only [hE, Option.map_some, h x p hE]
/-- The tables that meet an ideal database whose first parts differ. -/
theorem count_tables (ha : Addr a) {E : DB C (Y × U)} (hE : Apart E) :
    nfill E ≤ Fintype.card A ∧ ∑ Γ : A → U, (if ∀ x p, E x = some p → Γ (a x p.1) = p.2 then (1 : ℝ) else 0) =
      (Fintype.card U : ℝ) ^ (Fintype.card A - nfill E) := by
  let hit (z : A) : Prop := ∃ x p, E x = some p ∧ a x p.1 = z
  have uniq {x x' p p'} (h : E x = some p) (h' : E x' = some p') (e : a x p.1 = a x' p'.1) : x = x' :=
    hE x x' p p' h h' (ha _ _ _ _ e)
  have card : #{z | hit z} = nfill E := by
    refine (card_bij (fun x hx => a x ((E x).get (Option.ne_none_iff_isSome.1 (mem_filter.1 hx).2)).1) ?_ ?_ ?_).symm
    · exact fun x hx => mem_filter.2 ⟨mem_univ _, x, _, (Option.some_get _).symm, rfl⟩
    · exact fun x hx x' hx' e => uniq (Option.some_get _).symm (Option.some_get _).symm e
    · intro z hz
      obtain ⟨x, p, h, rfl⟩ := (mem_filter.1 hz).2
      exact ⟨x, mem_filter.2 ⟨mem_univ _, by simp [h]⟩, by simp [h]⟩
  refine ⟨card ▸ card_le_univ _, ?_⟩
  let f (z : A) (u : U) : ℝ := if ∀ x p, E x = some p → a x p.1 = z → u = p.2 then 1 else 0
  have e1 (Γ : A → U) : (if ∀ x p, E x = some p → Γ (a x p.1) = p.2 then (1 : ℝ) else 0) = ∏ z, f z (Γ z) := by
    simp only [f, prod_ite_zero, prod_const_one, mem_univ, true_imp_iff]
    refine if_congr ⟨fun h z x p hx e => e ▸ h x p hx, fun h x p hx => h _ x p hx rfl⟩ rfl rfl
  have e2 (z : A) : ∑ u, f z u = if hit z then 1 else (Fintype.card U : ℝ) := by
    split_ifs with h
    · obtain ⟨x, p, hx, rfl⟩ := h
      have (u : U) : f (a x p.1) u = if u = p.2 then 1 else 0 := by
        refine if_congr ⟨fun h => h x p hx rfl, fun h x' p' hx' e => ?_⟩ rfl rfl
        obtain rfl := uniq hx' hx e
        rw [hx] at hx'; cases hx'; exact h
      simp [this]
    · have (u : U) : f z u = 1 := if_pos fun x p hx e => absurd ⟨x, p, hx, e⟩ h
      simp [this]
  simp only [e1]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  simp only [e2]
  rw [prod_ite, prod_const_one, one_mul, prod_const, ← card, filter_not, card_univ_sdiff]
omit [Fintype Y] [Fintype U] in
theorem nfill_map (E : DB C (Y × U)) : nfill (fun x => (E x).map Prod.fst) = nfill E := by
  unfold nfill; congr 1; ext c; simp
/-- A sum over real states of a function of the lifted database is the sum over ideal databases. -/
theorem lift_sum [Nonempty U] (ha : Addr a) (g : DB C (Y × U) → ℝ) (hg : ∀ E, g E ≠ 0 → Apart E) :
    ∑ D : DB C Y, ∑ Γ : A → U, wt U A D ^ 2 * g (lift a D Γ) = ∑ E, g E := by
  have hU : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have e (D : DB C Y) (Γ : A → U) : wt U A D ^ 2 * g (lift a D Γ) =
      ∑ E, if lift a D Γ = E then wt U A D ^ 2 * g E else 0 := by simp
  simp only [e]
  rw [sum_congr rfl fun D _ => sum_comm, sum_comm]
  refine sum_congr rfl fun E _ => ?_
  by_cases h0 : g E = 0
  · simp [h0]
  obtain ⟨le, cnt⟩ := count_tables ha (hg E h0)
  simp only [lift_eq_iff, ite_and]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, if_true]
  have (Γ : A → U) : (if ∀ x p, E x = some p → Γ (a x p.1) = p.2 then wt U A (fun x => (E x).map Prod.fst) ^ 2 * g E else 0) =
      (if ∀ x p, E x = some p → Γ (a x p.1) = p.2 then (1 : ℝ) else 0) * (wt U A (fun x => (E x).map Prod.fst) ^ 2 * g E) := by
    split_ifs <;> simp
  simp only [this]
  rw [← sum_mul, cnt, wt_sq, nfill_map, ← mul_assoc, mul_div_assoc', ← pow_add, Nat.sub_add_cancel le,
    div_self (by positivity), one_mul]
theorem iota_apply (ω : Ideal B C Y U → ℂ) (i : Real B C Y U A) :
    (iota a *ᵥ ω) i = (wt U A i.2.1 : ℂ) * ω (i.1, lift a i.2.1 i.2.2) := by
  simp only [mulVec, dotProduct, iota, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  rfl
theorem iota_sq [Nonempty U] (ha : Addr a) (ω : Ideal B C Y U → ℂ) (hω : On (fun i => Apart i.2) ω) :
    ∑ i, ‖(iota a *ᵥ ω) i‖ ^ 2 = ∑ j, ‖ω j‖ ^ 2 := by
  simp only [iota_apply, Fintype.sum_prod_type, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine sum_congr rfl fun b _ => ?_
  exact lift_sum ha (fun E => ‖ω (b, E)‖ ^ 2) fun E h => hω (b, E) fun e => h (by simp [e])
end Count
theorem iotaNorm : IotaNorm := fun _ _ _ _ _ _ _ _ _ _ _ _ ω ha hω => by
  unfold len; rw [Count.iota_sq ha ω hω]
end Quantum.Deep
