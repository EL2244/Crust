import Gyre.Engine.Proof.Steps
import Gyre.Engine.Proof.Field
import Gyre.Engine.Proof.Points
/-! # The degree test of a dealing is sound -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup}

/-- A nonzero polynomial over the field vanishes at no more points than its degree. -/
theorem exists_roots_ext {P : K[X]} (hP : P ≠ 0) {d : ℕ} (hd : P.natDegree ≤ d) :
    ∃ T : Finset (Ext Fq), #T ≤ d ∧ ∀ r : Ext Fq, P.eval r.ev = 0 → r ∈ T := by
  refine ⟨P.roots.toFinset.map toK.symm.toEmbedding, ?_, fun r hr => ?_⟩
  · rw [card_map]; exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hd)
  · exact mem_map.2 ⟨r.ev, Multiset.mem_toFinset.2 ((mem_roots hP).2 hr), toK.symm_apply_apply r⟩

/-- The weighted total of a nonzero vector vanishes at few points. -/
theorem exists_total_zero (s : Rows p Fq) :
    ∃ T : Finset (Ext Fq), #T ≤ p.rows ∧ (s ≠ 0 → ∀ γ, total γ s = 0 → γ ∈ T) := by
  by_cases hs : s = 0
  · exact ⟨∅, by simp, fun h => (h hs).elim⟩
  set P : K[X] := C (Ext.read (nth s) p.rows).ev + ∑ t ∈ range p.rows, monomial (t + 1) (algebraMap Fq K (nth s t)) with hP
  have hev : ∀ γ : Ext Fq, P.eval γ.ev = (total γ s).ev := fun γ => by
    simp [hP, total, eval_finsetSum]
  have hne : P ≠ 0 := by
    intro h0
    apply hs
    funext t
    by_cases ht : t.val < p.rows
    · have := congrArg (coeff · (t.val + 1)) h0
      simp only [hP, coeff_add, coeff_C_succ, finsetSum_coeff, coeff_monomial, add_left_inj, sum_ite_eq', mem_range, ht, if_true,
        zero_add, coeff_zero] at this
      have h2 := (algebraMap Fq K).injective (this.trans (map_zero _).symm)
      simpa [nth, t.isLt] using h2
    · have := congrArg (coeff · 0) h0
      simp only [hP, coeff_add, coeff_C_zero, finsetSum_coeff, coeff_monomial, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
        sum_const_zero, add_zero, coeff_zero] at this
      have h2 := congrFun (Ext.ev_eq_zero this) ⟨t.val - p.rows, by have := t.isLt; omega⟩
      have e : p.rows + (t.val - p.rows) = t.val := by omega
      simpa [Ext.read, nth, e, t.isLt] using h2
  have hd : P.natDegree ≤ p.rows := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun t ht => (natDegree_monomial_le _).trans (mem_range.1 ht)
  obtain ⟨T, hT, hm⟩ := exists_roots_ext hne hd
  exact ⟨T, hT, fun _ γ h => hm γ (by rw [hev, h, Ext.ev_zero])⟩

/-- The top coefficient of the interpolant on `J`. -/
def syndrome (J : Finset (Party p)) : (Party p → Fq) →ₗ[Fq] Fq := lcoeff Fq (p.f + 1) ∘ₗ Lagrange.interpolate J point
theorem syndrome_eq_zero_iff (hp : p.Ok) {J : Finset (Party p)} (hJ : #J = p.f + 2) (y : Party p → Fq) :
    syndrome J y = 0 ↔ ∃ P : Fq[X], P.natDegree ≤ p.f ∧ ∀ j ∈ J, P.eval (point j) = y j := by
  have hinj : Set.InjOn (point (p := p)) J := (point_injective hp.1).injOn
  have hdeg := Lagrange.degree_interpolate_lt y hinj
  constructor
  · intro h
    refine ⟨_, ?_, fun j hj => Lagrange.eval_interpolate_at_node y hinj hj⟩
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn'
    · exact h
    · exact coeff_eq_zero_of_degree_lt (hdeg.trans_le (by rw [hJ]; exact_mod_cast hn'))
  · rintro ⟨P, hP, hy⟩
    have : P = Lagrange.interpolate J point y :=
      Lagrange.eq_interpolate_of_eval_eq y hinj (degree_le_natDegree.trans_lt (by rw [hJ]; exact_mod_cast by omega)) hy
    show (Lagrange.interpolate J point y).coeff (p.f + 1) = 0
    rw [← this]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem total_syndrome (hp : p.Ok) {J : Finset (Party p)} (hJ : #J = p.f + 2) (v : Party p → Rows p Fq) (γ : Ext Fq)
    (σ : Fin (p.f + 1) → Ext Fq) (h : ∀ j ∈ J, ∑ e, point j ^ e.val • σ e = total γ (v j)) :
    total γ (fun t => syndrome J fun j => v j t) = 0 := by
  funext k
  have h0 : syndrome J (fun j => total γ (v j) k) = 0 := by
    refine (syndrome_eq_zero_iff hp hJ _).2 ⟨∑ e : Fin (p.f + 1), monomial e.val (σ e k), ?_, fun j hj => ?_⟩
    · exact natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ e.isLt)
    · rw [← h j hj]; simp [eval_finsetSum, mul_comm]
  have hn : ∀ x, nth (fun t => syndrome J fun j => v j t) x = syndrome J fun j => nth (v j) x := fun x => by
    unfold nth; split_ifs
    · rfl
    · exact (map_zero _).symm
  have e : (fun j => total γ (v j) k) = (fun j => nth (v j) (p.rows + k)) + ∑ t ∈ range p.rows, γ.pow (t + 1) k • fun j => nth (v j) t := by
    funext j; simp [total, Ext.read, mul_comm]
  rw [e, map_add, map_sum] at h0
  simpa [total, Ext.read, hn, mul_comm] using h0

theorem ncard_badDeal (hp : p.Ok) (M : Members p) (v : Party p → Rows p Fq) :
    (badDeal M v).ncard ≤ (min (p.T + p.f) p.N).choose (p.f + 2) * p.rows := by
  by_cases hM : #{i | (M i).isSome} ≤ p.T + p.f
  swap
  · have : badDeal M v = ∅ := by ext γ; simp [badDeal, hM]
    simp [this]
  set L : Finset (Party p) := {i | (M i).isSome} with hL
  let syn (J : Finset (Party p)) : Rows p Fq := fun t => syndrome J fun j => v j t
  choose T hT hm using exists_total_zero (p := p)
  have hsub : badDeal M v ⊆ ((L.powersetCard (p.f + 2)).biUnion fun J => T (syn J) : Finset (Ext Fq)) := by
    rintro γ ⟨-, J, hJ, hin, hno, σ, hσ⟩
    have hne : syn J ≠ 0 := fun h0 => hno fun t => (syndrome_eq_zero_iff hp hJ _).1 (congrFun h0 t)
    simp only [coe_biUnion, Set.mem_iUnion, mem_coe]
    refine ⟨J, mem_powersetCard.2 ⟨fun j hj => by simpa [hL] using (hin j hj).1, hJ⟩, ?_⟩
    exact hm _ hne γ (total_syndrome hp hJ v γ σ hσ)
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_biUnion_le_card_mul _ _ p.rows fun J _ => hT _).trans ?_
  · rw [card_powersetCard]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (le_min hM ((card_le_univ _).trans (by simp))))

/-- If every `f + 2` points of a set fit a polynomial of degree `f`, then all of them fit one. -/
theorem fits_of_subsets (hp : p.Ok) (J₀ : Finset (Party p)) (y : Party p → Fq)
    (h : ∀ J ⊆ J₀, #J = p.f + 2 → ∃ P : Fq[X], P.natDegree ≤ p.f ∧ ∀ j ∈ J, P.eval (point j) = y j) :
    ∃ P : Fq[X], P.natDegree ≤ p.f ∧ ∀ j ∈ J₀, P.eval (point j) = y j := by
  have low : ∀ B : Finset (Party p), #B ≤ p.f + 1 → (Lagrange.interpolate B point y).natDegree ≤ p.f := fun B hB => by
    have := Lagrange.degree_interpolate_lt y (s := B) (point_injective hp.1).injOn
    by_cases h0 : Lagrange.interpolate B point y = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).2 this; omega
  by_cases hc : #J₀ ≤ p.f + 1
  · exact ⟨_, low J₀ hc, fun j hj => Lagrange.eval_interpolate_at_node y (point_injective hp.1).injOn hj⟩
  obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq (s := J₀) (n := p.f + 1) (by omega)
  refine ⟨_, low B hcard.le, fun j hj => ?_⟩
  by_cases hjB : j ∈ B
  · exact Lagrange.eval_interpolate_at_node y (point_injective hp.1).injOn hjB
  obtain ⟨P, hP, hy⟩ := h (insert j B) (insert_subset hj hB) (by rw [card_insert_of_notMem hjB, hcard])
  have : P = Lagrange.interpolate B point y := Lagrange.eq_interpolate_of_eval_eq y (point_injective hp.1).injOn
    (degree_le_natDegree.trans_lt (by rw [hcard]; exact_mod_cast by omega)) fun i hi => hy i (mem_insert_of_mem hi)
  rw [← this]; exact hy j (mem_insert_self _ _)

/-- Interpolation through all points has degree at most `f` whenever some polynomial of that degree fits them. -/
theorem interpolate_meets (hN : p.N ≤ 128) (S : Finset (Party p)) (y : Party p → Fq)
    (h : ∃ P : Fq[X], P.natDegree ≤ p.f ∧ ∀ j ∈ S, P.eval (point j) = y j) :
    (Lagrange.interpolate S point y).natDegree ≤ p.f ∧ ∀ j ∈ S, (Lagrange.interpolate S point y).eval (point j) = y j := by
  have inj : Set.InjOn (point (p := p)) S := (point_injective hN).injOn
  refine ⟨?_, fun j hj => Lagrange.eval_interpolate_at_node y inj hj⟩
  obtain ⟨P, hP, hy⟩ := h
  by_cases hs : #S ≤ p.f + 1
  · have h2 : (Lagrange.interpolate S point y).degree < ((p.f + 1 : ℕ) : WithBot ℕ) :=
      (Lagrange.degree_interpolate_lt y inj).trans_le (by exact_mod_cast hs)
    by_cases h0 : Lagrange.interpolate S point y = 0
    · rw [h0]; simp
    · exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h0).2 h2)
  · have hd : P.degree < #S := lt_of_le_of_lt (degree_le_of_natDegree_le hP) (by exact_mod_cast (by omega : p.f < #S))
    rw [← Lagrange.eq_interpolate_of_eval_eq y inj hd hy]; exact hP
theorem dealSound : DealSound := by
  intro p hp
  refine ⟨ncard_badDeal hp, fun ω M h i k v hi hv hM hγ t => ?_⟩
  have e : rowPoly ω M h i t = Lagrange.interpolate (passing M k v) point fun j => v j t := by
    simp only [rowPoly, hi, hv]; rfl
  rw [e]
  refine interpolate_meets hp.1 _ _ ?_
  refine fits_of_subsets hp _ _ fun J hJ hc => ?_
  by_contra hno
  refine hγ ⟨hM, J, hc, fun j hj => ?_, fun hall => hno (hall t), k.sigma, fun j hj => ?_⟩
  · exact ⟨(mem_filter.1 (hJ hj)).2.2.1, (mem_filter.1 (hJ hj)).2.1⟩
  · exact (mem_filter.1 (hJ hj)).2.2.2
end Gyre.Engine
