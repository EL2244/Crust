import LowerBounds.Votes.Statement.Voters
import LowerBounds.Copies.Proof.RobustTwin
/-! Proofs on new voters: a count of faults, a split of entropy, interpolation, and twin runs. -/
noncomputable section
namespace LowerBounds.Votes.Voters
open Classical Finset Common LowerBounds.Entropy LowerBounds.Copies
open scoped ENNReal Polynomial

theorem keep_holds : ClaimKeep := by
  intro P _ c f₀ f h0 hf
  have hJ : Disjoint c.cheaters c.old := disjoint_left.2 fun x hx => (mem_sdiff.1 (c.cheaters_join hx)).2
  have halts : ∀ S ⊆ c.old, (Halts c.old S f₀ ↔ f₀ < #S) := fun S hS => by
    have := card_le_card hS
    rw [Halts, card_sdiff_of_subset hS]; omega
  constructor
  · rintro ⟨S, hS, h1, h2⟩
    rw [halts S hS] at h1
    have a : #(c.cheaters ∪ S ∩ c.new) ≤ #(c.faults S) :=
      card_le_card (union_subset_union_right (inter_subset_inter_right subset_union_right))
    rw [card_union_of_disjoint (hJ.mono_right (inter_subset_left.trans hS))] at a
    have b := card_sdiff_add_card_inter S c.new
    have d : #(S \ c.new) ≤ #(c.old \ c.new) := card_le_card (sdiff_subset_sdiff hS subset_rfl)
    omega
  · intro h
    have hU : c.faulty ∪ c.old \ c.new ⊆ c.old := union_subset c.faulty_old sdiff_subset
    rcases le_total (f₀ + 1) #(c.faulty ∪ c.old \ c.new) with h1 | h1
    · obtain ⟨S, hS, hc⟩ := exists_subset_card_eq h1
      refine ⟨S, hS.trans hU, (halts S (hS.trans hU)).2 (by omega), le_trans (card_le_card fun x hx => ?_) hf⟩
      have := @hS x
      simp only [Change.faults, mem_union, mem_inter, mem_sdiff, notMem_empty] at *
      tauto
    · obtain ⟨S, h2, hS, hc⟩ := exists_subsuperset_card_eq (n := f₀ + 1) hU h1 h0
      refine ⟨S, hS, (halts S hS).2 (by omega), ?_⟩
      rw [Change.faults, union_eq_right.2 (subset_union_left.trans h2)]
      have a := card_union_le c.cheaters (S ∩ c.new)
      have b := card_sdiff_add_card_inter S c.new
      have d : #(c.old \ c.new) ≤ #(S \ c.new) := card_le_card fun x hx =>
        mem_sdiff.2 ⟨h2 (mem_union_right _ hx), (mem_sdiff.1 hx).2⟩
      omega

section Late
variable {Ω C K Y G : Type} [Fintype Ω] [Fintype C] {w : Ω → ℝ} {w' : C → ℝ} (key : C → K)

theorem isProb_mul (hw : IsProb w) (hw' : IsProb w') : IsProb fun p : Ω × C => w p.1 * w' p.2 :=
  ⟨fun p => mul_nonneg (hw.nonneg _) (hw'.nonneg _), by
    rw [Fintype.sum_prod_type, ← sum_mul_sum, hw.sum_one, hw'.sum_one, mul_one]⟩

theorem pa_split (φ : Ω → K → Y) (g : C → G) (hg : Det key g) (p : Ω × C) :
    pa (fun p : Ω × C => w p.1 * w' p.2) (fun p => (φ p.1 (key p.2), g p.2)) p =
      pa w (fun ω => φ ω (key p.2)) p.1 * pa w' g p.2 := by
  simp only [pa, mass, sum_filter, Fintype.sum_prod_type, sum_mul_sum, Prod.mk.injEq]
  refine sum_congr rfl fun ω _ => sum_congr rfl fun c _ => ?_
  by_cases h : g c = g p.2
  · simp [h, hg _ _ h]
  · simp [h]

theorem H_split (hw : IsProb w) (hw' : IsProb w') (φ : Ω → K → Y) (g : C → G) (hg : Det key g) :
    H (fun p : Ω × C => w p.1 * w' p.2) (fun p => (φ p.1 (key p.2), g p.2)) =
      ∑ p : Ω × C, w p.1 * w' p.2 * -Real.log (pa w (fun ω => φ ω (key p.2)) p.1) +
        ∑ p : Ω × C, w p.1 * w' p.2 * -Real.log (pa w' g p.2) := by
  rw [H, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rcases (hw.nonneg p.1).eq_or_lt with h | h
  · simp [← h]
  rcases (hw'.nonneg p.2).eq_or_lt with h' | h'
  · simp [← h']
  rw [pa_split key φ g hg, Real.log_mul (pa_pos hw _ h).ne' (pa_pos hw' _ h').ne']
  ring

theorem Hc_split {S : Type} (hw : IsProb w) (hw' : IsProb w') (seed : Ω → S) (seen : Ω → K → Y) (g : C → G)
    (hg : Det key g) :
    Hc (fun p : Ω × C => w p.1 * w' p.2) (fun p => seed p.1) (fun p => (seen p.1 (key p.2), g p.2)) =
      ∑ p : Ω × C, w p.1 * w' p.2 * -Real.log (pa w (fun ω => (seed ω, seen ω (key p.2))) p.1) -
        ∑ p : Ω × C, w p.1 * w' p.2 * -Real.log (pa w (fun ω => seen ω (key p.2)) p.1) := by
  have a := H_split key hw hw' (fun ω k => (seed ω, seen ω k)) g hg
  rw [Hc, H_split key hw hw' seen g hg, H_congr (isProb_mul hw hw')
    (Y := fun p : Ω × C => ((seed p.1, seen p.1 (key p.2)), g p.2))
    (fun _ _ e => by simp only [Prod.mk.injEq] at e ⊢; tauto) (fun _ _ e => by simp only [Prod.mk.injEq] at e ⊢; tauto), a]
  ring
end Late

theorem late_holds : ClaimLate := by
  intro Ω C K Y Z S _ _ w w' key seed seen vote hw hw' known
  have hW := isProb_mul hw hw'
  refine le_antisymm (cond_mono hW (det_fst _ _)) ?_
  have a := Hc_split key hw hw' seed seen key (det_refl _)
  have b := Hc_split key hw hw' seed seen id fun _ _ e => congrArg key e
  rw [Hc_congr_right hW (Y' := fun p : Ω × C => (seen p.1 (key p.2), key p.2))
    (fun _ _ e => by simp only [known, Prod.mk.injEq] at e ⊢; tauto)
    (fun _ _ e => by simp only [known, Prod.mk.injEq] at e ⊢; tauto), a, ← b]
  refine cond_mono hW fun p p' e => ?_
  simp only [known, Prod.mk.injEq, id] at e ⊢
  simp [e.2, ← e.2 ▸ e.1]

section Points
variable {F P : Type} [Field F] {α : P → F}

theorem opens_of_le (hα : Function.Injective α) {D : ℕ} {Q : Finset P} (h : D ≤ #Q) : Opens α D Q :=
  fun g g' h1 h2 e => by
    have hD : (D : WithBot ℕ) ≤ #Q := by exact_mod_cast h
    rw [Polynomial.eq_of_degrees_lt_of_eval_index_eq Q hα.injOn (h1.trans_le hD) (h2.trans_le hD) e]

theorem not_opens (h0 : ∀ i, α i ≠ 0) {D : ℕ} {Q : Finset P} (h : #Q < D) : ¬ Opens α D Q := fun ho => by
  have := ho (Lagrange.nodal Q α) 0 (by rw [Lagrange.degree_nodal]; exact_mod_cast h) (by simp)
    fun i hi => by simp [Lagrange.eval_nodal_at_node hi]
  exact Lagrange.eval_nodal_not_at_node (fun i _ => (h0 i).symm) (by simpa using this)
end Points

theorem leavers_holds : ClaimLeavers := fun _ _ _ _ _ _ _ _ _ hα h0 ho hd hc =>
  opens_of_le hα (by rw [card_union_of_disjoint hd, hc]; exact not_lt.1 fun h => not_opens h0 h ho)

namespace Dealing
variable {Ω K G St In Out R M P Dec S : Type} [Ring R] [AddCommGroup M] [Module R M]
  (E : Dealing Ω K G St In Out R M P Dec S) (quiet : In) (n : ℕ)

omit [Ring R] [AddCommGroup M] [Module R M] in
theorem held_eq {W : Type} (π : Worlds (Lives G) W) (B : W → List (Option Out) → In) (U : Set (Lives G))
    (β : K → List (Option Out) → In) (b : Bool) (ω : Ω) (hb : .inr b ∈ U)
    (h : ∀ t j, π.world t j = π.world t (.inr b) ↔ j ∈ U) (hB : ∀ t, B (π.world t (.inr b)) = β (E.record ω)) :
    (E.net.run (π.alone E.net.who B quiet (.inr b)) n (E.first ω, [])).map
      (fun x => E.read (E.record ω) b (π.heard E.net.who (.inr b) x.2)) = E.held quiet n U β b ω := by
  have h0 : ∀ t j, (Prepared.sets U ∅).world t j = (Prepared.sets U ∅).world t (.inr b) ↔ j ∈ U := fun t j => by
    by_cases hj : j ∈ U <;> simp [Prepared.sets, hb, hj]
  have h1 : ∀ l : List Out, π.heard E.net.who (.inr b) l = (Prepared.sets U ∅).heard E.net.who (.inr b) l :=
    fun l => by simp only [Worlds.heard, h, h0]
  have h2 : π.alone E.net.who B quiet (.inr b) =
      (Prepared.sets U ∅).alone E.net.who (fun _ => β (E.record ω)) quiet (.inr b) := by
    funext l; simp only [Worlds.alone, h, h0, h1, hB]
  simp only [held, h1, h2]

theorem guess_eq {d d' : Dec} {k : P} {r x : M} (h : E.check d k = r + E.coin d • x) (h' : E.check d' k = r + E.coin d' • x)
    (hu : IsUnit (E.coin d - E.coin d')) : E.guess d d' k = x := by
  rw [guess, h, h', add_sub_add_left_eq_sub, ← sub_smul, smul_smul, Ring.inverse_mul_cancel _ hu, one_smul]

theorem twin {T : ℕ} {Q : Finset P} (hQ : Q ⊆ E.early) (hc : #Q = T) (U U' : Set (Lives G))
    (β β' : K → List (Option Out) → In) (φ : Ω → ℝ≥0∞) (hd : Disjoint U U') (hi : .inr false ∈ U) (hj : .inr true ∈ U')
    (h1 : E.Ends quiet n U β false T φ) (h2 : E.Ends quiet n U' β' true T φ) :
    mean E.start φ ^ 2 ≤ E.win n U U' β β' Q + E.clash quiet n U U' β β' := by
  have hj' : Sum.inr true ∉ U := fun h => Set.disjoint_left.1 hd h hj
  rw [win, clash, ← mean_add]
  refine (sq_mean_le _ φ).trans (mean_mono fun ω _ => ?_)
  refine (mul_le_mul' (h1 ω).1 (h2 ω).1).trans ?_
  set B := fun w : Option Bool => if w = some false then β (E.record ω) else β' (E.record ω) with hB
  let A : Set (Option Dec × Option Dec) := {r | ∃ d d', r.1 = some d ∧ r.2 = some d' ∧
    E.opens d Q (fun k => E.guess d d' k) = E.seed ω d ∧ E.opens d' Q (fun k => E.guess d d' k) = E.seed ω d'}
  have e := congrArg (PMF.map (Prod.map (fun v => E.read (E.record ω) false v.2) fun v => E.read (E.record ω) true v.2))
    (independent _ _ _ _ _ E.net (Prepared.sets U U') B quiet (E.first ω) n (.inr false) (.inr true)
      (by simp [Prepared.sets, hi, hj, hj']))
  rw [both_map, PMF.map_comp, PMF.map_comp, PMF.map_comp] at e
  have e1 := E.held_eq quiet n (Prepared.sets U U') B U β false ω hi (fun t x => by
    by_cases hx : x ∈ U <;> by_cases hx' : x ∈ U' <;> simp [Prepared.sets, hi, hx, hx']) fun t => by
    simp [hB, Prepared.sets, hi]
  have e2 := E.held_eq quiet n (Prepared.sets U U') B U' β' true ω hj (fun t x => by
    have : x ∈ U → x ∉ U' := fun h => Set.disjoint_left.1 hd h
    by_cases hx : x ∈ U <;> by_cases hx' : x ∈ U' <;> simp_all [Prepared.sets]) fun t => by
    simp [hB, Prepared.sets, hj, hj']
  have e3 := congrArg (fun p => p.toOuterMeasure A) (e.trans (congrArg₂ both e1 e2))
  simp only [PMF.toOuterMeasure_map_apply] at e3
  refine le_trans ?_ (add_le_add_left (le_of_eq e3.symm) _)
  rw [both, prob_bind, prob_bind, mul_comm, prob_eq (E.held quiet n U β false ω), ← mean_mul, ← mean_add]
  refine mean_mono fun a ha => ?_
  rcases a with _ | d
  · simp [ind]
  · rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    simp only [ind, Set.mem_ofPred_eq, Option.isSome_some, if_true, mul_one]
    rw [prob_eq, prob_eq, prob_eq, ← mean_add]
    refine mean_mono fun b hb => ?_
    rcases b with _ | d'
    · simp [ind]
    · by_cases hu : IsUnit (E.coin d - E.coin d')
      · have g : (fun k : Q => E.guess d d' k) = fun k : Q => E.pad ω k := funext fun k =>
          E.guess_eq (((h1 ω).2 d ha).1 k (hQ k.2)) (((h2 ω).2 d' hb).1 k (hQ k.2)) hu
        exact le_add_right (ind_mono fun _ => ⟨d, d', rfl, rfl, g ▸ ((h1 ω).2 d ha).2 Q hQ hc,
          g ▸ ((h2 ω).2 d' hb).2 Q hQ hc⟩)
      · exact le_add_left (ind_mono fun _ => ⟨d, d', rfl, hu⟩)
end Dealing

theorem restart_holds : ClaimRestart := by
  intro Ω K G St In Out R M P Dec S _ _ _ _ E β quiet n f T φ h
  refine ⟨fun D A A' Q hD hA hA' hd hQ hc => E.twin quiet n hQ hc _ _ _ _ φ hd rfl rfl (h D A false hD hA)
    (h ∅ A' true (by simp) hA'), fun hg x y hxy => ?_⟩
  have hyx : y ∈ (univ : Finset G).erase x := mem_erase.2 ⟨hxy.symm, mem_univ _⟩
  have cx : #((univ : Finset G).erase x) = Fintype.card G - 1 := by rw [card_erase_of_mem (mem_univ x), card_univ]
  obtain ⟨A, h1, h2, hA⟩ := exists_subsuperset_card_eq (s := {y}) (t := (univ : Finset G).erase x)
    (n := min f (Fintype.card G - 1)) (singleton_subset_iff.2 hyx)
    (by rw [card_singleton]; have : 1 ≤ Fintype.card G - 1 := cx ▸ card_pos.2 ⟨y, hyx⟩; omega) (by omega)
  refine ⟨A, (univ.erase x) \ A, h1 (mem_singleton_self y), fun h => (mem_sdiff.1 h).2 (h1 (mem_singleton_self y)),
    by omega, ?_, ?_⟩
  · rw [card_sdiff_of_subset h2, cx]; omega
  · refine Set.disjoint_left.2 ?_
    rintro (⟨z, _ | _⟩ | b) hp hp' <;> simp only [running, Set.mem_ofPred_eq] at hp hp'
    · exact hp'.2 (mem_sdiff.2 ⟨mem_erase.2 ⟨fun e => hp.1 (e ▸ mem_singleton_self x), mem_univ _⟩, hp.2⟩)
    · simp at hp'
    · simp_all

end LowerBounds.Votes.Voters
