import LowerBounds.Seeds.Statement.Short
/-! # Proofs of the four short bounds -/
noncomputable section
namespace LowerBounds.Seeds
open Finset Module
open scoped Classical

/-! ## Low degree -/
section
variable {F : Type} [Field F] {L D : ℕ}

/-- A monomial of degree at most `D` is a multiset of `D` letters, each a variable or the blank letter. -/
def monVal (m : Sym (Option (Fin L)) D) (s : Fin L → F) : F :=
  ((m : Multiset (Option (Fin L))).map fun o => o.elim 1 s).prod

theorem mon_exists (a : Fin L → ℕ) (ha : ∑ i, a i ≤ D) :
    ∃ m : Sym (Option (Fin L)) D, ∀ s : Fin L → F, monVal m s = ∏ i, s i ^ a i := by
  let t : Multiset (Option (Fin L)) :=
    (∑ i, Multiset.replicate (a i) (some i)) + Multiset.replicate (D - ∑ i, a i) none
  have ht : Multiset.card t = D := by
    simp only [t, Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]; omega
  refine ⟨⟨t, ht⟩, fun s => ?_⟩
  simp only [monVal, Sym.coe_mk, t, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, Option.elim_none, one_pow, mul_one]
  induction (univ : Finset (Fin L)) using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    rw [sum_insert hj, Multiset.map_add, Multiset.prod_add, ih, prod_insert hj]
    simp [Multiset.map_replicate, Multiset.prod_replicate]

/-- The functions of degree at most `D`. -/
def lowSpace (F : Type) [Field F] (L D : ℕ) : Submodule F ((Fin L → F) → F) :=
  Submodule.span F (Set.range (monVal (F := F) (L := L) (D := D)))

theorem mem_lowSpace (p : MvPolynomial (Fin L) F) (hp : p.totalDegree ≤ D) :
    (fun s => MvPolynomial.eval s p) ∈ lowSpace F L D := by
  have : (fun s => MvPolynomial.eval s p) = ∑ a ∈ p.support, p.coeff a • fun s : Fin L → F => ∏ i, s i ^ a i := by
    funext s; simp [MvPolynomial.eval_eq']
  rw [this]
  refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨m, hm⟩ := mon_exists (F := F) (D := D) a (by
    have := (MvPolynomial.le_totalDegree ha).trans hp
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this)
  exact ⟨m, funext hm⟩

theorem lowDegree_holds : ClaimLowDegree := by
  intro F _ L D rel hD m
  have : FiniteDimensional F (lowSpace F L D) := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have hle : ∀ v, Submodule.span F (released rel v) ≤ lowSpace F L D := fun v =>
    Submodule.span_le.2 fun g ⟨u, _, p, hp, hg⟩ => hg ▸ mem_lowSpace p (hD u p hp)
  have hfin : ∀ v, FiniteDimensional F (Submodule.span F (released rel v)) := fun v =>
    Submodule.finiteDimensional_of_le (hle v)
  have hmono : ∀ v, Submodule.span F (released rel v) ≤ Submodule.span F (released rel (v + 1)) := fun v =>
    Submodule.span_mono fun g ⟨u, hu, h⟩ => ⟨u, by omega, h⟩
  have key : ((range m).filter fun v => ¬ Old rel v).card ≤ finrank F (Submodule.span F (released rel m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [range_add_one, filter_insert]
      by_cases h : Old rel m
      · rw [if_neg (not_not.2 h)]; exact ih.trans (Submodule.finrank_mono (hmono m))
      · rw [if_pos h]
        have hlt : Submodule.span F (released rel m) < Submodule.span F (released rel (m + 1)) :=
          lt_of_le_of_ne (hmono m) fun he => h fun p hp => he ▸ Submodule.subset_span ⟨m, by omega, p, hp, rfl⟩
        have := Submodule.finrank_lt_finrank_of_lt hlt
        rw [card_insert_of_notMem (by simp)]
        omega
  refine key.trans ((Submodule.finrank_mono (hle m)).trans ((finrank_range_le_card _).trans (le_of_eq ?_)))
  rw [Sym.card_sym_eq_choose]; simp
end

/-! ## Pins -/
theorem pins_holds : ClaimPins := by
  intro N q f World Pub Share Val X hf hq hC hU w w' A hA hp hs
  obtain ⟨S, hAS, -, hS⟩ := exists_subsuperset_card_eq (subset_univ A) (n := q) (by omega) (by simpa using hq)
  refine (hU w S (S \ A) (X.share w') _ hS (by rw [card_sdiff_of_subset hAS]; omega) (fun i hi => ?_)
    (hp ▸ hC w' S hS)).symm
  exact (hs i (by simp only [mem_sdiff, not_and, not_not] at hi; exact hi.2 hi.1)).symm

/-! ## A late vote -/

/-- Vectors that lie in `P + V` are spanned modulo `P` by at most `dim V` of them. -/
theorem few_span {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] (P V : Submodule K E)
    (s : Set E) (hs : ∀ p ∈ s, p ∈ P ⊔ V) :
    ∃ t : Finset E, ↑t ⊆ s ∧ t.card ≤ finrank K V ∧ Submodule.span K s ≤ P ⊔ Submodule.span K t := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (P.mkQ '' s)
  have hfin : b.Finite := hli.setFinite
  choose! g hg hg' using fun y (hy : y ∈ b) => hb hy
  have hV : Submodule.span K b ≤ V.map P.mkQ := by
    rw [hspan, Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 (hs p hp)
    exact ⟨c, hc, by simp [(Submodule.Quotient.mk_eq_zero P).2 ha]⟩
  refine ⟨hfin.toFinset.image g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact hg y (hfin.mem_toFinset.1 hy)
  · have := hfin.fintype
    calc _ ≤ hfin.toFinset.card := card_image_le
      _ = finrank K (Submodule.span K b) := by rw [finrank_span_set_eq_card hli]; simp
      _ ≤ finrank K (V.map P.mkQ) := Submodule.finrank_mono hV
      _ ≤ finrank K V := Submodule.finrank_map_le _ _
  · have h1 : (Submodule.span K s).map P.mkQ ≤ (Submodule.span K (↑(hfin.toFinset.image g) : Set E)).map P.mkQ := by
      rw [Submodule.map_span, ← hspan, Submodule.map_span]
      exact Submodule.span_mono fun y hy => ⟨g y, by simpa using ⟨y, hy, rfl⟩, hg' y hy⟩
    rwa [Submodule.map_le_iff_le_comap, Submodule.comap_map_mkQ] at h1

theorem makers_holds : ClaimMakers := by
  intro N q f K W _ _ _ _ X j pins hf hq hH hO M hj hMf hP
  have hM : M ⊆ univ.erase j := fun i hi => mem_erase.2 ⟨fun e => hj (e ▸ hi), mem_univ _⟩
  have hN : (univ.erase j).card = N - 1 := by simp
  obtain ⟨C, hMC, hCj, hC⟩ := exists_subsuperset_card_eq hM (n := f) hMf (by omega)
  obtain ⟨T, hCT, hTj, hT⟩ := exists_subsuperset_card_eq hCj (n := q - 1) (by omega) (by omega)
  obtain ⟨a, ha, b, hb, c, -, hσ, hs⟩ := hO T (fun h => by simpa using hTj h) hT
  refine hH C (T \ C) hC.le (by rw [card_sdiff_of_subset hCT]; omega) ?_
  have hc : c ∈ X.pub ⊔ Submodule.span K pins := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := X.pub ⊔ Submodule.span K pins),
      Submodule.mem_dualAnnihilator]
    intro d hd
    rw [Submodule.mem_dualCoannihilator] at hd
    exact hs d (fun p hp => hd p (Submodule.mem_sup_left hp))
      fun p hp => hd p (Submodule.mem_sup_right (Submodule.subset_span hp))
  have hc' : c ∈ X.pub ⊔ ⨆ i ∈ C, X.known i :=
    (sup_le le_sup_left (Submodule.span_le.2 fun p hp =>
      sup_le_sup_left (iSup₂_le fun i hi => le_iSup₂_of_le (f := fun i (_ : i ∈ C) => X.known i) i (hMC hi) le_rfl) _
        (hP p hp))) hc
  have hb' : b ∈ (X.pub ⊔ ⨆ i ∈ C, X.known i) ⊔ ⨆ i ∈ T \ C, X.vote i := by
    refine (iSup₂_le fun i hi => ?_ : (⨆ i ∈ T, X.vote i) ≤ _) hb
    by_cases h : i ∈ C
    · exact le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le i h (X.vote_le i)))
    · exact le_sup_of_le_right (le_iSup₂_of_le i (mem_sdiff.2 ⟨hi, h⟩) le_rfl)
  rw [hσ]
  exact add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left ha)) hb') (Submodule.mem_sup_left hc')

theorem lateVote_holds : ClaimLateVote := by
  intro N q f K W _ _ _ _ X j pins hf hq hH hP hO
  by_contra hlt
  obtain ⟨t, hts, htc, hspan⟩ := few_span X.pub (X.vote j) pins fun p hp => (hP p hp).1
  have : Nonempty (Fin N) := ⟨j⟩
  choose! mk hmk hmk' using fun p (hp : p ∈ pins) => (hP p hp).2
  refine makers_holds N q f K W X j pins hf hq hH hO (t.image mk) (fun h => ?_) (card_image_le.trans (by omega))
    fun p hp => hspan.trans (sup_le_sup_left (Submodule.span_le.2 fun p hp => ?_) _) (Submodule.subset_span hp)
  · obtain ⟨p, hp, e⟩ := mem_image.1 h
    exact hmk p (hts hp) e
  · exact (le_iSup₂_of_le (f := fun i (_ : i ∈ t.image mk) => X.known i) (mk p) (mem_image_of_mem _ hp) le_rfl)
      (hmk' p (hts hp))

/-! ## Release -/
theorem release_holds : ClaimRelease := by
  have main : ∀ (N q : ℕ) (World Pub Sec Fld Val : Type) (C U R : Finset (Fin N))
      (X : Opening N q World Pub Sec Fld Val C U),
      Disjoint C U → Disjoint (C ∪ U) R → C.card + U.card + R.card = q → X.From R := by
    intro N q World Pub Sec Fld Val C U R X d1 d2 h w x hx
    refine X.opens w _ _ (by rw [card_union_of_disjoint d2, card_union_of_disjoint d1, h]) fun i hi => ?_
    split_ifs with a b
    exacts [(X.owns w i).symm, (X.lates w i b).symm, hx i (by simpa [a, b] using hi)]
  exact ⟨main, fun f World Pub Sec Fld Val C U X d hC hU r hr =>
    main _ _ _ _ _ _ _ C U {r} X d (disjoint_singleton_right.2 hr) (by rw [hC, hU, card_singleton]; omega)⟩

theorem alone_holds : ClaimAlone := by
  intro N q World Pub Share Val X check h1 hq htrue hpass hmove w i a ha
  obtain ⟨S, hi, -, hS⟩ := exists_subsuperset_card_eq (subset_univ {i}) (n := q) (by simpa using h1) (by simpa using hq)
  have pass (b) (hb : check (X.pub w) i b) := hpass w S (Function.update (X.share w) i b) hS fun j _ => by
    by_cases e : j = i
    · subst e; simpa using hb
    · simpa [e] using htrue w j
  exact hmove _ S _ i a _ _ hS (hi (mem_singleton_self i)) (pass a ha) (pass _ (htrue w i))

end LowerBounds.Seeds
