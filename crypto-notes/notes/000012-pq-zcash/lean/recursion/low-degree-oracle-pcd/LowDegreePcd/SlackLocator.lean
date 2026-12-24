import LowDegreePcd.LinearCodeOracles
import LowDegreePcd.LocatorProperty
/-! Polynomial oracles with slack have a locator. -/
namespace LowDegreeOracle
open Finset Classical Module MvPolynomial
noncomputable section
variable {F σ W : Type*} [Field F] [Fintype W]

/-- calls in Q, and calls that the other points of Q determine on V1 -/
def locR (V1 : Submodule F (MvPolynomial σ F)) (cube : W → σ → F) (Q : Finset (σ → F)) : Finset W :=
  univ.filter fun w => cube w ∈ Q ∨ pev V1 (cube w) ∈
    Submodule.span F (↑((Q.filter fun z => ∀ x, cube x ≠ z).image (pev V1)) : Set (Dual F V1))

variable (V1 : Submodule F (MvPolynomial σ F)) {cube : W → σ → F}
theorem locR_mono {Q Q'} (h : Q ⊆ Q') : locR V1 cube Q ⊆ locR V1 cube Q' := fun _ a =>
  mem_filter.2 ⟨mem_univ _, (mem_filter.1 a).2.imp (fun b => h b) fun b =>
    Submodule.span_mono (coe_subset.2 (image_subset_image (filter_subset_filter _ h))) b⟩
theorem locR_cube (hc : Function.Injective cube) (Q w) :
    locR V1 cube (insert (cube w) Q) = insert w (locR V1 cube Q) := by
  ext x
  simp only [locR, mem_filter, mem_univ, true_and, mem_insert, hc.eq_iff, or_assoc]
  rw [filter_insert, if_neg fun h => h w rfl]
variable [FiniteDimensional F V1]
theorem locR_card (hc : Function.Injective cube) {k : ℕ} (h : Sys F (fun w => pev V1 (cube w)) k) (Q)
    (hk : Q.card + 1 ≤ k) : (locR V1 cube Q).card ≤ Q.card := by
  have a := D_card h _ _ ((finrank_span_finset_le_card
    ((Q.filter fun z => ∀ x, cube x ≠ z).image (pev V1))).trans card_image_le)
    ((Nat.succ_le_succ (card_filter_le _ _)).trans hk)
  have b : (univ.filter fun w => cube w ∈ Q).card ≤ (Q.filter fun z => ¬ ∀ x, cube x ≠ z).card :=
    card_le_card_of_injOn cube (fun w hw => by simpa using hw) hc.injOn
  have c := card_filter_add_card_filter_not (s := Q) fun z => ∀ x, cube x ≠ z
  rw [locR, filter_or]
  refine (card_union_le _ _).trans (le_trans (add_le_add b (le_trans (le_of_eq ?_) a)) (by omega))
  congr
/-- outside R some q of V1 is 1 at w and 0 on the other points of Q -/
theorem locR_kill {Q w} (h : w ∉ locR V1 cube Q) : cube w ∉ Q ∧
    ∃ q ∈ V1, eval (cube w) q = 1 ∧ ∀ z ∈ Q, (∀ x, cube x ≠ z) → eval z q = 0 := by
  simp only [locR, mem_filter, mem_univ, true_and, not_or] at h
  refine ⟨h.1, ?_⟩
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h.2 inferInstance
  obtain ⟨q, rfl⟩ := (evalEquiv F V1).surjective φ
  have h1' : eval (cube w) q.1 ≠ 0 := by simpa using h1
  refine ⟨((eval (cube w) q.1)⁻¹ • q).1, Subtype.prop _, by simp [smul_eval, h1'], fun z hz hx => ?_⟩
  have := Submodule.mem_map_of_mem (f := evalEquiv F V1 q) (Submodule.subset_span (R := F)
    (mem_coe.2 (mem_image_of_mem (pev V1) ((mem_filter (p := fun z => ∀ x, cube x ≠ z)).2 ⟨hz, hx⟩))))
  rw [h2] at this
  have z0 : eval z q.1 = 0 := by simpa using (Submodule.mem_bot F).1 this
  simp [smul_eval, z0]

/-- the general construction: q q' ind_w ∈ V -/
def polyLoc (V V1 V2 : Submodule F (MvPolynomial σ F)) [FiniteDimensional F V1] [FiniteDimensional F V2]
    (cube : W → σ → F) (ind : W → MvPolynomial σ F)
    (hi : ∀ w w', eval (cube w') (ind w) = if w' = w then 1 else 0)
    (hV : ∀ q ∈ V1, ∀ q' ∈ V2, ∀ w, q * q' * ind w ∈ V) (B B' : ℕ)
    (h1 : Sys F (fun w => pev V1 (cube w)) (B + 1)) (h2 : Sys F (fun w => pev V2 (cube w)) (B' + 1)) :
    Locator F (Dual F V) W (σ → F) :=
  have hc : Function.Injective cube := fun w w' e => by
    by_contra n
    have := hi w' w
    rw [e, hi, if_pos rfl, if_neg n] at this
    exact one_ne_zero this
  { ev := pev V
    cube := cube
    R := locR V1 cube
    R' := locR V2 cube
    B := B
    B' := B'
    R_mono := fun _ _ => locR_mono V1
    R'_mono := fun _ _ => locR_mono V2
    R_card := fun Q h => locR_card V1 hc h1 Q (by omega)
    R'_card := fun Q h => locR_card V2 hc h2 Q (by omega)
    R_cube := fun Q w => by convert locR_cube V1 hc Q w
    free := fun Q J w a b m => by
      obtain ⟨a0, q, hq, q1, q0⟩ := locR_kill V1 a
      obtain ⟨b0, q', hq', q1', q0'⟩ := locR_kill V2 b
      let p : V := ⟨_, hV q hq q' hq' w⟩
      have c0 : ∀ x, x ≠ w → pev V (cube x) p = 0 := fun x hx => by simp [p, hi, hx]
      have k : ∀ (S : Finset (σ → F)), cube w ∉ S → (∀ z ∈ S, (∀ x, cube x ≠ z) → pev V z p = 0) →
          spanPts F (pev V) S ≤ LinearMap.ker (Dual.eval F V p) := fun S n h => by
        refine Submodule.span_le.2 ?_
        intro φ hφ
        obtain ⟨z, hz, rfl⟩ : ∃ z ∈ S, pev V z = φ := by simpa using hφ
        show pev V z p = 0
        by_cases c : ∀ x, cube x ≠ z
        · exact h z hz c
        · push Not at c
          obtain ⟨x, rfl⟩ := c
          exact c0 x fun e => n (e ▸ hz)
      have : pev V (cube w) p = 0 := (sup_le (sup_le
        (k Q a0 fun z hz c => by simp [p, q0 z hz c]) (k J b0 fun z hz c => by simp [p, q0' z hz c]))
        (Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact c0 x hx)) :
          _ ≤ LinearMap.ker (Dual.eval F V p)) m
      simp [p, q1, q1', hi] at this }

variable [Fintype σ] (bits : W → σ → Bool) (hb : Function.Injective bits)
theorem mem_indiv {τ : Type*} {p : MvPolynomial τ F} {d : ℕ} :
    p ∈ restrictDegree τ F d ↔ ∀ i, degreeOf i p ≤ d := by
  rw [mem_restrictDegree]
  exact ⟨fun h i => degreeOf_le_iff.2 fun s hs => h s hs i, fun h s hs i => degreeOf_le_iff.1 (h i) s hs⟩

/-- individual degree d ≥ 3, any B, B' -/
def locIndiv {d : ℕ} (hd : 3 ≤ d) (B B' : ℕ) : Locator F (Dual F (restrictDegree σ F d)) W (σ → F) :=
  polyLoc _ (restrictDegree σ F 1) (restrictDegree σ F 1) (fun w => pt F (bits w)) (fun w => eqp F (bits w))
    (fun w w' => by simp [eval_eqp, hb.eq_iff])
    (fun q hq q' hq' w => mem_indiv.2 fun i => by
      have a := mem_indiv.1 hq i
      have b := mem_indiv.1 hq' i
      have c := mem_indiv.1 (eqp_mem (F := F) (bits w) le_rfl) i
      have e := degreeOf_mul_le i q q'
      exact (degreeOf_mul_le _ _ _).trans (by omega))
    B B' ((sys_indiv le_rfl _).comp bits hb) ((sys_indiv le_rfl _).comp bits hb)

/-- total degree D ≥ m + δ + δ'; B = 2^(δ+1) − 2, B' = 2^(δ'+1) − 2 -/
def locTotal {D dl dl' : ℕ} (hD : Fintype.card σ + dl + dl' ≤ D) :
    Locator F (Dual F (restrictTotalDegree σ F D)) W (σ → F) :=
  polyLoc _ (restrictTotalDegree σ F dl) (restrictTotalDegree σ F dl') (fun w => pt F (bits w))
    (fun w => eqp F (bits w)) (fun w w' => by simp [eval_eqp, hb.eq_iff])
    (fun q hq q' hq' w => by
      rw [mem_restrictTotalDegree] at hq hq' ⊢
      have c := td_eqp (F := F) (bits w)
      have e := totalDegree_mul q q'
      exact (totalDegree_mul _ _).trans (by omega))
    (2 ^ (dl + 1) - 2) (2 ^ (dl' + 1) - 2)
    (((sys_total dl).comp bits hb).mono (by have : 0 < 2 ^ dl := by positivity
                                            rw [pow_succ]; omega))
    (((sys_total dl').comp bits hb).mono (by have : 0 < 2 ^ dl' := by positivity
                                             rw [pow_succ]; omega))

/-- multilinear polynomials in block c -/
def blk (F σ : Type*) [Field F] (c : Fin 3) : Submodule F (MvPolynomial (Fin 3 × σ) F) :=
  (restrictDegree σ F 1).map (rename (Prod.mk c)).toLinearMap
instance (c : Fin 3) : FiniteDimensional F (blk F σ c) := by unfold blk; infer_instance
omit [Fintype σ] in
theorem blk_deg {c : Fin 3} {p} (h : p ∈ blk F σ c) (i : Fin 3 × σ) :
    degreeOf i p ≤ if i.1 = c then 1 else 0 := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨b, i⟩ := i
  show degreeOf (b, i) (rename (Prod.mk c) q) ≤ _
  split_ifs with e
  · obtain rfl : b = c := e
    rw [degreeOf_rename_of_injective (Prod.mk_right_injective b)]; exact mem_indiv.1 hq i
  · refine degreeOf_le_iff.2 fun s hs => ?_
    obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.1 hs)
    rw [Finsupp.mapDomain_notin_range]
    rintro ⟨x, hx⟩; exact e (congrArg Prod.fst hx).symm
theorem blk_eqp (c : Fin 3) (w w' : σ → Bool) :
    eval (fun i : Fin 3 × σ => pt F w' i.2) (rename (Prod.mk c) (eqp F w)) = if w' = w then 1 else 0 := by
  rw [eval_rename]; exact eval_eqp w w'
theorem blk_mem (c : Fin 3) (w : σ → Bool) : rename (Prod.mk c) (eqp F w) ∈ blk F σ c :=
  ⟨_, eqp_mem w le_rfl, rfl⟩
theorem blk_sys (c : Fin 3) (k : ℕ) :
    Sys F (fun w : σ → Bool => pev (blk F σ c) fun i : Fin 3 × σ => pt F w i.2) k :=
  sys_of_delta _ (fun w => ⟨⟨_, blk_mem c w⟩, by simp [blk_eqp], fun w' hw => by simp [blk_eqp, hw]⟩) k

/-- every d ≥ 1 with H(w) = f(w, w, w) -/
def locTriple {d : ℕ} (hd : 1 ≤ d) (B B' : ℕ) :
    Locator F (Dual F (restrictDegree (Fin 3 × σ) F d)) W (Fin 3 × σ → F) :=
  polyLoc _ (blk F σ 0) (blk F σ 1) (fun w i => pt F (bits w) i.2)
    (fun w => rename (Prod.mk 2) (eqp F (bits w))) (fun w w' => by simp [blk_eqp, hb.eq_iff])
    (fun q hq q' hq' w => mem_indiv.2 fun i => by
      have a := blk_deg hq i
      have b := blk_deg hq' i
      have c := blk_deg (blk_mem (F := F) 2 (bits w)) i
      have e := degreeOf_mul_le i q q'
      refine (degreeOf_mul_le _ _ _).trans ?_
      split_ifs at a b c <;> omega)
    B B' ((blk_sys 0 _).comp bits hb) ((blk_sys 1 _).comp bits hb)
end
end LowDegreeOracle
#print axioms LowDegreeOracle.polyLoc
#print axioms LowDegreeOracle.locIndiv
#print axioms LowDegreeOracle.locTotal
#print axioms LowDegreeOracle.locTriple
