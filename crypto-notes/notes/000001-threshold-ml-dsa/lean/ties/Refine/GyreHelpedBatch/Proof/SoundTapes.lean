import GyreHelped.Engine.Proof.Outputs
import GyreHelped.Engine.Proof.Luck.MassShape
import GyreHelped.Engine.Proof.Key.Form
import GyreHelped.Engine.Proof.Check.Sound
import GyreHelped.Engine.Proof.Check.Natural
import GyreHelped.Engine.Proof.Check.Combination
/-! # A passed batch on tapes

If each honest helper accepts each list of one view on its own tapes, one of them passes and no coin is bad, then the plan on the
polynomials through the honest points passes, its random sharings have low degree, and the lanes of its result are those of the run in the clear. -/
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Refine.GyreHelpedBatch
open Classical Finset Function Common Polynomial _root_.GyreHelped.Engine

variable {p : Setup} {α αP αL : Type}
/-- The polynomials through the honest points of a tape. -/
def polys {ι : Type} (τ : Fin p.M → ι → Fq) : ι → Fq[X] := fun i => honestPoly fun a => τ a i
theorem polys_eval (hp : p.Ok) {ι : Type} (τ : Fin p.M → ι → Fq) {a : Fin p.M} (ha : a ∉ p.Ch) : evalAt (helperPt a) ∘ polys τ = τ a :=
  funext fun _ => honestPoly_eval hp _ ha
theorem polys_high (hp : p.Ok) {ι : Type} (τ : Fin p.M → ι → Fq) : highCoeffs (#p.honest) ∘ polys τ = 0 :=
  funext fun _ => highCoeffs_eq_zero_of (honestPoly_natDegree_lt hp _)
theorem lanes_high (hp : p.Ok) : highCoeffs (#p.honest) ∘ₗ lanePoly p.κ = 0 := LinearMap.ext fun w => highCoeffs_eq_zero_of
  ((lanePoly_natDegree_le w).trans_lt (by have := hp.D₀_lt_honest; unfold Geometry.D₀ at this; omega))
/-- A batch at each helper, on polynomials and in the clear: its counts, tapes and circuits, and the maps between results. -/
structure Three (p : Setup) (α αP αL : Type) where
  (n nC : ℕ) (τ τ' : Fin p.M → ℕ → Fq) (c : Fin p.M → Circ p.κ Fq α) (cP : Circ p.κ Fq[X] αP) (cL : Circ p.κ (Fin p.κ → Fq) αL)
  (atPoint : Fin p.M → αP → α) (atLanes : αP → αL)
variable (T : Three p α αP αL)
/-- The circuits are one circuit on polynomials of degree below the count of honest helpers. -/
structure Three.One : Prop where
  point : ∀ a ∉ p.Ch, T.cP.map (evalAt (helperPt a)) (T.atPoint a) = T.c a
  lanes : T.cP.map (toLanes p.κ) T.atLanes = T.cL
  low : ∃ (β β₀ : Type) (c₀ : Circ p.κ PUnit.{1} β₀) (u : αP → β) (u₀ : β₀ → β),
    T.cP.map (highCoeffs (#p.honest)) u = c₀.map (0 : PUnit.{1} →ₗ[Fq] (ℕ → Fq)) u₀
abbrev Three.onPolys := batch p.toGeometry (lanePoly p.κ) T.n T.nC (polys T.τ) (polys T.τ') T.cP
abbrev Three.onLanes := batch p.toGeometry LinearMap.id T.n T.nC (toLanes p.κ ∘ polys T.τ) (toLanes p.κ ∘ polys T.τ') T.cL
abbrev Three.onPoint (a : Fin p.M) := batch p.toGeometry (pubAt a) T.n T.nC (T.τ a) (T.τ' a) (T.c a)

variable {T}
theorem Three.One.point_run (h : T.One) (hp : p.Ok) {a : Fin p.M} (ha : a ∉ p.Ch) (V : List (Input p.κ)) :
    (T.onPoint a).run V = (T.onPolys.run V).map (evalAt (helperPt a)) (T.atPoint a) := by
  rw [← Plan.run_map, Check.natural, evalAt_comp_lanePoly_helper, polys_eval hp _ ha, polys_eval hp _ ha, h.point a ha]
theorem Three.One.lanes_run (h : T.One) (hp : p.Ok) (V : List (Input p.κ)) :
    T.onLanes.run V = (T.onPolys.run V).map (toLanes p.κ) T.atLanes := by
  rw [← Plan.run_map, Check.natural, toLanes_comp_lanePoly (by have := hp.1.small; omega), h.lanes]
theorem Three.One.list_low (h : T.One) (hp : p.Ok) {V : List (Input p.κ)} {v k} (hv : T.onPolys.run V = .list v k) :
    ∀ e ∈ v, e.1.natDegree < #p.honest := by
  obtain ⟨β, β₀, c₀, u, u₀, e⟩ := h.low
  have e1 := Check.natural p.toGeometry (lanePoly p.κ) (highCoeffs (#p.honest)) u T.n T.nC (polys T.τ) (polys T.τ') T.cP
  rw [lanes_high hp, polys_high hp, polys_high hp, e] at e1
  have e2 := Check.natural p.toGeometry 0 (0 : PUnit.{1} →ₗ[Fq] (ℕ → Fq)) u₀ T.n T.nC 0 0 c₀
  have e3 := congrArg (fun c => Plan.run c V) (e1.trans e2.symm)
  simp only [Plan.run_map, hv] at e3
  obtain ⟨v₀, k₀, -, hv₀, -⟩ := Plan.map_eq_list e3.symm
  intro e he
  obtain ⟨x, -, hx⟩ := List.mem_map.1 (hv₀ ▸ List.mem_map_of_mem (f := Prod.map (highCoeffs (#p.honest)) id) he)
  exact natDegree_lt_of_highCoeffs (lt_of_le_of_lt (Nat.zero_le _) hp.D₀_lt_honest) (congrArg Prod.fst hx).symm

/-- The coins of the degree test that let a sharing of high degree pass. -/
@[irreducible] def highBad {κ : ℕ} {α : Type} (P : Plan κ Fq[X] α) (n D : ℕ) (σ : ℕ → Fq[X]) (V : List (Input κ)) : Finset (Ext Fq) :=
  if ∃ u < n, ¬ (σ u).natDegree ≤ D then
    univ.filter fun δ => (∃ k, P.run V = .coin .degree k) ∧
      ∃ v k, P.run (V ++ [.coin δ]) = .list v k ∧ ∀ i < 16, (v.getD (48 + i) (0, 0)).1.natDegree ≤ D
  else ∅
theorem mem_highBad {κ : ℕ} {α : Type} {P : Plan κ Fq[X] α} {n D u : ℕ} {σ : ℕ → Fq[X]} {V : List (Input κ)} {δ v k} (hu : u < n)
    (h : ¬ (σ u).natDegree ≤ D) (hc : ∃ k, P.run V = .coin .degree k) (hl : P.run (V ++ [.coin δ]) = .list v k)
    (hv : ∀ i < 16, (v.getD (48 + i) (0, 0)).1.natDegree ≤ D) : δ ∈ highBad P n D σ V := by
  have h' : ∃ u < n, ¬ (σ u).natDegree ≤ D := ⟨u, hu, h⟩
  unfold highBad
  simp only [if_pos h', mem_filter, mem_univ, true_and]
  exact ⟨hc, v, k, hl, hv⟩
def Three.bad (T : Three p α αP αL) (V : List (Input p.κ)) : Finset (Ext Fq) :=
  soundBad p.toGeometry T.n T.nC (toLanes p.κ ∘ polys T.τ) (toLanes p.κ ∘ polys T.τ') T.cL V ∪ highBad T.onPolys T.n p.D₀ (polys T.τ) V

theorem budget_le {S α : Type} [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n nC : ℕ)
    (σ σ' : ℕ → S) (c : Circ g.κ S α) (V : List (Input g.κ)) : ((batch g pub n nC σ σ' c).run V).budget (showCount V) ≤ 2 ^ 24 := by
  cases h : (batch g pub n nC σ σ' c).run V with
  | coin tg k =>
    rcases tg with (_ | j) | _ | _
    · obtain ⟨-, V₀, v, ps, j, K, -, -, -, -, ⟨e, -, rfl, hs⟩ | ⟨e, -⟩⟩ := Luck.batch_coinAt g pub n σ σ' nC c h
      · have := hs (Tag.coin.inj e).symm
        have e' : showCount (V₀ ++ [.echoed, .listed ps]) = showCount V₀ := by simp [showCount]
        show showCount _ ≤ _
        omega
      · cases e
    all_goals simp [Plan.budget]
  | _ => simp [Plan.budget]

theorem highBad_card {α : Type} (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq[X]) (n nC : ℕ) (σ σ' : ℕ → Fq[X]) (c : Circ g.κ Fq[X] α)
    (V : List (Input g.κ)) : #(highBad (batch g pub n nC σ σ' c) n g.D₀ σ V) ≤ 2 ^ 24 := by
  unfold highBad
  split_ifs with hm
  swap; · simp
  by_cases hc : ∃ k, (batch g pub n nC σ σ' c).run V = .coin .degree k
  swap; · rw [filter_false_of_mem fun _ _ h => hc h.1]; simp
  obtain ⟨k, hk⟩ := hc
  obtain ⟨hn, V₀, v, ps, j, K, -, hrun, hlen, -, ⟨e, -⟩ | ⟨-, ⟨ρ, rfl⟩, i, a, hK⟩⟩ := Luck.batch_coinAt _ _ _ _ _ _ _ hk
  · cases e
  have hK0 : (batch g pub n nC σ σ' c).run (V₀ ++ [.echoed] ++ [.listed ps] ++ [.coin ρ]) = K ρ := by
    rw [Luck.run_snoc, Luck.run_snoc, Luck.run_snoc]
    exact (congrArg (fun c => ((c.after .echoed).after (.listed ps)).after (.coin ρ)) hrun).trans (Luck.after_opening hlen ρ)
  have hVe : V₀ ++ [.echoed, .listed ps, .coin ρ, .echoed] = V₀ ++ [.echoed] ++ [.listed ps] ++ [.coin ρ] ++ [Input.echoed] := by simp
  rcases hK ρ with e | ⟨F, G, H, e⟩
  · rw [hVe, Luck.run_snoc, hK0, e] at hk; cases hk
  refine le_trans (card_le_card fun δ hδ => ?_) ((Key.combination_sub Check.combination (degreeLE Fq g.D₀) (Ext.read σ' i)
    σ _ (.inl (hm.imp fun u hu => ⟨hu.1, fun h => hu.2 (natDegree_le_iff_degree_le.2 (mem_degreeLE.1 h))⟩))).trans hn)
  simp only [mem_filter, mem_univ, true_and] at hδ ⊢
  obtain ⟨-, v', k', hl, hd⟩ := hδ
  rw [hVe, Luck.run_snoc, Luck.run_snoc, hK0, e] at hl
  obtain ⟨rfl, -⟩ := Plan.list.inj hl
  intro kk
  have := hd kk kk.2
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_append_right (by simp)] at this
  simp only [List.length_append, List.length_ofFn, List.getElem_ofFn] at this
  refine mem_degreeLE.2 (natDegree_le_iff_degree_le.1 ?_)
  have ek : (⟨48 + kk.val - (16 + 16 + 16), by omega⟩ : Fin 16) = kk := Fin.ext (by simp)
  rwa [ek] at this

theorem Three.bad_card (T : Three p α αP αL) (V : List (Input p.κ)) : #(T.bad V) ≤ 2 ^ 25 := by
  refine (card_union_le _ _).trans ?_
  have h1 := ((soundBad_spec Check.sound p.toGeometry T.n T.nC (toLanes p.κ ∘ polys T.τ) (toLanes p.κ ∘ polys T.τ') T.cL).1 V).trans
    (budget_le _ _ _ _ _ _ _ V)
  exact (Nat.add_le_add h1 (highBad_card p.toGeometry _ _ _ _ _ _ V)).trans (by norm_num)

/-- Each honest helper accepted each list of the view `W`. -/
def Three.Accepted (T : Three p α αP αL) (W : List (Input p.κ)) : Prop := ∀ a ∉ p.Ch, ∀ V ps, V ++ [.listed ps] <+: W →
  ∃ v k L, (T.onPoint a).run V = .list v k ∧ Opens a v L ∧ ps = polysOf p.M v.length L

/-- An accepted list holds the values of the plan on polynomials, of degree at most `D₀`. -/
theorem Three.Accepted.list_eq (one : T.One) (hp : p.Ok) {W V : List (Input p.κ)} {ps : List Fq[X]} (h : T.Accepted W) {j : Fin p.M}
    (hj : j ∉ p.Ch) (hV : V ++ [.listed ps] <+: W) : ∃ v k, T.onPolys.run V = .list v k ∧ ps.length = v.length ∧
      ∀ i < v.length, ps.getD i 0 = (v.getD i (0, 0)).1 ∧ (ps.getD i 0).natDegree ≤ p.D₀ := by
  obtain ⟨v, k, L, hl, hO, hps⟩ := h j hj V ps hV
  have hl' := hl
  rw [one.point_run hp hj] at hl'
  obtain ⟨vP, kP, hP, hv, -⟩ := Plan.map_eq_list hl'
  have hlen : v.length = vP.length := by rw [hv, List.length_map]
  refine ⟨vP, kP, hP, by rw [hps, ← hlen]; simp [polysOf], fun i hi => ?_⟩
  have hi' : i < v.length := by omega
  have hfit := hO.2.2 i hi'
  rw [Shape.batch_list_degree _ _ _ _ _ _ _ hl _ (by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _)] at hfit
  have hd : (ps.getD i 0).natDegree ≤ p.D₀ := by
    rw [hps, List.getD_eq_getElem _ _ (by simpa [polysOf] using hi')]
    simp only [polysOf, List.getElem_map, List.getElem_range]
    exact throughPts_natDegree_le hp.helperPt_injective (by have := hp.1.2.2.1; omega) hfit
  refine ⟨eq_of_honest hp (hd.trans_lt hp.D₀_lt_honest) (one.list_low hp hP _
    (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)) fun b hb => ?_, hd⟩
  obtain ⟨vb, kb, Lb, hlb, hOb, hpb⟩ := h b hb V ps hV
  rw [one.point_run hp hb, hP] at hlb
  obtain ⟨rfl, -⟩ := Plan.list.inj hlb
  rw [hpb, polysOf_eval hp.helperPt_injective Lb (by simpa using hi) b, hOb.2.1, List.getD_eq_getElem _ _ (by simpa using hi),
    List.getD_eq_getElem _ _ hi]
  simp

/-- **A passed batch is true.** -/
theorem Three.Accepted.true (one : T.One) (hp : p.Ok) {W : List (Input p.κ)} (h : T.Accepted W) {j : Fin p.M} (hj : j ∉ p.Ch) {o}
    (hpass : (T.onPoint j).run (W ++ [.echoed]) = .pass o) (hc : ∀ V r, V ++ [.coin r] <+: W ++ [.echoed] → r ∉ T.bad V) :
    ∃ a, T.onPolys.run W = .echo (.pass a) ∧ T.cL.run.2 = T.atLanes a ∧ ∀ u < T.n, (polys T.τ u).natDegree ≤ p.D₀ := by
  rw [one.point_run hp hj] at hpass
  obtain ⟨a, hP, -⟩ := Plan.map_eq_pass hpass
  obtain ⟨W', hW, hE⟩ := Shape.batch_pass_echo _ _ _ _ _ _ _ hP
  obtain rfl : W = W' := (List.append_inj' hW rfl).1
  have hL : T.onLanes.run (W ++ [.echoed]) = .pass (T.atLanes a) := by rw [one.lanes_run hp, hP]; rfl
  have hs := (soundBad_spec Check.sound p.toGeometry T.n T.nC (toLanes p.κ ∘ polys T.τ) (toLanes p.κ ∘ polys T.τ') T.cL).2 _ _ hL
    (fun V ps hV => by
      obtain ⟨v, k, hv, hlen, heq⟩ := h.list_eq one hp hj (prefix_dropLast hV (by simp))
      rw [one.lanes_run hp, hv]
      refine ⟨by simpa using hlen, fun i hi s => ?_⟩
      simp only [List.length_map] at hi
      rw [(heq i hi).1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, toLanes, List.getElem?_eq_getElem hi])
    fun V r hV hr => hc V r hV (mem_union_left _ hr)
  refine ⟨a, hE, hs.1.symm, fun u hu => ?_⟩
  by_contra hdeg
  obtain ⟨V, δ, ps, i, F, G, H, hV, hk, kl, hl⟩ := Shape.batch_pass_degree _ _ _ _ _ _ _ hP
  have hW' : W = V ++ [.coin δ] ++ [.listed ps] :=
    (List.append_inj' (show W ++ [.echoed] = (V ++ [.coin δ] ++ [.listed ps]) ++ [Input.echoed] by rw [hV]; simp) rfl).1
  obtain ⟨v, k, hv, -, heq⟩ := h.list_eq one hp hj (hW' ▸ List.prefix_rfl : V ++ [.coin δ] ++ [.listed ps] <+: W)
  refine hc V δ (by rw [hV]; simp) (mem_union_right _ (mem_highBad (P := T.onPolys) hu hdeg hk hv fun i hi => ?_))
  have h64 : v.length = 64 := by
    have := congrArg List.length (Plan.list.inj (hv.symm.trans hl)).1
    simpa using this
  rw [← (heq _ (by omega)).1]
  exact (heq _ (by omega)).2
end Refine.GyreHelpedBatch
