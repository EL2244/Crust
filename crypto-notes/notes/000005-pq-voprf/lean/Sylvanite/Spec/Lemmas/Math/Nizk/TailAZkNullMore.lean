import Sylvanite.Spec.Math.Nizk.TailAZkNull
/-!
Additivity of the tail-A zero-knowledge view's parts in witness and coins, a `Null` condition under which added data
leaves the view unchanged, and conditions under which null coins exist.
-/
open Polynomial Finset
namespace Sylvanite.Nizk.ZkA
open TailA
variable {F K St X : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K]
  [Inhabited X] {m k l η e nz : ℕ} (T : TailA F K St X m k l η e nz)

omit [Field F] [Algebra F K] [DecidableEq F] in
theorem gU₀_zero (c : Coins F K m k l η) : gU₀ 0 c = U₀ c := by simp [gU₀, U₀]

omit [Inhabited X] in
theorem grows_zero (W : Fin m → Fin k → F) (c : Coins F K m k l η) :
    grows T W 0 c = T.rows W c := by
  funext r; rcases r with (r | r) | r <;> simp [grows, rows, gU₀_zero]

theorem leaf_eq (st : St) (W : Fin m → Fin k → F) (c : Coins F K m k l η) :
    T.iop.leaf st W c = gleaf T W 0 c := by
  funext i; simp [iop, gleaf, grows_zero]

theorem view_eq (st : St) (W : Fin m → Fin k → F) (xs : List X) (S : List ℕ) :
    T.iop.view st W xs S = gview T st (T.front.proj st (xs.getD 1 default) W) W 0 xs S := by
  funext c
  simp only [Iop.view, Iop.transcript, gview, leaf_eq]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  simp only [iop, msg, gmsg, gtab, grows_zero, gU₀_zero]
  split_ifs with h1 h2 <;> try rfl
  rw [getD_take (by simp at h2; omega)]

omit [Algebra F K] [DecidableEq F] in
theorem gU₀_add (δ δ' : K) (c c' : Coins F K m k l η) :
    gU₀ (δ + δ') (addC c c') = gU₀ δ c + gU₀ δ' c' := by
  simp only [gU₀, ← map_add, U₁_add]; congr 1; funext j
  by_cases h : j = 0
  · subst h; simp; ring
  · simp [h, addC]

omit [Inhabited X] in
theorem grows_add (W W' : Fin m → Fin k → F) (δ δ' : K) (c c' : Coins F K m k l η) :
    grows T (W + W') (δ + δ') (addC c c') = grows T W δ c + grows T W' δ' c' := by
  funext r
  rcases r with (r | r) | r
  · exact congrFun (rowW_add W W' c.ρ c'.ρ) r
  · simp only [grows, U₁_add, plane_add, Pi.add_apply]
  · simp only [grows, gU₀_add, plane_add, Pi.add_apply]

omit [Inhabited X] in
theorem gtab_add (W W' : Fin m → Fin k → F) (δ δ' : K) (c c' : Coins F K m k l η) :
    gtab T (W + W') (δ + δ') (addC c c') = gtab T W δ c + gtab T W' δ' c' := by
  simp only [gtab, ← tabW_add, U₁_add, gU₀_add, ← rowW_add]; rfl

omit [Inhabited X] in
theorem gleaf_add (W W' : Fin m → Fin k → F) (δ δ' : K) (c c' : Coins F K m k l η) (i : ℕ) :
    gleaf T (W + W') (δ + δ') (addC c c') i = gleaf T W δ c i + gleaf T W' δ' c' i := by
  simp only [gleaf, grows_add, leafAt]
  ext <;> simp [addC]

/-- Data that contributes nothing to the view. -/
structure Null (st : St) (xs : List X) (S : List ℕ) (W : Fin m → Fin k → F) (δ : K)
    (c : Coins F K m k l η) : Prop where
  C : degMsg (T.chalΓ xs) (grows T W δ c) c.M = 0
  s : ∀ j < T.μ, roundMsg T.μ (tabA T.μ (T.formA st (xs.getD 1 default) (T.chalγ xs)))
    (gtab T W δ c) ((T.chalr xs).take j) = 0
  V : foldAll T.μ (T.chalr xs) (gtab T W δ c) 0 = 0
  leaf : ∀ i ∈ S, gleaf T W δ c i = 0

theorem gview_add {st : St} {xs : List X} {S : List ℕ} {W' : Fin m → Fin k → F} {δ' : K}
    {c' : Coins F K m k l η} (h : Null T st xs S W' δ' c') (hl : xs.length = T.μ + 3)
    (z : Fin nz → F) (W : Fin m → Fin k → F) (δ : K) (c : Coins F K m k l η) :
    gview T st z (W + W') (δ + δ') xs S (addC c c') = gview T st z W δ xs S c := by
  simp only [gview]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hi : i < xs.length := by simpa using hi
    have hlen : (xs.take (i + 1)).length = i + 1 := by simp; omega
    simp only [gmsg, hlen, grows_add, gtab_add]
    split_ifs with h1 h2 h3
    · have : T.chalΓ (xs.take (i + 1)) = T.chalΓ xs := by rw [chalΓ, getD_take (by omega), chalΓ]
      rw [this, show (addC c c').M = c.M + c'.M from rfl, degMsg_add, h.C, add_zero]
    · rfl
    · have e1 : T.chalγ (xs.take (i + 1)) = T.chalγ xs := by
        rw [chalγ, getD_take (by omega), chalγ]
      have e2 : T.chalr (xs.take (i + 1)) = (T.chalr xs).take (i + 1 - 3) := by
        rw [chalr, List.drop_take, List.map_take, chalr]
      rw [e1, e2, getD_take (by omega), roundMsg_add, h.s _ (by omega), add_zero]
    · rw [List.take_of_length_le (by omega), foldAll_add, Pi.add_apply, h.V, add_zero]
  · exact List.map_congr_left fun i hi => by rw [gleaf_add, h.leaf i hi, add_zero]

theorem exists_null [Fintype F] [Fintype K] [Fintype X] [Nonempty X] {g : ℕ} (wf : T.Wf g)
    {st : St} {xs : List X} {S : List ℕ} (hl : xs.length = T.μ + 3) (hg : Good T st xs)
    (hS : T.iop.Opens l S) (W : Fin m → Fin k → F) (ρ : Polys F m l) (δ : K)
    (hρ : ∀ r, ∀ i ∈ S, (rowW W ρ r).eval (T.pt i) = 0)
    (hδ : ∑ r, ∑ c, T.formA st (xs.getD 1 default) (T.chalγ xs) r c * algebraMap F K (W r c)
      + δ = 0) : ∃ c : Coins F K m k l η, c.ρ = ρ ∧ Null T st xs S W δ c := by
  have hμ := wf.mu_pos
  have hk := wf.cols
  have hlt : ∀ i ∈ S.toFinset, i < 2 ^ T.logN := fun i hi => hS.2.2 i (by simpa using hi)
  have hq := fun c : Fin (2 * T.μ) => pad (l := l) (k := k) S.toFinset
    (fun i => algebraMap F K (T.pt i))
    (fun i hi j hj h => wf.pt_inj (by simpa using hlt i hi) (by simpa using hlt j hj)
      ((algebraMap F K).injective h))
    (fun i hi => by simpa using wf.pt_ne i (hlt i hi))
    ((List.toFinset_card_le _).trans hS.2.1) (Polynomial.X ^ c.val)
  choose σ hσ using hq
  obtain ⟨u₀, h₀, u₁, h₁, hs, hV, ht⟩ := solve hμ wf.cube hk (by simp [chalr, hl]) hg.1 hg.2
    (vanish (k + l) S fun i => algebraMap F K (T.pt i)) (rowW W ρ)
    (fun r => ⟨natDegree_map_le.trans (rowW_natDegree ..), fun i hi => by
      rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, hρ r i hi, map_zero]⟩)
    (fun c => Polynomial.X ^ c.val + Polynomial.X ^ k * ofFn (l + 1) (σ c))
    (fun c => ⟨natDegree_pad ((natDegree_X_pow_le _).trans (by have := c.2; omega)) _,
      fun i hi => hσ c i (by simpa using hi)⟩)
    (fun c c' h => coeff_pad _ _ h)
  have hdot : ∀ (a : Fin k → K) r, dot a ((rowW W ρ r).map (algebraMap F K)) =
      ∑ c, a c * algebraMap F K (W r c) := fun a r => sum_congr rfl fun c _ => by
    rw [coeff_map, rowW, coeff_pad _ _ c.2, ofFn_coeff_eq_val_of_lt _ c.2]
  simp only [hdot] at ht
  let c₀ : Coins F K m k l η := ⟨ρ, toFn _ u₁, toFn _ u₀, 0⟩
  let c : Coins F K m k l η := { c₀ with M := -degMsg (T.chalΓ xs) (grows T W δ c₀) 0 }
  have e₁ : U₁ c = u₁ := ofFn_toFn h₁.1
  have e₀ : gU₀ δ c = u₀ := by
    rw [gU₀, e₁, show δ - u₁.coeff 1 = c.u₀ 0 by
      change _ = u₀.coeff 0; linear_combination hδ - ht, Function.update_eq_self]
    exact ofFn_toFn h₀.1
  have er : grows T W δ c₀ = grows T W δ c := by funext r; rcases r with (r | r) | r <;> rfl
  have hdeg : ∀ r, (grows T W δ c r).natDegree ≤ k + l := by
    rintro ((r | r) | r)
    · exact rowW_natDegree ..
    · exact ofFn_natDegree_le _
    · exact ofFn_natDegree_le _
  have hev : ∀ r, ∀ i ∈ S, (grows T W δ c r).eval (T.pt i) = 0 := by
    rintro ((r | r) | r) i hi
    · exact hρ r i hi
    · simp only [grows]; rw [e₁, plane_eval T h₁.1, h₁.2 i hi]; simp
    · simp only [grows]; rw [e₀, plane_eval T h₀.1, h₀.2 i hi]; simp
  have hM : c.M = -degMsg (T.chalΓ xs) (grows T W δ c) 0 := by rw [← er]
  have etab : gtab T W δ c = tabW T.μ (rowW W ρ) u₀ u₁ := by rw [gtab, e₀, e₁]
  refine ⟨c, rfl, ?_, etab ▸ hs, etab ▸ hV, fun i hi => ?_⟩
  · funext j
    rw [degMsg, hM, map_add, toFn_comp_ofFn_eq_id]
    simp only [degMsg, Pi.neg_apply, Pi.zero_apply, map_zero, zero_add, neg_add_cancel]
  · refine Prod.ext (funext fun r => hev r i hi) (funext fun j => ?_)
    simp only [gleaf, leafAt, hM, Pi.neg_apply, map_neg, ofFn_degMsg hdeg]
    simp [eval_finsetSum, hev _ i hi]

end Sylvanite.Nizk.ZkA
