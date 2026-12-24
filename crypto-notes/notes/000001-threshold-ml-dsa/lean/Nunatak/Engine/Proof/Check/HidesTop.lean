import Nunatak.Engine.Proof.Check.Hides
/-! # The claims on hiding, and that each level reads the points before it -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Polynomial Common
open scoped ENNReal

theorem levelReads : LevelReads := by
  intro E K _ _ φ nd pr u v l₁ l₂ w st₁ pv pts pts' i h
  have hp : ∀ k < (i : ℕ), pt pts k = pt pts' k := pt_congr fun k hk => h k hk
  funext p
  simp only [level, value]
  rw [vecAt_congr φ nd pr _ u (i : ℕ) hp, vecAt_congr φ nd pr _ v (i : ℕ) hp]

section Top
variable {E K : Type} [Field E] [CommRing K]

theorem sent_mid (ns k y : ℕ) (hk : k ≠ 0) (h1 : 1 ≤ y) (h2 : y ≤ 2 * width ns k - 1) (h3 : y ≠ width ns k) :
    Sent ns k y := by
  unfold Sent
  rw [if_neg hk]
  split_ifs with h4
  · subst h4; omega
  · omega

/-- A verifier's claim after `j` points reads its given shares at the sent nodes alone. -/
theorem claimAt_congr_sent (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (l : ℕ → K) (w : ℕ → E) {g g' : ℕ → ℕ → E}
    (pts : Fin 5 → E) : ∀ j, (∀ k < j, ∀ y, Sent pr.sum k y → g k y = g' k y) →
      claimAt φ nd pr l w g pts j = claimAt φ nd pr l w g' pts j
  | 0, _ => rfl
  | 1, h => by
    simp only [claimAt]
    refine takeAt_congr nd 1 31 (fun y hy => ?_) _
    unfold shares₀
    split_ifs with h16
    · rfl
    · refine h 0 (by norm_num) y ?_
      simp only [mem_Icc] at hy
      show 17 ≤ y ∧ y ≤ 31
      omega
  | k + 2, h => by
    simp only [claimAt]
    rw [claimAt_congr_sent φ nd pr l w pts (k + 1) fun m hm => h m (by omega)]
    have hL := width_pos pr.sum (k + 1)
    refine takeAt_sharesL_congr nd _ 1 _ le_rfl (by omega) _ (fun y hy hyL => h (k + 1) (by omega) y ?_) _
    simp only [mem_Icc] at hy
    exact sent_mid _ _ _ (by omega) hy.1 hy.2 hyL

/-- `V₂`'s pair reads the first value of level 4 with the weight of node 0 alone. -/
theorem pair₂_first (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (v l₂ : ℕ → K) (w : ℕ → E) (pv : E) (pts : Fin 5 → E)
    (msgs msgs' : Fin 5 → ℕ → E) (h : ∀ (i : Fin 5) p, ¬ ((i : ℕ) = 4 ∧ p = 0) → msgs i p = msgs' i p) :
    (pair₂ φ nd pr v l₂ w msgs pv pts).1 = (pair₂ φ nd pr v l₂ w msgs' pv pts).1 ∧
    (pair₂ φ nd pr v l₂ w msgs pv pts).2 = (pair₂ φ nd pr v l₂ w msgs' pv pts).2 +
      lag nd 0 (2 * width pr.sum 4) 0 (pts 4) * (msgs 4 0 - msgs' 4 0) := by
  refine ⟨rfl, ?_⟩
  have hL := width_pos pr.sum 4
  have hlow : ∀ k < 4, given₂ pr.sum msgs k = given₂ pr.sum msgs' k := fun k hk => by
    funext y; unfold given₂
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact h _ _ fun e => by simp at e; omega
  have hc : claimAt φ nd pr l₂ w (given₂ pr.sum msgs) pts 4 = claimAt φ nd pr l₂ w (given₂ pr.sum msgs') pts 4 :=
    claimAt_congr φ nd pr l₂ w 4 fun k hk => ⟨rfl, hlow k hk⟩
  simp only [pair₂, pairOf]
  rw [hc, takeAt_sharesL_zero nd _ _ hL _ (given₂ pr.sum msgs 4), takeAt_sharesL_zero nd _ _ hL _ (given₂ pr.sum msgs' 4)]
  have h0 : ∀ (ms : Fin 5 → ℕ → E), given₂ pr.sum ms 4 0 = ms 4 0 := fun ms => by
    simp [given₂, posOf, hL]
  have hrest : takeAt nd 0 (2 * width pr.sum 4) (sharesL (width pr.sum 4) (claimAt φ nd pr l₂ w (given₂ pr.sum msgs')
      pts 4) (update (given₂ pr.sum msgs 4) 0 0)) (pts 4) =
      takeAt nd 0 (2 * width pr.sum 4) (sharesL (width pr.sum 4) (claimAt φ nd pr l₂ w (given₂ pr.sum msgs')
      pts 4) (update (given₂ pr.sum msgs' 4) 0 0)) (pts 4) := by
    refine takeAt_sharesL_congr nd _ 0 _ (by norm_num) (by omega) _ (fun y hy hyL => ?_) _
    by_cases hy0 : y = 0
    · subst hy0; simp
    · rw [update_of_ne hy0, update_of_ne hy0]
      simp only [given₂, dif_pos (show (4 : ℕ) < 5 by norm_num)]
      refine h _ _ fun e => ?_
      simp only [mem_Icc] at hy
      simp only [posOf, if_neg (show (4 : ℕ) ≠ 0 by norm_num), if_pos rfl] at e
      split_ifs at e <;> omega
  rw [hrest, h0, h0]
  ring

end Top

section Main
variable {E K : Type} [Field E] [CommRing K]

theorem pair₁_fst (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u l₁ : ℕ → K) (w st₁ : ℕ → E) (pts : Fin 5 → E) :
    (pair₁ φ nd pr u l₁ w st₁ pts).1 = lag nd 0 (width pr.sum 4) 0 (pts 4) * st₁ (offset pr.sum 4) +
      takeAt nd 0 (width pr.sum 4) (ext 0 (vecAt φ nd pr (fun s => w (rel pr s)) u pts 4).1) (pts 4) := by
  simp only [pair₁, pairOf]; rw [takeAt_ext]

theorem pair₂_fst (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (v l₂ : ℕ → K) (w : ℕ → E) (msgs : Fin 5 → ℕ → E) (pv : E)
    (pts : Fin 5 → E) : (pair₂ φ nd pr v l₂ w msgs pv pts).1 = lag nd 0 (width pr.sum 4) 0 (pts 4) * pv +
      takeAt nd 0 (width pr.sum 4) (ext 0 (vecAt φ nd pr (fun _ => 1) v pts 4).1) (pts 4) := by
  simp only [pair₂, pairOf]; rw [takeAt_ext]

/-- The honest run passes the test, so `V₁`'s second entry is `û v̂ - ĝ₂`. -/
theorem snd_of_test {a b : E × E} (h : test a b) : a.2 = a.1 * b.1 - b.2 := by
  unfold test at h; linear_combination -h

theorem hidesFromOne : HidesFromOne := by
  intro E K _ _ _ φ nd hnd pr hfit u v l₁ l₂ hh w st₁ pts hpts
  have hW4 : 2 * width pr.sum 4 < 2 ^ 16 := hfit 4 (by simp)
  have hA : lag nd 0 (width pr.sum 4) 0 (pts 4) ≠ 0 := lag_zero_ne nd hnd (by omega) (hpts 4)
  set a := pair₁ φ nd pr u l₁ w st₁ pts with ha
  set B := takeAt nd 0 (width pr.sum 4) (ext 0 (vecAt φ nd pr (fun _ => 1) v pts 4).1) (pts 4) with hB
  let e : E ≃ E := (Equiv.mulLeft₀ _ hA).trans (Equiv.addRight B)
  have he : ∀ pv, e pv = lag nd 0 (width pr.sum 4) 0 (pts 4) * pv + B := fun _ => rfl
  have hmap : (fun pv => pair₂ φ nd pr v l₂ w (level φ nd pr u v l₁ l₂ w st₁ pv pts) pv pts) =
      (fun vh => (vh, a.1 * vh - a.2)) ∘ e := by
    funext pv
    have ht := complete φ nd hnd pr hfit u v l₁ l₂ hh w st₁ pv pts
    have h1 : (pair₂ φ nd pr v l₂ w (level φ nd pr u v l₁ l₂ w st₁ pv pts) pv pts).1 = e pv := by
      rw [pair₂_fst, he]
    refine Prod.ext h1 ?_
    simp only [Function.comp_apply]
    rw [← h1]
    have := snd_of_test ht
    rw [← ha] at this
    linear_combination this
  unfold viewOne simOne
  rw [PMF.monad_map_eq_map, PMF.monad_map_eq_map, hmap, ← PMF.map_comp, unif_map_equiv]

theorem count_four (ns : ℕ) : count ns 4 = 2 * width ns 4 := by simp [count]

theorem streamOf_lt [Fintype E] {n : ℕ} (r : Fin n → E) {j : ℕ} (h : j < n) : streamOf r j = r ⟨j, h⟩ := by
  simp [streamOf, h]

theorem pairUniform : PairUniform := by
  intro E K _ _ _ φ nd hnd pr hfit u l₁ w pts hpts
  have hL := width_pos pr.sum 4
  have hW4 : 2 * width pr.sum 4 < 2 ^ 16 := hfit 4 (by simp)
  have hc4 := count_four pr.sum
  have hlt := off4_lt pr.sum (by omega)
  set N := draws pr.sum
  set i₁ : Fin N := ⟨offset pr.sum 4, by omega⟩ with hi₁
  set i₂ : Fin N := ⟨offset pr.sum 4 + 1, hlt⟩ with hi₂
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  set A := lag nd 0 (width pr.sum 4) 0 (pts 4)
  set A' := lag nd 0 (2 * width pr.sum 4) 0 (pts 4)
  have hA : A ≠ 0 := lag_zero_ne nd hnd (by omega) (hpts 4)
  have hA' : A' ≠ 0 := lag_zero_ne nd hnd (by omega) (hpts 4)
  set B := takeAt nd 0 (width pr.sum 4) (ext 0 (vecAt φ nd pr (fun s => w (rel pr s)) u pts 4).1) (pts 4)
  let C : (Fin N → E) → E := fun r => takeAt nd 0 (2 * width pr.sum 4) (sharesL (width pr.sum 4)
    (claimAt φ nd pr l₁ w (given₁ pr.sum (streamOf r)) pts 4) (update (given₁ pr.sum (streamOf r) 4) 0 0)) (pts 4)
  have hfst : ∀ r : Fin N → E, (pair₁ φ nd pr u l₁ w (streamOf r) pts).1 = A * r i₁ + B := fun r => by
    rw [pair₁_fst, streamOf_lt r (show offset pr.sum 4 < N by omega)]
  have hsnd : ∀ r : Fin N → E, (pair₁ φ nd pr u l₁ w (streamOf r) pts).2 = A' * r i₂ + C r := fun r => by
    simp only [pair₁, pairOf]
    rw [takeAt_sharesL_zero nd _ _ hL]
    congr 2
    have hp0 : posOf pr.sum 4 0 = 0 := by
      unfold posOf; rw [if_neg (by norm_num), if_pos rfl, if_pos (by omega)]
    show streamOf r (offset pr.sum 4 + (if (4 : ℕ) = 4 then 1 else 0) + posOf pr.sum 4 0) = r i₂
    rw [hp0, if_pos rfl]
    exact streamOf_lt r hlt
  -- the places other than the two that the pair reads
  have hplace : ∀ r r' : Fin N → E, (∀ j, j ≠ i₁ → j ≠ i₂ → r j = r' j) → ∀ k p, k < 5 → p < count pr.sum k →
      (k < 4 ∨ 1 ≤ p) → streamOf r (place pr.sum k p) = streamOf r' (place pr.sum k p) := by
    intro r r' h k p hk hp hkp
    obtain ⟨h1, h2, h3⟩ := place_lt pr.sum k p hk hp
    rw [streamOf_lt r h1, streamOf_lt r' h1]
    refine h _ (fun e => h2 (by simpa [i₁, Fin.ext_iff] using e)) (fun e => ?_)
    simp only [i₂, Fin.ext_iff] at e
    rcases hkp with hk4 | hp1
    · have := h3 hk4; omega
    · have hk4 : k = 4 := by by_contra hne; have := h3 (by omega); omega
      subst hk4; simp [place] at e; omega
  have hC : ∀ r r' : Fin N → E, (∀ j, j ≠ i₁ → j ≠ i₂ → r j = r' j) → C r = C r' := by
    intro r r' h
    simp only [C]
    rw [claimAt_congr_sent φ nd pr l₁ w pts 4 (g' := given₁ pr.sum (streamOf r')) fun k hk y hy => by
      obtain ⟨hp, -⟩ := posOf_sent _ _ _ hy
      show streamOf r (place pr.sum k (posOf pr.sum k y)) = streamOf r' (place pr.sum k (posOf pr.sum k y))
      exact hplace r r' h k _ (by omega) hp (Or.inl hk)]
    refine takeAt_sharesL_congr nd _ 0 _ (by norm_num) (by omega) _ (fun y hy hyL => ?_) _
    by_cases hy0 : y = 0
    · subst hy0; simp
    · rw [update_of_ne hy0, update_of_ne hy0]
      simp only [mem_Icc] at hy
      have hs : Sent pr.sum 4 y := show y ≤ 2 * width pr.sum 4 ∧ y ≠ width pr.sum 4 from ⟨hy.2, hyL⟩
      obtain ⟨hp, -⟩ := posOf_sent _ _ _ hs
      show streamOf r (place pr.sum 4 (posOf pr.sum 4 y)) = streamOf r' (place pr.sum 4 (posOf pr.sum 4 y))
      refine hplace r r' h 4 _ (by norm_num) hp (Or.inr ?_)
      simp only [posOf, if_neg (show (4 : ℕ) ≠ 0 by norm_num), if_pos rfl]
      split_ifs <;> omega
  let σ : (Fin N → E) → (Fin N → E) := fun r =>
    update (update r i₁ (pair₁ φ nd pr u l₁ w (streamOf r) pts).1) i₂ (pair₁ φ nd pr u l₁ w (streamOf r) pts).2
  have hσ1 : ∀ r, σ r i₁ = (pair₁ φ nd pr u l₁ w (streamOf r) pts).1 := fun r => by
    simp only [σ]; rw [update_of_ne h12, update_self]
  have hσ2 : ∀ r, σ r i₂ = (pair₁ φ nd pr u l₁ w (streamOf r) pts).2 := fun r => by simp only [σ, update_self]
  have hσo : ∀ r j, j ≠ i₁ → j ≠ i₂ → σ r j = r j := fun r j h1 h2 => by
    simp only [σ]; rw [update_of_ne h2, update_of_ne h1]
  have hinj : Injective σ := by
    intro r r' e
    have ho : ∀ j, j ≠ i₁ → j ≠ i₂ → r j = r' j := fun j h1 h2 => by
      rw [← hσo r j h1 h2, ← hσo r' j h1 h2, e]
    have e1 : r i₁ = r' i₁ := by
      have := congrFun e i₁
      rw [hσ1, hσ1, hfst, hfst] at this
      exact mul_left_cancel₀ hA (add_right_cancel this)
    have e2 : r i₂ = r' i₂ := by
      have := congrFun e i₂
      rw [hσ2, hσ2, hsnd, hsnd, hC r r' ho] at this
      exact mul_left_cancel₀ hA' (add_right_cancel this)
    funext j
    by_cases h1 : j = i₁
    · subst h1; exact e1
    by_cases h2 : j = i₂
    · subst h2; exact e2
    exact ho j h1 h2
  have hproj : (fun r => pair₁ φ nd pr u l₁ w (streamOf r) pts) = (fun r => (r i₁, r i₂)) ∘ σ := by
    funext r; simp only [Function.comp_apply, hσ1, hσ2]
  have hb := hinj.bijective_of_finite
  have hu := unif_map_equiv (Equiv.ofBijective σ hb)
  rw [Equiv.coe_ofBijective] at hu
  rw [PMF.monad_map_eq_map, hproj, ← PMF.map_comp, hu, unif_map_two i₁ i₂ h12]

end Main
end Nunatak.Engine.Check
