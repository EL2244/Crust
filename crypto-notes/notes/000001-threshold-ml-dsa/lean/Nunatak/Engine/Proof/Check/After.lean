import Nunatak.Engine.Proof.Check.Changed
import Nunatak.Engine.Proof.Check.HidesTwo
/-! # A changed pair exactly, and tables chosen after the pair -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Polynomial Common
open scoped ENNReal

theorem shiftExact : ShiftExact := by
  intro E K _ _ φ nd hnd pr hfit u v l₁ l₂ hh w st₁ pv pts δ
  have h0 := complete φ nd hnd pr hfit u v l₁ l₂ hh w st₁ pv pts
  unfold test at h0 ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  constructor
  · intro h; linear_combination h - h0
  · intro h; linear_combination h0 + h

section After
variable {E K : Type} [Field E] [Fintype E] [CommRing K]

/-- One coordinate of a uniform vector may be drawn afresh. -/
theorem mean_unif_resample {ι : Type} [Fintype ι] [DecidableEq ι] (k : ι) (G : (ι → E) → ℝ≥0∞) :
    mean (unif (ι → E)) (fun r => mean (unif E) fun a => G (update r k a)) = mean (unif (ι → E)) G := by
  set e := Equiv.piSplitAt k fun _ => E
  have hu : ∀ r a, update r k a = e.symm (a, (e r).2) := fun r a => by
    rw [Equiv.eq_symm_apply]
    refine Prod.ext (by simp [e]) (funext fun j => ?_)
    simp [e, update_of_ne j.2]
  have hG : ∀ r, G r = (fun q : E × ({j // j ≠ k} → E) => G (e.symm q)) (e r) := fun r => by simp
  simp only [hu]
  rw [mean_unif_congr e (fun q => mean (unif E) fun a => G (e.symm (a, q.2)))]
  conv_rhs => rw [show G = fun r => (fun q : E × ({j // j ≠ k} → E) => G (e.symm q)) (e r) from funext hG]
  rw [mean_unif_congr e (fun q => G (e.symm q)), mean_unif_prod, mean_unif_prod]
  simp only [mean_const]
  exact mean_comm _ _ _

/-- Two coordinates of a uniform vector, read by a test that ignores them elsewhere, may be drawn apart. -/
theorem mean_unif_two {n : ℕ} (i j : Fin n) (hij : i ≠ j) (H : E → E → (Fin n → E) → ℝ≥0∞)
    (hH : ∀ a b r r', (∀ k, k ≠ i → k ≠ j → r k = r' k) → H a b r = H a b r') :
    mean (unif (Fin n → E)) (fun r => H (r i) (r j) r) =
      mean (unif (E × E)) (fun p => mean (unif (Fin n → E)) fun r => H p.1 p.2 r) := by
  set H' : (Fin n → E) → ℝ≥0∞ := fun r => H (r i) (r j) r
  have h1 : ∀ r a b, H a b r = H' (update (update r i a) j b) := fun r a b => by
    simp only [H']
    rw [update_of_ne hij, update_self, update_self]
    exact hH a b r _ fun k hi hj => by rw [update_of_ne hj, update_of_ne hi]
  calc mean (unif (Fin n → E)) H'
      = mean (unif (Fin n → E)) (fun r => mean (unif E) fun b => H' (update r j b)) := (mean_unif_resample j H').symm
    _ = mean (unif (Fin n → E)) (fun r => mean (unif E) fun a => mean (unif E) fun b =>
          H' (update (update r i a) j b)) :=
        (mean_unif_resample i (fun r => mean (unif E) fun b => H' (update r j b))).symm
    _ = mean (unif (Fin n → E)) (fun r => mean (unif E) fun a => mean (unif E) fun b => H a b r) :=
        mean_congr _ fun r _ => mean_congr _ fun a _ => mean_congr _ fun b _ => (h1 r a b).symm
    _ = mean (unif (E × E)) (fun p => mean (unif (Fin n → E)) fun r => H p.1 p.2 r) := by
        rw [mean_unif_prod, mean_comm]
        exact congrArg _ (funext fun a => mean_comm _ _ _)

end After

section Steps
variable {E K : Type} [Field E] [Fintype E] [CommRing K]

/-- The messages of `simTwoFirst` with the first value of level 4 set to `m`. -/
def atFirst (ns : ℕ) {N : ℕ} (r : Fin N → E) (m : E) : Fin 5 → ℕ → E :=
  fun i q => if (i : ℕ) = 4 ∧ q = 0 then m else readMsgs ns r i q

/-- The value that `simTwoFirst` sets, when `V₁`'s pair is `p`. -/
def solved (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (v l₂ : ℕ → K) (w : ℕ → E) (pv : E) (pts : Fin 5 → E) {N : ℕ}
    (r : Fin N → E) (p : E × E) : E :=
  (p.1 * (pair₂ φ nd pr v l₂ w (atFirst pr.sum r 0) pv pts).1 - p.2 -
    (pair₂ φ nd pr v l₂ w (atFirst pr.sum r 0) pv pts).2) / lag nd 0 (2 * width pr.sum 4) 0 (pts 4)

theorem simTwoFirst_eq (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (v l₂ : ℕ → K) (w : ℕ → E) (pv : E) (pts : Fin 5 → E) :
    simTwoFirst φ nd pr v l₂ w pv pts = (unif (Fin (draws pr.sum) → E)).map fun r =>
      (atFirst pr.sum r (solved φ nd pr v l₂ w pv pts r (streamOf r (offset pr.sum 4), streamOf r (offset pr.sum 4 + 1))),
        (streamOf r (offset pr.sum 4), streamOf r (offset pr.sum 4 + 1))) := rfl

theorem simLevels_eq (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (v l₂ : ℕ → K) (w : ℕ → E) (pv : E) (pts : Fin 5 → E)
    (p : E × E) : simLevels φ nd pr v l₂ w pv pts p =
      (unif (Fin (draws pr.sum) → E)).map fun r => atFirst pr.sum r (solved φ nd pr v l₂ w pv pts r p) := rfl

/-- The messages read from places other than `pu` and the first value of level 4. -/
theorem readMsgs_off (ns : ℕ) {N : ℕ} (hN : N = draws ns) {r r' : Fin N → E} (i₁ i₂ : Fin N)
    (h1 : (i₁ : ℕ) = offset ns 4) (h2 : (i₂ : ℕ) = offset ns 4 + 1) (h : ∀ j, j ≠ i₁ → j ≠ i₂ → r j = r' j)
    (i : Fin 5) (q : ℕ) (hiq : ¬ ((i : ℕ) = 4 ∧ q = 0)) : readMsgs ns r i q = readMsgs ns r' i q := by
  subst hN
  simp only [readMsgs]
  by_cases hq : q < count ns i
  · rw [if_pos hq, if_pos hq]
    obtain ⟨hp1, hp2, hp3⟩ := place_lt ns i q i.isLt hq
    show streamOf r (place ns i q) = streamOf r' (place ns i q)
    rw [streamOf_lt r hp1, streamOf_lt r' hp1]
    refine h _ (fun e => hp2 (by rw [← h1]; exact congrArg Fin.val e)) (fun e => hiq ?_)
    have e' : place ns i q = offset ns 4 + 1 := by rw [← h2]; exact congrArg Fin.val e
    by_cases hi4 : (i : ℕ) = 4
    · refine ⟨hi4, ?_⟩
      have : place ns i q = offset ns 4 + 1 + q := by simp [place, hi4]
      omega
    · have := hp3 (by have := i.isLt; omega); omega
  · rw [if_neg hq, if_neg hq]

theorem atFirst_off (ns : ℕ) {N : ℕ} (hN : N = draws ns) {r r' : Fin N → E} (i₁ i₂ : Fin N)
    (h1 : (i₁ : ℕ) = offset ns 4) (h2 : (i₂ : ℕ) = offset ns 4 + 1) (h : ∀ j, j ≠ i₁ → j ≠ i₂ → r j = r' j) (m : E) :
    atFirst ns r m = atFirst ns r' m := by
  funext i q
  simp only [atFirst]
  split_ifs with hiq
  · rfl
  · exact readMsgs_off ns hN i₁ i₂ h1 h2 h i q hiq

theorem simTwoFirst_split (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (hfit : Fits pr.sum) (v l₂ : ℕ → K) (w : ℕ → E)
    (pv : E) (pts : Fin 5 → E) : simTwoFirst φ nd pr v l₂ w pv pts =
      (unif (E × E)).bind fun p => (simLevels φ nd pr v l₂ w pv pts p).map fun ms => (ms, p) := by
  have hL := width_pos pr.sum 4
  have hc4 := count_four pr.sum
  have hlt := off4_lt pr.sum (by omega)
  set N := draws pr.sum
  set i₁ : Fin N := ⟨offset pr.sum 4, by omega⟩
  set i₂ : Fin N := ⟨offset pr.sum 4 + 1, hlt⟩
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  refine ext_mean fun G => ?_
  rw [simTwoFirst_eq, mean_map, mean_bind]
  simp only [simLevels_eq, mean_map]
  have e1 : ∀ r : Fin N → E, streamOf r (offset pr.sum 4) = r i₁ := fun r => streamOf_lt r _
  have e2 : ∀ r : Fin N → E, streamOf r (offset pr.sum 4 + 1) = r i₂ := fun r => streamOf_lt r hlt
  simp only [e1, e2]
  refine mean_unif_two i₁ i₂ h12 (fun a b r => G (atFirst pr.sum r (solved φ nd pr v l₂ w pv pts r (a, b)), (a, b)))
    fun a b r r' h => ?_
  have hat : ∀ m, atFirst pr.sum r m = atFirst pr.sum r' m := atFirst_off pr.sum rfl i₁ i₂ rfl rfl h
  simp only [solved, hat]

theorem stepsAfter : StepsAfter := by
  intro E K _ _ _ φ nd hnd pr hfit u l₁ f hf w pv pts hpts
  set N := draws pr.sum
  -- tables fixed
  have hconst : ∀ t : (ℕ → K) × (ℕ → K), Holds pr u t.1 l₁ t.2 →
      (fun r => (pair₁ φ nd pr u l₁ w (streamOf r) pts, level φ nd pr u t.1 l₁ t.2 w (streamOf r) pv pts)) <$>
        unif (Fin N → E) =
      (unif (E × E)).bind fun p => (simLevels φ nd pr t.1 t.2 w pv pts p).map fun ms => (p, ms) := by
    intro t ht
    have hv := hidesFromTwoFirst φ nd hnd pr hfit u t.1 l₁ t.2 ht w pv pts hpts
    rw [simTwoFirst_split φ nd pr hfit] at hv
    have hs : (fun r => (pair₁ φ nd pr u l₁ w (streamOf r) pts, level φ nd pr u t.1 l₁ t.2 w (streamOf r) pv pts)) <$>
        unif (Fin N → E) = Prod.swap <$> viewTwo φ nd pr u t.1 l₁ t.2 w pv pts := by
      unfold viewTwo
      rw [PMF.monad_map_eq_map, PMF.monad_map_eq_map, PMF.monad_map_eq_map, PMF.map_comp]
      rfl
    rw [hs, hv, PMF.monad_map_eq_map, PMF.map_bind]
    congr 1
    funext p
    rw [PMF.map_comp]
    rfl
  refine PMF.ext fun q => ?_
  obtain ⟨p₀, ms₀⟩ := q
  have hL : ((fun r => (pair₁ φ nd pr u l₁ w (streamOf r) pts,
      level φ nd pr u (f (pair₁ φ nd pr u l₁ w (streamOf r) pts)).1 l₁ (f (pair₁ φ nd pr u l₁ w (streamOf r) pts)).2 w
        (streamOf r) pv pts)) <$> unif (Fin N → E)) (p₀, ms₀) =
      ((fun r => (pair₁ φ nd pr u l₁ w (streamOf r) pts, level φ nd pr u (f p₀).1 l₁ (f p₀).2 w (streamOf r) pv pts)) <$>
        unif (Fin N → E)) (p₀, ms₀) := by
    rw [PMF.monad_map_eq_map, PMF.monad_map_eq_map, PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun r => ?_
    by_cases hp : pair₁ φ nd pr u l₁ w (streamOf r) pts = p₀
    · rw [hp]
    · rw [if_neg (fun e => hp (congrArg Prod.fst e).symm), if_neg (fun e => hp (congrArg Prod.fst e).symm)]
  have hR : ((unif (E × E)).bind fun p => (simLevels φ nd pr (f p).1 (f p).2 w pv pts p).map fun ms => (p, ms)) (p₀, ms₀) =
      ((unif (E × E)).bind fun p => (simLevels φ nd pr (f p₀).1 (f p₀).2 w pv pts p).map fun ms => (p, ms)) (p₀, ms₀) := by
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun p => ?_
    by_cases hp : p = p₀
    · rw [hp]
    · have hz : ∀ X : PMF (Fin 5 → ℕ → E), (X.map fun ms => (p, ms)) (p₀, ms₀) = 0 := fun X => by
        rw [PMF.map_apply]
        exact ENNReal.tsum_eq_zero.2 fun ms => if_neg fun e => hp (congrArg Prod.fst e).symm
      rw [hz, hz]
  rw [hL, hR, hconst (f p₀) (hf p₀)]

end Steps
end Nunatak.Engine.Check
