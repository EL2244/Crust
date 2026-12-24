import Nunatak.Engine.Proof.Check.HidesTop
/-! # Hiding from the second verifier

The real view is the simulator's reading of a bijective image of `ST₁`: each message value is the level's polynomial at
its node less a draw that nothing else reads but `V₁`, and `û` reads `pu` with a weight that is not zero. `ĝ₁` follows
from the test, which the honest run passes. The simulator that gives the pair first reads a second bijective image, in
which the first value of level 4 is solved from the test. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Polynomial Common
open scoped ENNReal

section Two
variable {E K : Type} [Field E] [CommRing K]

/-- The messages that the simulators read from uniform draws, in the places of Table C3 of specs/nunatak.md. -/
def readMsgs (ns : ℕ) {N : ℕ} (r : Fin N → E) : Fin 5 → ℕ → E :=
  fun i p => if p < count ns i then streamOf r (offset ns i + (if (i : ℕ) = 4 then 1 else 0) + p) else 0

theorem simTwo_eq [Fintype E] (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (v l₂ : ℕ → K) (w : ℕ → E) (pv : E)
    (pts : Fin 5 → E) : simTwo φ nd pr v l₂ w pv pts = (unif (Fin (draws pr.sum) → E)).map (fun r =>
      (readMsgs pr.sum r, (streamOf r (offset pr.sum 4), streamOf r (offset pr.sum 4) *
        (pair₂ φ nd pr v l₂ w (readMsgs pr.sum r) pv pts).1 - (pair₂ φ nd pr v l₂ w (readMsgs pr.sum r) pv pts).2))) :=
  rfl

theorem hidesFromTwo : HidesFromTwo := by
  intro E K _ _ _ φ nd hnd pr hfit u v l₁ l₂ hh w pv pts hpts
  have hL := width_pos pr.sum 4
  have hW4 : 2 * width pr.sum 4 < 2 ^ 16 := hfit 4 (by simp)
  have hc4 := count_four pr.sum
  have hlt := off4_lt pr.sum (by omega)
  set N := draws pr.sum
  set u₀ : Fin N := ⟨offset pr.sum 4, by omega⟩ with hu₀
  set A := lag nd 0 (width pr.sum 4) 0 (pts 4)
  have hA : A ≠ 0 := lag_zero_ne nd hnd (by omega) (hpts 4)
  set B := takeAt nd 0 (width pr.sum 4) (ext 0 (vecAt φ nd pr (fun s => w (rel pr s)) u pts 4).1) (pts 4)
  let valAt : ℕ → E → E := fun j x => value φ nd pr u v w (fun _ => x) pv pts (lvl pr.sum j)
    (nd (nodeAt pr.sum (lvl pr.sum j) (posIn pr.sum j)))
  let σ : (Fin N → E) → (Fin N → E) := fun r j => if j = u₀ then A * r u₀ + B else valAt j (r u₀) - r j
  have hsu : ∀ r : Fin N → E, streamOf r (offset pr.sum 4) = r u₀ := fun r => streamOf_lt r _
  have hmsg : ∀ r : Fin N → E, readMsgs pr.sum (σ r) = level φ nd pr u v l₁ l₂ w (streamOf r) pv pts := by
    intro r; funext i p
    simp only [readMsgs, level]
    by_cases hp : p < count pr.sum i
    · rw [if_pos hp, if_pos hp]
      obtain ⟨h1, h2, -⟩ := place_lt pr.sum i p i.isLt hp
      show streamOf (σ r) (place pr.sum i p) = value φ nd pr u v w (streamOf r) pv pts i (nd (nodeAt pr.sum i p)) -
        streamOf r (place pr.sum i p)
      rw [streamOf_lt _ h1, streamOf_lt r h1]
      simp only [σ]
      rw [if_neg (fun e => h2 (by simpa [u₀, Fin.ext_iff] using e))]
      simp only [valAt, lvl_place pr.sum i p i.isLt hp, posIn_place pr.sum i p i.isLt hp]
      rw [value_st φ nd pr u v w pv pts _ _ (st₁' := streamOf r) (hsu r).symm]
    · rw [if_neg hp, if_neg hp]
  have hσu : ∀ r : Fin N → E, σ r u₀ = A * r u₀ + B := fun r => by simp only [σ, if_pos rfl]
  have hinj : Injective σ := by
    intro r r' e
    have e0 : r u₀ = r' u₀ := by
      have := congrFun e u₀
      rw [hσu, hσu] at this
      exact mul_left_cancel₀ hA (add_right_cancel this)
    funext j
    by_cases hj : j = u₀
    · subst hj; exact e0
    · have := congrFun e j
      simp only [σ, if_neg hj, e0] at this
      exact sub_right_injective this
  have hu := unif_map_equiv (Equiv.ofBijective σ hinj.bijective_of_finite)
  rw [Equiv.coe_ofBijective] at hu
  rw [simTwo_eq]
  unfold viewTwo
  rw [PMF.monad_map_eq_map]
  conv_rhs => rw [← hu]
  rw [PMF.map_comp]
  congr 1
  funext r
  simp only [Function.comp_apply]
  rw [hmsg r, hsu, hσu]
  have ht := complete φ nd hnd pr hfit u v l₁ l₂ hh w (streamOf r) pv pts
  have h1 : (pair₁ φ nd pr u l₁ w (streamOf r) pts).1 = A * r u₀ + B := by rw [pair₁_fst, hsu]
  refine Prod.ext rfl (Prod.ext h1 ?_)
  simp only
  rw [← h1]
  exact snd_of_test ht

/-- `V₁`'s share at node 0 of level 4 sits right after `pu`: the first value of level 4. -/
theorem readMsgs_first [Fintype E] (ns : ℕ) (hc : 0 < count ns 4) (r : Fin (draws ns) → E) :
    readMsgs ns r 4 0 = r ⟨offset ns 4 + 1, off4_lt ns hc⟩ := by
  show (if 0 < count ns 4 then streamOf r (offset ns 4 + (if (4 : ℕ) = 4 then 1 else 0) + 0) else 0) = _
  rw [if_pos hc, if_pos rfl, add_zero]
  exact streamOf_lt r _

theorem hidesFromTwoFirst : HidesFromTwoFirst := by
  intro E K _ _ _ φ nd hnd pr hfit u v l₁ l₂ hh w pv pts hpts
  rw [hidesFromTwo φ nd hnd pr hfit u v l₁ l₂ hh w pv pts hpts]
  have hL := width_pos pr.sum 4
  have hW4 : 2 * width pr.sum 4 < 2 ^ 16 := hfit 4 (by simp)
  have hc4 := count_four pr.sum
  have hc : 0 < count pr.sum 4 := by omega
  have hlt := off4_lt pr.sum hc
  set N := draws pr.sum
  set u₀ : Fin N := ⟨offset pr.sum 4, by omega⟩ with hu₀
  set g : Fin N := ⟨offset pr.sum 4 + 1, hlt⟩ with hg
  have hug : u₀ ≠ g := by simp [u₀, g, Fin.ext_iff]
  set c := lag nd 0 (2 * width pr.sum 4) 0 (pts 4)
  have hcz : c ≠ 0 := lag_zero_ne nd hnd (by omega) (hpts 4)
  let b : (Fin N → E) → E × E := fun r => pair₂ φ nd pr v l₂ w (readMsgs pr.sum r) pv pts
  let τ : (Fin N → E) → (Fin N → E) := fun r => update r g (r u₀ * (b r).1 - (b r).2)
  -- which places the messages read
  have hoff : ∀ (r r' : Fin N → E), (∀ j, j ≠ g → r j = r' j) →
      ∀ (i : Fin 5) p, ¬ ((i : ℕ) = 4 ∧ p = 0) → readMsgs pr.sum r i p = readMsgs pr.sum r' i p := by
    intro r r' h i p hip
    simp only [readMsgs]
    by_cases hp : p < count pr.sum i
    · rw [if_pos hp, if_pos hp]
      obtain ⟨h1, -, h3⟩ := place_lt pr.sum i p i.isLt hp
      show streamOf r (place pr.sum i p) = streamOf r' (place pr.sum i p)
      rw [streamOf_lt r h1, streamOf_lt r' h1]
      refine h _ fun e => hip ?_
      have e' : place pr.sum i p = offset pr.sum 4 + 1 := by simpa [g, Fin.ext_iff] using e
      by_cases hi4 : (i : ℕ) = 4
      · refine ⟨hi4, ?_⟩
        have : place pr.sum i p = offset pr.sum 4 + 1 + p := by simp [place, hi4]
        omega
      · have := h3 (by have := i.isLt; omega); omega
    · rw [if_neg hp, if_neg hp]
  have hb : ∀ r r' : Fin N → E, (∀ j, j ≠ g → r j = r' j) →
      (b r).1 = (b r').1 ∧ (b r).2 = (b r').2 + c * (r g - r' g) := fun r r' h => by
    have := pair₂_first φ nd pr v l₂ w pv pts (readMsgs pr.sum r) (readMsgs pr.sum r') (hoff r r' h)
    rw [readMsgs_first pr.sum hc, readMsgs_first pr.sum hc] at this
    exact this
  have hinj : Injective τ := by
    intro r r' e
    have ho : ∀ j, j ≠ g → r j = r' j := fun j hj => by
      have := congrFun e j; simp only [τ, update_of_ne hj] at this; exact this
    have e0 := ho u₀ hug
    have eg := congrFun e g
    simp only [τ, update_self] at eg
    obtain ⟨h1, h2⟩ := hb r r' ho
    rw [h1, h2, e0] at eg
    have : c * (r g - r' g) = 0 := by linear_combination -eg
    funext j
    by_cases hj : j = g
    · subst hj
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hcz
      · exact sub_eq_zero.1 h
    · exact ho j hj
  have hu := unif_map_equiv (Equiv.ofBijective τ hinj.bijective_of_finite)
  rw [Equiv.coe_ofBijective] at hu
  rw [simTwo_eq]
  unfold simTwoFirst
  rw [PMF.monad_map_eq_map]
  conv_rhs => rw [← hu]
  rw [PMF.map_comp]
  congr 1
  funext r
  simp only [Function.comp_apply]
  -- the values that the pair-first simulator reads from the image
  have hgu : streamOf (τ r) (offset pr.sum 4) = r u₀ := by
    rw [streamOf_lt _ (show offset pr.sum 4 < N by omega)]
    show τ r u₀ = r u₀
    simp only [τ]; rw [update_of_ne hug]
  have hgg : streamOf (τ r) (offset pr.sum 4 + 1) = r u₀ * (b r).1 - (b r).2 := by
    rw [streamOf_lt _ hlt]
    show τ r g = _
    simp only [τ, update_self]
  have hτo : ∀ j, j ≠ g → τ r j = r j := fun j hj => by simp only [τ, update_of_ne hj]
  set raw := readMsgs pr.sum (τ r)
  have hraw : ∀ (i : Fin 5) p, ¬ ((i : ℕ) = 4 ∧ p = 0) → raw i p = readMsgs pr.sum r i p :=
    hoff (τ r) r hτo
  let at0 : E → Fin 5 → ℕ → E := fun m i p => if (i : ℕ) = 4 ∧ p = 0 then m else raw i p
  have hat0 : ∀ m (i : Fin 5) p, ¬ ((i : ℕ) = 4 ∧ p = 0) → at0 m i p = readMsgs pr.sum r i p := fun m i p h => by
    simp only [at0, if_neg h]; exact hraw i p h
  have hfirst := pair₂_first φ nd pr v l₂ w pv pts (readMsgs pr.sum r) (at0 0) fun i p h => (hat0 0 i p h).symm
  have ha00 : at0 0 4 0 = 0 := by simp [at0]
  rw [ha00, readMsgs_first pr.sum hc, sub_zero] at hfirst
  have hm : (r u₀ * (pair₂ φ nd pr v l₂ w (at0 0) pv pts).1 - (r u₀ * (b r).1 - (b r).2) -
      (pair₂ φ nd pr v l₂ w (at0 0) pv pts).2) / c = r g := by
    rw [div_eq_iff hcz]
    simp only [b]
    rw [hfirst.1, hfirst.2]
    ring
  have hmsgs : at0 (r g) = readMsgs pr.sum r := by
    funext i p
    by_cases h : (i : ℕ) = 4 ∧ p = 0
    · have hi : i = 4 := Fin.ext h.1
      subst hi; rw [h.2]
      simp only [at0, if_pos (show ((4 : Fin 5) : ℕ) = 4 ∧ (0 : ℕ) = 0 from ⟨rfl, rfl⟩)]
      exact (readMsgs_first pr.sum hc r).symm
    · exact hat0 _ i p h
  rw [streamOf_lt r (show offset pr.sum 4 < N by omega)]
  simp only [hgu, hgg]
  refine Prod.ext ?_ rfl
  show readMsgs pr.sum r = at0 ((r u₀ * (pair₂ φ nd pr v l₂ w (at0 0) pv pts).1 - (r u₀ * (b r).1 - (b r).2) -
      (pair₂ φ nd pr v l₂ w (at0 0) pv pts).2) / c)
  rw [hm, hmsgs]

end Two
end Nunatak.Engine.Check
