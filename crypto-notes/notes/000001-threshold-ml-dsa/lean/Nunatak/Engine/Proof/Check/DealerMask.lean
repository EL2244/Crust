import Nunatak.Engine.Proof.Check.HidesTwo
/-! # The prover's draws as a mask, on a stream of any length

For fixed weights and points, one bijection of the draws of `ST₁` turns the honest prover's five levels into the values
at their places and `V₁`'s first entry `û` into the value at the place of `pu`. The stream may be longer than the proof
needs. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Common

variable {E K : Type} [Field E] [Fintype E] [CommRing K]

theorem exists_mask (φ : K →+* E) (nd : ℕ → E) (hnd : Set.InjOn nd (Set.Iio (2 ^ 16))) (pr : List ℕ)
    (hfit : Fits pr.sum) (u v l₁ l₂ : ℕ → K) (w : ℕ → E) (pv : E) (pts : Fin 5 → E) (hz : ¬ IsNode nd (pts 4))
    {N : ℕ} (hN : draws pr.sum ≤ N) :
    ∃ e : (Fin N → E) ≃ (Fin N → E), ∀ r,
      readMsgs pr.sum (e r) = level φ nd pr u v l₁ l₂ w (streamOf r) pv pts ∧
      streamOf (e r) (offset pr.sum 4) = (pair₁ φ nd pr u l₁ w (streamOf r) pts).1 := by
  have hL := width_pos pr.sum 4
  have hW4 : 2 * width pr.sum 4 < 2 ^ 16 := hfit 4 (by simp)
  have hc4 := count_four pr.sum
  have hlt := off4_lt pr.sum (by omega)
  have hu : offset pr.sum 4 < N := by omega
  set u₀ : Fin N := ⟨offset pr.sum 4, hu⟩ with hu₀
  set A := lag nd 0 (width pr.sum 4) 0 (pts 4)
  have hA : A ≠ 0 := lag_zero_ne nd hnd (by omega) hz
  set B := takeAt nd 0 (width pr.sum 4) (ext 0 (vecAt φ nd pr (fun s => w (rel pr s)) u pts 4).1) (pts 4)
  let valAt : ℕ → E → E := fun j x => value φ nd pr u v w (fun _ => x) pv pts (lvl pr.sum j)
    (nd (nodeAt pr.sum (lvl pr.sum j) (posIn pr.sum j)))
  let σ : (Fin N → E) → (Fin N → E) := fun r j => if j = u₀ then A * r u₀ + B else valAt j (r u₀) - r j
  have hsu : ∀ r : Fin N → E, streamOf r (offset pr.sum 4) = r u₀ := fun r => streamOf_lt r hu
  have hmsg : ∀ r : Fin N → E, readMsgs pr.sum (σ r) = level φ nd pr u v l₁ l₂ w (streamOf r) pv pts := by
    intro r; funext i p
    simp only [readMsgs, level]
    by_cases hp : p < count pr.sum i
    · rw [if_pos hp, if_pos hp]
      obtain ⟨h1, h2, -⟩ := place_lt pr.sum i p i.isLt hp
      have h1' : place pr.sum i p < N := by omega
      show streamOf (σ r) (place pr.sum i p) = value φ nd pr u v w (streamOf r) pv pts i (nd (nodeAt pr.sum i p)) -
        streamOf r (place pr.sum i p)
      rw [streamOf_lt _ h1', streamOf_lt r h1']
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
  refine ⟨Equiv.ofBijective σ hinj.bijective_of_finite, fun r => ⟨hmsg r, ?_⟩⟩
  show streamOf (σ r) (offset pr.sum 4) = _
  rw [hsu, hσu, pair₁_fst, hsu]

end Nunatak.Engine.Check
