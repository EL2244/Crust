import Stateless.Proof.Draw
import Stateless.Proof.Cover
/-! # The hidden nonce piece, given its rounding

Coverage holds at each coefficient of a nonce, and the coefficients do not interact. So, with the known pieces fixed, the
hidden nonce pieces that give a rounding `g` are mapped one to one onto the product of the windows by the representatives
of their remainders: there are exactly `q^1280` of them (`card_nonceFiber`), and a hidden piece drawn given its rounding is
uniform on them (`drawGiven_eq`). -/
noncomputable section
namespace Stateless
open Classical Finset Function Common
open Nunatak (NoncePiece repFrom)
open scoped BigOperators ENNReal

section Vector
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The hidden vectors whose rounding, with the known pieces of `X`, is `g` at every coefficient. -/
@[irreducible] def fiberOf (J : Party) (X : Party → ι → ZMod (8 * q)) (g : ι → ZMod 8) : Finset (ι → ZMod (8 * q)) :=
  univ.filter fun x => ∀ i, roundNonce (update (fun j => X j i) J (x i)) = g i

theorem mem_fiberOf (J : Party) (X : Party → ι → ZMod (8 * q)) (g : ι → ZMod 8) (x : ι → ZMod (8 * q)) :
    x ∈ fiberOf J X g ↔ ∀ i, roundNonce (update (fun j => X j i) J (x i)) = g i := by
  unfold fiberOf
  simp only [mem_filter, mem_univ, true_and]

/-- The fiber has exactly `q^n` points, one for each point of the product of the windows. -/
theorem card_fiberOf (J : Party) (X : Party → ι → ZMod (8 * q)) (g : ι → ZMod 8) :
    (fiberOf J X g).card = q ^ Fintype.card ι := by
  have h := fun i : ι => coversNonce J (fun j => X j i)
  dsimp only at h
  choose a _ _ hw hu using h
  let R (x : ι → ZMod (8 * q)) (i : ι) : ℤ := repFrom 8 (a i)
    ((∑ j, update (fun j => X j i) J (x i) j) - (q : ZMod (8 * q)) *
      ((roundNonce (update (fun j => X j i) J (x i))).val : ZMod (8 * q)))
  have lo (x : ι → ZMod (8 * q)) (i : ι) : a i ≤ R x i := by
    simp only [R]; unfold repFrom; omega
  have e : (fiberOf J X g).card = (Fintype.piFinset fun i => Ico (a i) (a i + q)).card := by
    refine Finset.card_bij (fun x _ => R x) ?_ ?_ ?_
    · intro x _
      simp only [Fintype.mem_piFinset, mem_Ico]
      exact fun i => ⟨lo x i, hw i (x i)⟩
    · intro x hx y hy hxy
      have gx := (mem_fiberOf J X g x).1 hx
      have gy := (mem_fiberOf J X g y).1 hy
      funext i
      exact (hu i (g i) (R x i) (lo x i) (hw i (x i))).unique ⟨gx i, rfl⟩ ⟨gy i, (congrFun hxy i).symm⟩
    · intro N hN
      have hN' : ∀ i, a i ≤ N i ∧ N i < a i + q := fun i => mem_Ico.1 (Fintype.mem_piFinset.1 hN i)
      choose x hx _ using fun i => hu i (g i) (N i) (hN' i).1 (hN' i).2
      exact ⟨x, (mem_fiberOf J X g x).2 fun i => (hx i).1, funext fun i => (hx i).2⟩
  rw [e, Fintype.card_piFinset]
  simp [Int.card_Ico]

end Vector

/-- At one coefficient, piece `J` of the nonce set to `x`. -/
theorem coef_update (X : Party → NoncePiece) (J : Party) (x : NoncePiece) (i : Fin (5 * 256)) :
    (fun j => update X J x j i) = update (fun j => X j i) J (x i) := by
  funext j
  by_cases h : j = J
  · subst h; simp
  · simp [h]

theorem gOf_update_iff (X : Party → NoncePiece) (J : Party) (x : NoncePiece) (g : Vec 5 (ZMod 8)) :
    gOf (update X J x) = g ↔ ∀ i, roundNonce (update (fun j => X j i) J (x i)) = g i := by
  simp only [funext_iff, gOf, coef_update]

/-- The hidden nonce pieces that give the rounding `g`. -/
abbrev nonceFiber (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8)) : Finset NoncePiece := fiberOf J X g

theorem mem_nonceFiber (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8)) (x : NoncePiece) :
    x ∈ nonceFiber J X g ↔ gOf (update X J x) = g := by
  rw [nonceFiber, mem_fiberOf, gOf_update_iff]

/-- **The fiber has exactly `q^1280` points.** -/
theorem card_nonceFiber (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8)) :
    (nonceFiber J X g).card = q ^ 1280 := by
  rw [nonceFiber, card_fiberOf, Fintype.card_fin]

theorem nonceFiber_nonempty (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8)) : (nonceFiber J X g).Nonempty := by
  rw [← Finset.card_pos, card_nonceFiber]
  positivity

/-- The fiber, as a filter. -/
theorem card_gFiber (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8)) :
    #{x : NoncePiece | gOf (update X J x) = g} = q ^ 1280 := by
  have e : ({x : NoncePiece | gOf (update X J x) = g} : Finset NoncePiece) = nonceFiber J X g := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_nonceFiber]
  rw [e, card_nonceFiber]

/-- **Given its rounding, the hidden nonce piece is uniform on the fiber.** -/
theorem drawGiven_eq (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8)) :
    drawGiven J X g = PMF.uniformOfFinset (nonceFiber J X g) (nonceFiber_nonempty J X g) := by
  have : Nonempty {x // x ∈ nonceFiber J X g} :=
    ⟨⟨(nonceFiber_nonempty J X g).choose, (nonceFiber_nonempty J X g).choose_spec⟩⟩
  have e : (fun x => gOf (update X J x) = g) = fun x => x ∈ nonceFiber J X g := by
    funext x
    exact propext (mem_nonceFiber J X g x).symm
  rw [drawGiven_given, e, Nunatak.given_unif_eq]
  convert Nunatak.unif_subtype_map (nonceFiber J X g) (nonceFiber_nonempty J X g)

end Stateless
