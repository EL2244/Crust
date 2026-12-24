import Refine.MoulinLines.Proof.Good
import Refine.MoulinLines.Proof.Transfer
/-! # The bounds hold on the code's own inputs -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

section
variable {M : Profile} {first : Fin 3 → M.Line}
/-- The public signs are bits of the bytes at distinct places. -/
theorem Good.public_splits (G : Good M first) : Splits fun y : Fin (publicBytes M) → Fin 256 => publicOf M (.ofFn y) := by
  let ι (p : M.Line × Fin M.length) : Fin (publicBytes M) × Fin 8 :=
    (⟨bitNo M p.1 p.2 / 8, by have := G.bits_apart.2 p.1 p.2; omega⟩, ⟨bitNo M p.1 p.2 % 8, by omega⟩)
  have hι : ι.Injective := fun p p' h => G.bits_apart.1 (by
    simp only [ι, Prod.mk.injEq, Fin.mk.injEq] at h
    show bitNo M p.1 p.2 = bitNo M p'.1 p'.2
    omega)
  have h := (Splits.of_bijective (Equiv.curry ..).bijective).comp ((Splits.restrict Bool hι).comp
    ((Splits.of_bijective (Equiv.curry ..).symm.bijective).comp (Splits.byte.pi _)))
  convert h using 2 with y
  funext l k
  have : bitNo M l k / 8 < publicBytes M := (ι (l, k)).1.isLt
  simp [publicOf, bitOf, ι, this]

variable (M)
/-- The place of each secret sign of the model in a list with an outer sign for each line. -/
def placeOf : M.Point ⊕ M.Line ⊕ M.Line ⊕ M.Line → Fin (outerAt M + M.lines)
  | .inl p => ⟨pointNo M p, by have := points_apart.2 p; unfold outerAt; omega⟩
  | .inr (.inl l) => ⟨pointCount M + l, by unfold outerAt; omega⟩
  | .inr (.inr (.inl l)) => ⟨pointCount M + M.lines + l, by unfold outerAt; omega⟩
  | .inr (.inr (.inr l)) => ⟨outerAt M + l, by omega⟩
theorem placeOf_injective : (placeOf M).Injective := by
  have lt := (points_apart (M := M)).2
  rintro (p | l | l | l) (p' | l' | l' | l') h <;> simp only [placeOf, Fin.mk.injEq] at h
  · rw [points_apart.1 h]
  all_goals
    have : outerAt M = pointCount M + 2 * M.lines := rfl
    first | (have := lt p; omega) | (have := lt p'; omega) | omega | rw [show l = l' from Fin.ext (by omega)]
/-- The secret signs of the model from the long list, and the list of the code as its first part. -/
def fromList (b : Fin (outerAt M + M.lines) → Bool) : M.Secret :=
  (fun p => b (placeOf M (.inl p)), fun l => b (placeOf M (.inr (.inl l))), fun l => b (placeOf M (.inr (.inr (.inl l)))),
    fun l => b (placeOf M (.inr (.inr (.inr l)))))
def cut (b : Fin (outerAt M + M.lines) → Bool) : Signs M := fun t => b (t.castLE (Nat.add_le_add_left M.fits _))
theorem fromList_splits : Splits (fromList M) :=
  (Splits.of_bijective ((Equiv.sumArrowEquivProdArrow ..).trans ((Equiv.refl _).prodCongr
    ((Equiv.sumArrowEquivProdArrow ..).trans ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow ..))))).bijective).comp
    (Splits.restrict Bool (placeOf_injective M))
theorem cut_splits : Splits (cut M) := Splits.restrict Bool (Fin.castLE_injective _)
/-- The nonce reads no outer sign past the coordinates. -/
theorem nonce_cut (A : M.Public) (b) : Profile.nonce A (secretOf M (cut M b)) = Profile.nonce A (fromList M b) := by
  have lt := (points_apart (M := M)).2
  have h1 : (secretOf M (cut M b)).1 = (fromList M b).1 :=
    funext fun p => dif_pos (by have := lt p; unfold outerAt; omega)
  have h2 : (secretOf M (cut M b)).2.1 = (fromList M b).2.1 := funext fun l => dif_pos (by unfold outerAt; omega)
  have h3 : (secretOf M (cut M b)).2.2.1 = (fromList M b).2.2.1 := funext fun l => dif_pos (by unfold outerAt; omega)
  have h4 (v : M.Line) (hv : v.val < 2816 * M.attempts) :
      Profile.mixed A (secretOf M (cut M b)) v = Profile.mixed A (fromList M b) v := by
    have : (secretOf M (cut M b)).2.2.2 v = (fromList M b).2.2.2 v := dif_pos (by omega)
    simp only [Profile.mixed, Profile.value, Profile.read, h1, h2, h3, this]
  exact funext fun j => Prod.ext (funext fun k => h4 _ (by dsimp only; omega)) (funext fun k => h4 _ (by dsimp only; omega))
end

open Transfer in
theorem carried {M first N} (G : Good M first) (hN : N.nonce = Profile.nonce) : Carried M N := fun _ _ _ _ h => by
  have e : pull (pull N id (secretOf M)) id (cut M) = pull N id (fromList M) := by
    simp only [pull, hN, id, nonce_cut]
  exact bounded_public _ _ G.public_splits
    ((bounded_secret _ _ (cut_splits M)).1 (e ▸ (bounded_secret _ _ (fromList_splits M)).2 h))
end Refine.MoulinLines
