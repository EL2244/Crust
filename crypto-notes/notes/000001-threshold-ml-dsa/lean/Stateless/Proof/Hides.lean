import Stateless.Statement.Attempt
import Nunatak.Proof.CoverFiber
/-! # The early part of a view hides the nonce

The proof of `Hides` (Lemma 4, first part). With a uniform vector `b` in place of the lacking piece's `A m_J - m'_J` and a
uniform dither `u'_J`, the lacking piece of the commitment, `X'_J = 16 (A ⌊X_J/8⌋ - b mod q) + u'_J`, runs once over `ℤ/16q`.
By coverage the rounding `w₁` and the sum of the five summands modulo `q` fix `X'_J`, and `ψ'` is that sum less a shift
that `w₁` fixes. So the map from `(b, u'_J)` to `(w₁, ψ')` is one to one between sets of the same size, and a uniform draw gives
a uniform pair, whatever the four pieces of the nonce. -/
noncomputable section
namespace Stateless
open Classical Finset Function Common
open Nunatak (NoncePiece View cOf top unif_map_inj)
open scoped BigOperators ENNReal

/-- The lacking piece of the commitment fixes `b` and the dither. -/
theorem x'Of_inj {A : Mat} {x : NoncePiece} {b b' : Vec 6 Fq} {u u' : Vec 6 (Fin 16)} (h : x'Of A x b u = x'Of A x b' u') :
    b = b' ∧ u = u' := by
  have hk : ∀ k, ((A.app (modq (top x)) - b) k).val = ((A.app (modq (top x)) - b') k).val ∧ (u k : ℕ) = u' k := by
    intro k
    have e := congrFun h k
    simp only [x'Of] at e
    have e2 : ((16 * ((A.app (modq (top x)) - b) k).val + (u k : ℕ) : ℕ) : ZMod (16 * q)) =
        ((16 * ((A.app (modq (top x)) - b') k).val + (u' k : ℕ) : ℕ) : ZMod (16 * q)) := by
      push_cast
      linear_combination e
    have v := congrArg ZMod.val e2
    have h1 := ((A.app (modq (top x)) - b) k).val_lt
    have h2 := ((A.app (modq (top x)) - b') k).val_lt
    have h3 := (u k).isLt
    have h4 := (u' k).isLt
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at v
    omega
  refine ⟨funext fun k => ?_, funext fun k => Fin.ext (hk k).2⟩
  have := ZMod.val_injective _ (hk k).1
  simp only [Pi.sub_apply] at this
  linear_combination -this

/-- Setting the lacking `b` and dither sets the lacking piece of the commitment, at each coefficient. -/
theorem x'_update (A : Mat) (X : Party → NoncePiece) (b : Party → Vec 6 Fq) (u : Party → Vec 6 (Fin 16)) (J : Party)
    (b' : Vec 6 Fq) (u' : Vec 6 (Fin 16)) (k : Fin (6 * 256)) :
    (fun j => x'Of A (X j) (update b J b' j) (update u J u' j) k) =
      update (fun j => x'Of A (X j) (b j) (u j) k) J (x'Of A (X J) b' u' k) := by
  funext j
  by_cases h : j = J
  · subst h; simp
  · simp [h]

theorem card_draw : Fintype.card (Vec 6 Fq × Vec 6 (Fin 16)) = Fintype.card (Vec 6 (ZMod 16) × Vec 6 Fq) := by
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact Nat.mul_comm _ _

section Hidden
/- The rounding of `w` and the sum of the pieces modulo `q` fix the lacking piece (coverage, in `Proof.Cover`). -/
variable (hw : ∀ (J : Party) (x0 : ZMod (16 * q)) (X : Party → ZMod (16 * q)) {x y : ZMod (16 * q)},
  roundW x0 (update X J x) = roundW x0 (update X J y) →
    ∑ j, ((update X J x j).val : Fq) = ∑ j, ((update X J y j).val : Fq) → x = y)
include hw

/-- **The lacking draw is fixed by `(w₁, ψ')`.** -/
theorem early_inj (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (X : Party → NoncePiece)
    (P : Party → AttemptPiece) (mu : Bytes) :
    Injective fun bu : Vec 6 Fq × Vec 6 (Fin 16) =>
      ((viewOn H A s J X P mu bu.1 bu.2).1, (viewOn H A s J X P mu bu.1 bu.2).2.1) := by
  intro bu bu' h
  simp only [viewOn, viewOf, Prod.mk.injEq] at h
  obtain ⟨hr, hp⟩ := h
  rw [hr] at hp
  set b := fun j => maskImage A (P j)
  set u := fun j => (P j).2.2
  have hJ : x'Of A (X J) bu.1 bu.2 = x'Of A (X J) bu'.1 bu'.2 := by
    funext k
    have r := congrFun hr k
    have p := congrFun hp k
    have e1 := x'_update A X b u J bu.1 bu.2 k
    have e2 := x'_update A X b u J bu'.1 bu'.2 k
    have s1 : ∀ j, x'Of A (X j) (update b J bu.1 j) (update u J bu.2 j) k =
        update (fun j => x'Of A (X j) (b j) (u j) k) J (x'Of A (X J) bu.1 bu.2 k) j := fun j => congrFun e1 j
    have s2 : ∀ j, x'Of A (X j) (update b J bu'.1 j) (update u J bu'.2 j) k =
        update (fun j => x'Of A (X j) (b j) (u j) k) J (x'Of A (X J) bu'.1 bu'.2 k) j := fun j => congrFun e2 j
    rw [e1, e2] at r
    simp only [s1, s2] at p
    refine hw J _ _ r ?_
    linear_combination p
  obtain ⟨h1, h2⟩ := x'Of_inj hJ
  exact Prod.ext h1 h2

/-- **The early part hides the nonce**, from coverage of `w`. -/
theorem hides_of : Hides := by
  intro H A s J X P mu
  exact unif_map_inj (early_inj hw H A s J X P mu) card_draw
end Hidden
end Stateless
