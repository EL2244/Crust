import Nunatak.Engine.Proof.Laws.Frame
/-! # Each coordinate of the view is uniform in its drawn values

For a fixed low part of the hidden piece, a coordinate of the nonce side reads the top part and the halves there, and what
the corrupt signer reads is uniform. For fixed pieces and a fixed nonce side, a coordinate of the commitment side reads
its value of `η` and the halves there, and `η` shifts the top bits of the index, so what the corrupt signer reads is
uniform too. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local Slot Shape)

variable {F : Field₂} {M : EtaMac}

/-- One coordinate is uniform when its input is, through a bijection, the top part of the honest signer's index and its
halves. -/
theorem coordView_unif_of {X : Type} [Fintype X] [Nonempty X] (T : Shape) (hT : T.Ok) (hwb : T.w < T.b) (i : Fin 2)
    (io : ℕ) (so : Nunatak.Adder.Seed T.n) (r t : ℕ → Bit) {lo : ℕ} (hlo : lo < 2 ^ T.b)
    (φ : X ≃ Fin (2 ^ (T.n - T.b)) × Nunatak.Adder.Seed T.n) (G : X → Reads T (decide (i = 1)) → Bit)
    (hG : ∀ x, G x = coordView T i io so r t (lo + 2 ^ T.b * (φ x).1.val) (φ x).2) :
    (unif X).map G = unif (Reads T (decide (i = 1)) → Bit) := by
  have h : G = (fun y : Fin (2 ^ (T.n - T.b)) × Nunatak.Adder.Seed T.n =>
      coordView T i io so r t (lo + 2 ^ T.b * y.1.val) y.2) ∘ φ := funext hG
  rw [h, ← PMF.map_comp, unif_map_equiv]
  exact coordView_unif T hT hwb i io so r t hlo

theorem shape_ok (s : Side) : s.shape.Ok := by
  cases s
  · exact ⟨Or.inr rfl, by decide, by decide⟩
  · exact ⟨Or.inr rfl, by decide, by decide⟩

theorem shape_w_lt_b (s : Side) : s.shape.w < s.shape.b := by cases s <;> decide

/-- The index of a point of `ℤ/8q` from its low part and its top part. -/
theorem index_symm (hSp : Facts.Split) (e : ZMod (8 * q) ≃ Fin q × Fin 8)
    (he : ∀ x, ((e x).1 : ℕ) = Facts.lowOf 8 x ∧ ((e x).2 : ℕ) = Facts.topOf 8 x) (ξ : Fin q) (α : Fin 8) :
    index 8 16 (e.symm (ξ, α)) = 2 ^ 16 * ξ.val / q + 2 ^ 16 * α.val ∧ 2 ^ 16 * ξ.val / q < 2 ^ 16 := by
  have h := he (e.symm (ξ, α))
  rw [e.apply_symm_apply] at h
  have hs := hSp.1 8 16 (e.symm (ξ, α))
  rw [← h.1, ← h.2] at hs
  exact hs

/-- The values of `ℤ/16` as the numbers below 16. -/
def zmodFin (n : ℕ) (h : 16 = n) : ZMod 16 ≃ Fin n := (show ZMod 16 ≃ Fin 16 from Equiv.refl _).trans (finCongr h)

theorem zmodFin_val (n : ℕ) (h : 16 = n) (z : ZMod 16) : (zmodFin n h z).val = z.val := rfl

namespace Setting
variable (S : Setting F M)

/-- The honest signer shares piece `A` or `B` with the dealer, never piece `C`. -/
theorem pieceOf_honest_ne : pieceOf S.honest ≠ 2 := by
  generalize S.honest = j
  revert j; decide

/-- **A coordinate of the nonce side is uniform** in its top part and halves. -/
theorem nonceView_unif (hSp : Facts.Split) (e : ZMod (8 * q) ≃ Fin q × Fin 8)
    (he : ∀ x, ((e x).1 : ℕ) = Facts.lowOf 8 x ∧ ((e x).2 : ℕ) = Facts.topOf 8 x) (f : Free)
    (t : List (Opening .commit)) (kc : NonceCoord S) :
    (unif (Fin 8 × Nunatak.Adder.Seed 19)).map (S.nonceView e f t kc) =
      unif (Reads (Side.shape .nonce) S.two → Bit) := by
  have h8 : 8 = 2 ^ ((Side.shape .nonce).n - (Side.shape .nonce).b) := by decide
  refine coordView_unif_of (Side.shape .nonce) (shape_ok _) (shape_w_lt_b _) S.i
    (S.ownIndex .nonce kc.1.1 kc.1.2) (S.ownHalves .nonce kc.1.1 kc.1.2) (S.rNonce kc.1.1 kc.1.2)
    (S.theirsAt t .nonce kc.1.1 kc.1.2) (lo := 2 ^ 16 * (f.1 kc.1.1 kc.1.2).val / q)
    (index_symm hSp e he (f.1 kc.1.1 kc.1.2) 0).2
    (Equiv.prodCongr (finCongr h8) (Equiv.refl _)) _ fun x => ?_
  unfold nonceView
  rw [(index_symm hSp e he (f.1 kc.1.1 kc.1.2) x.1).1]
  rfl

/-- **A coordinate of the commitment side is uniform** in its `η` and halves, for every value of the nonce side. -/
theorem commitView_unif (hSp : Facts.Split) (hM : Facts.Mod) (e : ZMod (8 * q) ≃ Fin q × Fin 8) (f : Free)
    (t : List (Opening .commit)) (r₁ : Fin cap × Fin 1280 → Fin 8 × Nunatak.Adder.Seed 19) (ac : CommitCoord S) :
    (unif (ZMod 16 × Nunatak.Adder.Seed 18)).map (S.commitView e f t r₁ ac) =
      unif (Reads (Side.shape .commit) S.two → Bit) := by
  have h16 : 16 = 2 ^ ((Side.shape .commit).n - (Side.shape .commit).b) := by decide
  generalize hx : noncePiece (S.hiddenSeed (build e 0 f (r₁, 0) : Hidden M)) S.sid S.rq.plan
    (S.rq.plan.placeOf ac.1.1.val) = x
  generalize hX : commitPoint S.A (pieceOf S.honest) 0 x (f.2 ac.1.1) ac.1.2 = X
  refine coordView_unif_of (Side.shape .commit) (shape_ok _) (shape_w_lt_b _) S.i
    (S.ownIndex .commit ac.1.1 ac.1.2) (S.ownHalves .commit ac.1.1 ac.1.2)
    (S.rAt (build e 0 f (r₁, 0) : Hidden M) t .commit ac.1.1 ac.1.2) (S.theirsAt t .commit ac.1.1 ac.1.2)
    (lo := 2 ^ 14 * Facts.lowOf 16 X / q) (hSp.1 16 14 X).2
    (Equiv.prodCongr ((Equiv.addLeft ((Facts.topOf 16 X : ℕ) : ZMod 16)).trans (zmodFin _ h16)) (Equiv.refl _)) _
    fun y => ?_
  have hl := hM.2.2.2.2.2.1 S.A (pieceOf S.honest) 0 x (f.2 ac.1.1) (fun _ => y.1) ac.1.2 S.pieceOf_honest_ne
  have hi : commitIndex S.A (pieceOf S.honest) 0 x (f.2 ac.1.1) (fun _ => y.1) ac.1.2 =
      S.commitIdx e f r₁ ac.1.1 ac.1.2 y.1 := by
    unfold commitIndex commitIdx
    rw [if_neg S.pieceOf_honest_ne, hx]
  rw [hi, hX, hM.2.2.2.2.2.2] at hl
  unfold commitView
  exact coordView_lowEq hM (Side.shape .commit) (shape_ok _) S.i _ _ _ _ y.2 hl
end Setting
end Nunatak.Engine.Laws
