import ExactSeeds.Robust.Proof.Join.RelRules
import ExactSeeds.SlotBatch.Proof.Joined.PointsBook
/-! # Points of the engine as points of runs -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.TruePoints
open Classical Finset Function Common Setup
open Shares (Rg Wire)
open SlotBatch.Joined.Proof (equiv_fill)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}
theorem plus_eq {A : Mat} (F : J.Fits A) : J.E.plus.1 = G.plus.1.map J.holder.toEmbedding := by
  rw [F.sets.2.2.1, F.sets.2.2.2]
/-- The point of a holder on a sharing of an output, read as a point of runs. -/
theorem into_fill {A : Mat} (F : J.Fits A) (c : Rg) (n : G.Sl) (v : (J.E.kind (ring c)).P)
    (y : J.E.H → (J.E.kind (ring c)).P) (i : G.H) :
    J.into c ((J.E.kind (ring c)).pts.fill ((J.E.kind (ring c)).slot (J.slot n)) J.E.plus.1 v y (J.holder i)) =
      (G.pts c).fill ((G.slots c).a n) G.plus.1 (J.into c v) (fun l => J.into c (y (J.holder l))) i := by
  rw [plus_eq F]
  cases c
  · rw [show (G.slots .two).a n = J.bits (J.E.slotE (J.slot n)) from (F.stands n).1.symm]
    exact equiv_fill J.bits J.holder _ _ (fun j => (F.points j).1) _ _ v y i
  · rw [show (G.slots .short).a n = J.D.toP.symm (J.E.slotQ J.D.small (J.slot n)) from
      (J.D.toP.symm_apply_eq.2 (F.stands n).2.1).symm]
    exact equiv_fill J.D.toP.symm J.holder _ _ (fun j => (J.D.toP.symm_apply_eq).2 (F.points j).2.1) _ _ v y i
  · rw [show (G.slots .long).a n = J.D.toQ.symm (J.E.slotQ J.D.large (J.slot n)) from
      (J.D.toQ.symm_apply_eq.2 (F.stands n).2.2).symm]
    exact equiv_fill J.D.toQ.symm J.holder _ _ (fun j => (J.D.toQ.symm_apply_eq).2 (F.points j).2.2) _ _ v y i

theorem address_on (φ : ℕ → ℕ) : ∀ (c : Rg) (w : Wire c), J.address c (onWire φ c w) = J.address c w
  | .two, w => by cases w <;> rfl
  | .short, w => by cases w <;> rfl
  | .long, w => by cases w <;> rfl
theorem batch_on (φ : ℕ → ℕ) : ∀ (c : Rg) (w : Wire c), Shares.Wire.batch c (onWire φ c w) = (Shares.Wire.batch c w).map φ
  | .two, w => by cases w <;> rfl
  | .short, w => by cases w <;> rfl
  | .long, w => by cases w <;> rfl
theorem key_on {c : Rg} {v : Wire c} (φ : ℕ → ℕ) (e : Shares.Wire.batch c v = none) : onWire φ c v = v := by
  cases c <;> cases v <;> simp only [Shares.Wire.batch, reduceCtorEq] at e <;> rfl
theorem below_eq {n l : ℕ} (h : l < n) : Setup.below n l = some ⟨l, h⟩ := dif_pos h
theorem bitOf_eq (w : ZMod 16) (i : Fin 4) : Shares.bitOf w i = Lines.bit w.val i := by
  revert w i; decide
theorem into_bit (v : ZMod 2) : J.into .two ((J.E.kind (ring .two)).up v) = G.up .two v :=
  RingHom.congr_fun (RingHom.ext_zmod ((J.bits : J.D.base.E →+* G.E).comp (ZMod.castHom (dvd_refl 2) J.D.base.E)) G.bit) v
end ExactSeeds.Robust.Join.Proof.TruePoints
