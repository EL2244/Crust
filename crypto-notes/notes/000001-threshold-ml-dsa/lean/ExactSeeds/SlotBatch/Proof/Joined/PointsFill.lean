import ExactSeeds.SlotBatch.Proof.Joined.Rel
import SeedEngine.Proof.SharingTools
/-! # Points of the engine as points of runs -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)
open SeedEngine (Points)
open Prep.Design (outWire program)

theorem equiv_inverse {R R' : Type} [CommRing R] [CommRing R'] (e : R ≃+* R') (x : R) :
    e (Ring.inverse x) = Ring.inverse (e x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [Ring.inverse_unit, show e u = (Units.map (e : R →* R') u : R') from rfl, Ring.inverse_unit]
    rfl
  · rw [Ring.inverse_non_unit _ hx, map_zero, Ring.inverse_non_unit]
    exact fun h => hx (by simpa using h.map e.symm)

/-- An isomorphism of rings that keeps points keeps the points that a value and `f` points fix. -/
theorem equiv_fill {H H' R R' : Type} [CommRing R] [CommRing R'] (e : R ≃+* R') (g : H' ≃ H) (π : Points H R)
    (π' : Points H' R') (hx : ∀ j, e (π.x (g j)) = π'.x j) (B : Finset H') (a v : R) (y : H → R) (j : H') :
    e (π.fill a (B.map g.toEmbedding) v y (g j)) = π'.fill (e a) B (e v) (fun l => e (y (g l))) j := by
  have erase (l : H') : (B.map g.toEmbedding).erase (g l) = (B.erase l).map g.toEmbedding := by
    ext z
    obtain ⟨z, rfl⟩ := g.surjective z
    simp
  simp only [Points.fill, Points.phi, sum_map, Equiv.coe_toEmbedding, erase, prod_map, map_add, map_mul, map_sum, map_prod,
    map_sub, equiv_inverse, hx, map_zero]

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}
/-- A sharing of an output stands in the slot of its name. -/
theorem out_eq {N : ℕ} {D : Prep.Design N} (y : D.Order) (s : Prep.Ring) (x : Prep.Out D.n) (t : D.base.σ) :
    (program y).out s (x, t) =
      if y.slots.holds x t then (outWire y s x).map fun w => ⟨inSlot (G := D.setting) t w, some x, ∅⟩ else none := by
  show Option.map _ (if y.slots.holds x t then _ else none) = _
  split_ifs
  · cases outWire y s x <;> rfl
  · rfl

/-- The point of a holder on a sharing of an output, read as a point of runs. -/
theorem into_fill {A : Mat} {C : Finset G.H} {k : ℕ} (F : J.Fits A C k) (c : Rg) (n : G.Sl) (v : (J.E.kind (ring c)).P)
    (y : J.E.H → (J.E.kind (ring c)).P) (i : G.H) :
    J.into c ((J.E.kind (ring c)).pts.fill ((J.E.kind (ring c)).slot (J.slot n)) J.E.plus.1 v y (J.holder i)) =
      (G.pts c).fill ((G.slots c).a n) G.plus.1 (J.into c v) (fun l => J.into c (y (J.holder l))) i := by
  rw [F.sets.2.2]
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
theorem batch_on (φ : ℕ → ℕ) : ∀ (c : Rg) (w : Wire c), Wire.batch c (onWire φ c w) = (Wire.batch c w).map φ
  | .two, w => by cases w <;> rfl
  | .short, w => by cases w <;> rfl
  | .long, w => by cases w <;> rfl
theorem below_eq {n l : ℕ} (h : l < n) : Setup.below n l = some ⟨l, h⟩ := dif_pos h
theorem bitOf_eq (w : ZMod 16) (i : Fin 4) : SlotRuns.bitOf w i = Lines.bit w.val i := by
  revert w i; decide
theorem into_bit (v : ZMod 2) : J.into .two ((J.E.kind (ring .two)).up v) = G.up .two v :=
  RingHom.congr_fun (RingHom.ext_zmod ((J.bits : J.D.base.E →+* G.E).comp (ZMod.castHom (dvd_refl 2) J.D.base.E)) G.bit) v
end ExactSeeds.SlotBatch.Joined.Proof
