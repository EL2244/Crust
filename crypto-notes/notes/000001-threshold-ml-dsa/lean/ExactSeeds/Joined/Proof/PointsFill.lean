import ExactSeeds.Joined.Proof.Rel
import SeedEngine.Proof.SharingTools
/-! # Points of the engine as points of runs -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Setup
open Shares (Engine Rg Wire)
open SeedEngine (Points)
open Prep.Design (outWire program linear rows given partWire bitWire drawnWire)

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
    (π' : Points H' R') (hx : ∀ j, e (π.x (g j)) = π'.x j) (B : Finset H') (v : R) (y : H → R) (j : H') :
    e (π.fill 0 (B.map g.toEmbedding) v y (g j)) = π'.fill 0 B (e v) (fun l => e (y (g l))) j := by
  have erase (l : H') : (B.map g.toEmbedding).erase (g l) = (B.erase l).map g.toEmbedding := by
    ext z
    obtain ⟨z, rfl⟩ := g.surjective z
    simp
  simp only [Points.fill, Points.phi, sum_map, Equiv.coe_toEmbedding, erase, prod_map, map_add, map_mul, map_sum, map_prod,
    map_sub, equiv_inverse, hx, map_zero]

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}
theorem linear_slot {N : ℕ} {D : Prep.Design N} {k : SeedEngine.Kind D.base.H D.base.σ} {α : Type} [Fintype α]
    (w : α → D.setting.Wire k) (c : D.setting.Replies → α → k.W) (z : D.setting.Replies → k.W)
    (hw : ∀ a, (w a).slot = D.base.base) : (linear w c z).slot = D.base.base := by
  unfold linear
  cases (univ : Finset α).toList with
  | nil => rfl
  | cons a l => exact hw a
theorem rows_slot {N : ℕ} {D : Prep.Design N} (y : D.Order) (s c z) : (rows y s c z).slot = D.base.base :=
  linear_slot _ _ _ fun _ => rfl
/-- All outputs lie in the first slot. -/
theorem out_slot {N : ℕ} {D : Prep.Design N} (y : D.Order) :
    ∀ (s : Prep.Ring) (x : Prep.Out D.n) w, outWire y s x = some w → w.slot = D.base.base := by
  have bits (ρ x) : (bitWire y ρ x).slot = D.base.base := linear_slot _ _ _ fun a => by
    rcases a with ⟨_ | _, _⟩ <;> rfl
  have power (u l e) : (Prep.Design.powerWire y u l e).slot = D.base.base := by
    unfold Prep.Design.powerWire
    split_ifs
    exacts [rfl, rows_slot .., rfl]
  intro s x w hw
  replace hw := (Option.ite_none_right_eq_some.1 hw).2
  cases s <;> cases x <;> simp only [Prep.Design.outForm, Option.some.injEq, reduceCtorEq] at hw
  case bit.w1 | bit.table | bit.lam => exact hw ▸ bits _ _
  case large.part b i t => cases b <;> simp only [Option.some.injEq] at hw <;> exact hw ▸ rows_slot ..
  case large.gate l =>
    split_ifs at hw
    exact Option.some.inj hw ▸ rfl
  case small.vector => exact hw ▸ linear_slot _ _ _ fun _ => power ..
  case small.zeta => exact hw ▸ rows_slot ..

/-- The point of a holder on an output, read as a point of runs. -/
theorem into_fill {A : Mat} {C : Finset G.H} {k : ℕ} (F : J.Fits A C k) (c : Rg) (v : (J.E.kind (ring c)).P)
    (y : J.E.H → (J.E.kind (ring c)).P) (i : G.H) :
    J.into c ((J.E.kind (ring c)).pts.fill ((J.E.kind (ring c)).slot J.E.base) J.E.plus.1 v y (J.holder i)) =
      (G.pts c).fill 0 G.plus.1 (J.into c v) (fun l => J.into c (y (J.holder l))) i := by
  rw [F.sets.2.2]
  cases c
  · rw [show (J.E.kind (ring .two)).slot J.E.base = 0 from F.zero.1]
    exact equiv_fill J.bits J.holder _ _ (fun j => (F.points j).1) _ v y i
  · rw [show (J.E.kind (ring .short)).slot J.E.base = 0 from F.zero.2.1]
    exact equiv_fill J.D.toP.symm J.holder _ _ (fun j => (J.D.toP.symm_apply_eq).2 (F.points j).2.1) _ v y i
  · rw [show (J.E.kind (ring .long)).slot J.E.base = 0 from F.zero.2.2]
    exact equiv_fill J.D.toQ.symm J.holder _ _ (fun j => (J.D.toQ.symm_apply_eq).2 (F.points j).2.2) _ v y i

theorem address_on (φ : ℕ → ℕ) : ∀ (c : Rg) (w : Wire c), J.address c (onWire φ c w) = J.address c w
  | .two, w => by cases w <;> rfl
  | .short, w => by cases w <;> rfl
  | .long, w => by cases w <;> rfl
theorem batch_on (φ : ℕ → ℕ) : ∀ (c : Rg) (w : Wire c), Wire.batch c (onWire φ c w) = (Wire.batch c w).map φ
  | .two, w => by cases w <;> rfl
  | .short, w => by cases w <;> rfl
  | .long, w => by cases w <;> rfl
theorem below_eq {n l : ℕ} (h : l < n) : Setup.below n l = some ⟨l, h⟩ := dif_pos h
theorem bitOf_eq (w : ZMod 16) (i : Fin 4) : Shares.bitOf w i = Lines.bit w.val i := by
  revert w i; decide
theorem into_bit (v : ZMod 2) : J.into .two ((J.E.kind (ring .two)).up v) = G.up .two v :=
  RingHom.congr_fun (RingHom.ext_zmod ((J.bits : J.D.base.E →+* G.E).comp (ZMod.castHom (dvd_refl 2) J.D.base.E)) G.bit) v
end ExactSeeds.Joined.Proof
