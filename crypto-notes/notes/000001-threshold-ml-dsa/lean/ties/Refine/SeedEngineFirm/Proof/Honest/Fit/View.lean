import Refine.SeedEngineFirm.Statement.HonestFit
import Refine.SeedEngineFirm.Proof.Fit.Calls
/-! # One reading for all rings of points -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Fit
open Aeneas Aeneas.Std Rust seed_engine Finset Polynomial Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof.Fit
variable {t : keys.Terms} {ring : program.Ring}

/-- The ring R in which the vectors of a ring are read, and the map ρ that reads weights in it. -/
structure View (t : keys.Terms) (ring : program.Ring) (R : Type) [CommRing R] where
  ρ : Weights → R
  val : Vec → List R
  wrap : List R → Vec
  mul : ∀ a b, ρ (a * b) = ρ a * ρ b
  sub : ∀ a b, ρ (a - b) = ρ a - ρ b
  inv : ∀ a, ρ a⁻¹ = Ring.inverse (ρ a)
  pow : ∀ a (d : ℕ), ρ (a ^ d) = ρ a ^ d
  prod : ∀ U f, ρ (prodOn U f) = ∏ u ∈ U, ρ (f u)
  apart : Apart (fun l => ρ (holderAt (degreeOf t) l)) (range t.n.val)
  lie : ∀ c S y, Lie t ring c S y ↔ SeedEngineFirm.OnCurve (fun l => ρ (holderAt (degreeOf t) l)) t.f.val c S fun l => val (y l)
  comb : ∀ (ι : Type) c (I : Finset ι) w y, combine ring c I w y = wrap ((List.range c).map fun i => ∑ j ∈ I, ρ (w j) * (val (y j)).getD i 0)
  zero : ∀ c, Vec.zero ring c = wrap (List.replicate c 0)
  back : ∀ l, val (wrap l) = l
  phis : ∀ j U, ρ (phis t 0 j U) = phi (fun l => ρ (holderAt (degreeOf t) l)) (ρ (slotAt t 0)) U j
  weights : ring ≠ .Large → ring ≠ .Large6 → ∀ P j s,
    ρ (weightsAt t P j s) = weight (fun l => ρ (holderAt (degreeOf t) l)) (ρ (slotAt t s)) P j

theorem map_inverse {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (ι : ZMod p →+* R) (y : ZMod p) :
    ι (Ring.inverse y) = Ring.inverse (ι y) := by
  by_cases h : y = 0
  · simp [h]
  · exact map_unit_inverse _ (Ne.isUnit h)

section
variable (h : Valid t)
def viewK (hr : ring = .K ∨ ring = .Bit) : View t ring K := ⟨(·.k), Vec.ks, .k, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
  apart_E h, by rcases hr with rfl | rfl <;> exact fun _ _ _ => .rfl, by rcases hr with rfl | rfl <;> exact fun _ _ _ _ _ => rfl,
  by rcases hr with rfl | rfl <;> exact fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
def viewQ : View t .Residue Fq := ⟨(·.q), Vec.qs, .q, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
  apart_nat (by decide) (sizes h).1, fun _ _ _ => .rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
def viewS : View t .Short Fs := ⟨(·.s), Vec.ss, .ten, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
  apart_nat (by decide) (sizes h).1, fun _ _ _ => .rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
def viewG : View t .Large Large.Fp := ⟨(·.g), Vec.larges, .large, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
  apart_nat (by decide) (sizes h).1, fun _ _ _ => .rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
  fun _ _ => by simp only [slotAt, Nat.cast_zero, neg_zero]; rfl, fun c => absurd rfl c⟩
def viewZ {n : Usize} (h1 : 1 ≤ n.val) (hr : ring = .Z n ∨ ring = .L n) : View t ring (Lam n.val) := ⟨(·.l n.val), Vec.ls n.val, .two n.val,
  fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
  apart_Z h h1, by rcases hr with rfl | rfl <;> exact fun _ _ _ => .rfl, by rcases hr with rfl | rfl <;> exact fun _ _ _ _ _ => rfl,
  by rcases hr with rfl | rfl <;> exact fun _ => rfl, map_readAt_self, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
/-- A view on residues, carried to a ring over them. -/
def View.over {p : ℕ} [Fact p.Prime] {low : program.Ring} (V : View t low (ZMod p)) {R : Type} [CommRing R] (ι : ZMod p →+* R) (val : Vec → List R)
    (wrap : List R → Vec) (lie : ∀ c S y, Lie t ring c S y ↔
      SeedEngineFirm.OnCurve (fun l => ι (V.ρ (holderAt (degreeOf t) l))) t.f.val c S fun l => val (y l))
    (comb : ∀ (κ : Type) c (I : Finset κ) w y, combine ring c I w y =
      wrap ((List.range c).map fun i => ∑ j ∈ I, ι (V.ρ (w j)) * (val (y j)).getD i 0))
    (zero : ∀ c, Vec.zero ring c = wrap (List.replicate c 0)) (back : ∀ l, val (wrap l) = l)
    (hr : ring ≠ .Large6 → low ≠ .Large ∧ low ≠ .Large6) : View t ring R where
  ρ w := ι (V.ρ w)
  val := val
  wrap := wrap
  mul a b := by rw [V.mul, map_mul]
  sub a b := by rw [V.sub, map_sub]
  inv a := by rw [V.inv, map_inverse]
  pow a d := by rw [V.pow, map_pow]
  prod U f := by rw [V.prod, map_prod]
  apart := V.apart.map ι fun _ => rfl
  lie := lie
  comb := comb
  zero := zero
  back := back
  phis j U := by simp only [V.phis, phi, map_prod, map_mul, map_sub, map_inverse]
  weights _ c P j s := by simp only [V.weights (hr c).1 (hr c).2, weight, map_prod, map_mul, map_sub, map_inverse]
def viewF : View t .F F := (viewQ h).over (AdjoinRoot.of _) Vec.fs .f (fun _ _ _ => .rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  fun _ => ⟨nofun, nofun⟩
def viewP : View t .P26 P26 := (viewS h).over (AdjoinRoot.of _) Vec.ts .p26 (fun _ _ _ => .rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  fun _ => ⟨nofun, nofun⟩
def viewSix : View t .Large6 Large.Six := (viewG h).over (AdjoinRoot.of _) Vec.large6s .large6 (fun _ _ _ => .rfl) (fun _ _ _ _ _ => rfl)
  (fun _ => rfl) (fun _ => rfl) fun c => absurd rfl c
end

/-- The rings that have a view. -/
def Viewed (ring : program.Ring) : Prop := Served ring ∧ ∀ n, ring = .Z n ∨ ring = .L n → 1 ≤ n.val
theorem exists_view (h : Valid t) (hr : Viewed ring) : ∃ (R : Type) (_ : CommRing R), Nonempty (View t ring R) := by
  cases ring
  case P => exact absurd rfl hr.1.1
  case Six => exact absurd rfl hr.1.2
  case Z n => exact ⟨_, _, ⟨viewZ h (hr.2 n (.inl rfl)) (.inl rfl)⟩⟩
  case L n => exact ⟨_, _, ⟨viewZ h (hr.2 n (.inr rfl)) (.inr rfl)⟩⟩
  case Bit => exact ⟨_, _, ⟨viewK h (.inr rfl)⟩⟩
  case K => exact ⟨_, _, ⟨viewK h (.inl rfl)⟩⟩
  case Residue => exact ⟨_, _, ⟨viewQ h⟩⟩
  case F => exact ⟨_, _, ⟨viewF h⟩⟩
  case Short => exact ⟨_, _, ⟨viewS h⟩⟩
  case P26 => exact ⟨_, _, ⟨viewP h⟩⟩
  case Large => exact ⟨_, _, ⟨viewG h⟩⟩
  case Large6 => exact ⟨_, _, ⟨viewSix h⟩⟩
theorem viewed_ok (h : RingOk ring) (s : Served ring) : Viewed ring := ⟨s, fun n e => by
  rcases h.cases with rfl | rfl | rfl | rfl | ⟨n, rfl, h1, -⟩ | ⟨n, rfl, h1, -⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases e with e | e <;> cases e <;> exact h1⟩
theorem viewed_wide (s : Served ring) : Viewed (widened ring) := by
  cases ring <;> first | exact ⟨s, nofun⟩ | exact ⟨⟨nofun, nofun⟩, fun n e => by rcases e with e | e <;> cases e; decide⟩

namespace View
variable {R : Type} [CommRing R] (V : View t ring R)
/-- The point of a holder. -/
abbrev x (l : ℕ) : R := V.ρ (holderAt (degreeOf t) l)
theorem lie' (c S y) : Lie t ring c S y ↔ ∀ i < c, Curve V.x t.f.val (members S) fun l => (V.val (y l)).getD i 0 := V.lie c S y
theorem lane {ι : Type} {c i : ℕ} (hi : i < c) (I : Finset ι) (w y) :
    (V.val (combine ring c I w y)).getD i 0 = ∑ j ∈ I, V.ρ (w j) * (V.val (y j)).getD i 0 := by
  rw [V.comb, V.back, getD_range, if_pos hi]
theorem lane_zero (c i : ℕ) : (V.val (.zero ring c)).getD i 0 = 0 := by
  rw [V.zero, V.back]
  by_cases h : i < c <;> simp [h]
theorem through_eq (c S y a) : through t ring c S y a =
    V.wrap ((List.range c).map fun i => lagr V.x (panelOf t S) (V.ρ a) fun l => (V.val (y l)).getD i 0) := by
  simp only [through, V.comb, V.prod, V.mul, V.sub, V.inv]
  rfl
end View

end Refine.SeedEngineFirm.Honest.Fit
