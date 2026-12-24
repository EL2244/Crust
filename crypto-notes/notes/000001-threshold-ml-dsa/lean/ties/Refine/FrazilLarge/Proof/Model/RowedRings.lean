import Refine.FrazilLarge.Statement.Model
import Refine.LargeEngine.Proof.Model
/-! # Maps between the rings of points -/
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open Refine.SeedEngine.Proof Refine.LargeEngine.Proof Refine.LargeEngine.Proof.Model
open _root_.SeedEngine (Slots)
open large_engine.base (Ring)
open Finset Polynomial

/-- A map of rings is fixed by the image of z. -/
theorem map_point {ρ : Ring} {S : Type} [CommRing S] (φ : Pt ρ →+* S) (y : Pt ρ) :
    φ y = ∑ c ∈ range (LargeEngine.coords ρ), (coord ρ y c : S) * φ (zed ρ) ^ c := by
  conv_lhs => rw [← elem_coord y, elem, map_sum]
  simp
/-- The field of points in K, and the residue of a point. -/
def toK : Pt .Bit →+* K := redG eight le_rfl
theorem toK_eq (y : Pt .Bit) : toK y = intoK y := by
  rw [map_point, show toK (zed .Bit) = zeta 8 from redG_gen eight le_rfl]; rfl
def toQ : Pt .Q →+* Fq := AdjoinRoot.lift (RingHom.id _) 0 (eval₂_X _ _)
theorem toQ_eq (y : Pt .Q) : toQ y = coord .Q y 0 := by rw [map_point]; simp [LargeEngine.coords]
section
variable {ρ : Ring} {S : Type} [CommRing S] (φ : Pt ρ →+* S) {t : large_engine.points.Terms} (v : LargeEngine.Valid t)
/-- The images of the points and of the slots. -/
def pointsBy : SeedEngine.Points (Fin t.n.val) S :=
  ⟨fun j => φ (pointAt t ρ j), fun j l ne => by simpa using (apart ρ v (.inr j) (.inr l) (by simpa)).map φ⟩
def slotsBy : Slots (pointsBy φ v) (Fin t.slots.val) :=
  ⟨fun s => φ (slotAt ρ s), fun s j => by simpa [pointsBy] using (apart ρ v (.inl s) (.inr j) (by simp)).map φ,
    fun a b ne => by simpa using (apart ρ v (.inl a) (.inl b) (by simpa)).map φ⟩
end

instance shortAbove : Fact (1 < 2 ^ 17) := ⟨by norm_num⟩
instance shortDvd : Fact (2 ^ 17 ∣ pub .Small) := ⟨by norm_num [pub]⟩
theorem cut_bijective : Function.Bijective (LargeEngine.Proof.Model.cut .Wide (pub .Wide)) :=
  ⟨fun x y e => point_ext fun c hc => by rw [← repr_eq .Wide _ x ⟨c, hc⟩, ← repr_eq .Wide _ y ⟨c, hc⟩, e], onto _ _⟩
/-- The same point, read in the other ring with the modulus 2^64. -/
def same : Pt .Small →+* Pt .Wide := RingHom.id _
theorem raise_zero (y : Pt .Small) (h : LargeEngine.Proof.Model.cut .Small (2 ^ 17) y = 0) : 2 ^ 47 * same y = 0 := by
  obtain ⟨w, e⟩ := (near_iff (N := 2 ^ 17) y 0).1 fun c hc => by rw [← repr_eq .Small _ y ⟨c, hc⟩, h, coord_zero_mod]; simp
  rw [sub_zero] at e
  rw [e, map_mul, map_natCast, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, two_pow_wide (ρ := .Wide) nofun nofun, zero_mul]
/-- The map y ↦ 2^47 y. -/
def raise : Low .Small (2 ^ 17) →+ Low .Wide (pub .Wide) :=
  (LargeEngine.Proof.Model.cut .Small (2 ^ 17)).toAddMonoidHom.liftOfSurjective (onto _ _)
    ⟨.mk' (fun y => LargeEngine.Proof.Model.cut .Wide (pub .Wide) (2 ^ 47 * same y)) fun x y => by rw [map_add, mul_add, map_add], fun y h =>
      (congrArg (LargeEngine.Proof.Model.cut .Wide (pub .Wide)) (raise_zero y h)).trans (map_zero _)⟩
theorem raise_eq (y : Pt .Small) : raise (LargeEngine.Proof.Model.cut .Small _ y) = LargeEngine.Proof.Model.cut .Wide _ (2 ^ 47 * same y) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..
theorem raise_mul (x : Pt .Small) (y) : raise (LargeEngine.Proof.Model.cut .Small _ x * y) = LargeEngine.Proof.Model.cut .Wide _ (same x) * raise y := by
  obtain ⟨y, rfl⟩ := onto .Small (2 ^ 17) y
  rw [← map_mul, raise_eq, raise_eq, ← map_mul, map_mul same, mul_left_comm]
theorem raise_out (y) (b : Fin 4) : out .Wide (pub .Wide) (raise y) b = 2 ^ 47 * (out .Small (2 ^ 17) y b).val := by
  obtain ⟨y, rfl⟩ := onto .Small (2 ^ 17) y
  have up (a : ℤ) : (2 ^ 47 * ((a : ZMod (2 ^ 17)).val : ℕ) : ZMod (pub .Wide)) = 2 ^ 47 * a := by
    have : ((2 ^ 47 * (a % 2 ^ 17) : ℤ) : ZMod (2 ^ 64)) = (2 ^ 47 * a : ℤ) := (ZMod.intCast_eq_intCast_iff' ..).2 (by omega)
    rw [← Int.cast_natCast, ZMod.val_intCast]
    exact_mod_cast this
  rw [raise_eq, out_eq .Wide _ _ b, out_eq .Small _ _ b, up, outAt, outAt]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have := coord_scale_nat (N := pub .Wide) (2 ^ 47) (same y) c
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at this
  rw [this, mul_left_comm]; rfl

end Refine.FrazilLarge.Model
