import Rime.Mldsa87.Proof.IdealSpec
open Common Rime.Constants Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Mldsa87.Box.Wit
open Classical Finset Function Shared.Games
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF cellLaw)
open Rime.Lemmas.OneRound.Lat (late)
open Rime.Constants (map_equiv_apply map_inj_apply)

theorem gauss_shift {s : ℝ} (hs : s ≠ 0) (u : ℝ) (k x : ℤ) : gauss s (u + k) (x + k) = gauss s u x := by
  have : Gauss.theta s (u + k) = Gauss.theta s u := by
    unfold Gauss.theta
    rw [← (Equiv.addRight k).tsum_eq]
    exact tsum_congr fun j => by simp
  rw [Gauss.gauss_apply hs, Gauss.gauss_apply hs, this]; simp
def lift (v : Pair) : Constants.RealPair := (fun i => v.1 i, fun i => v.2 i)
theorem gaussAt_shift {s₁ s₂ : ℝ} (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) (m : Constants.RealPair) (v x : Pair) :
    Constants.gaussAt s₁ s₂ (m + lift v) (x + v) = Constants.gaussAt s₁ s₂ m x := by
  have e : ∀ {n : ℕ} {s : ℝ}, s ≠ 0 → ∀ (u : Fin n → ℝ) (w y : Fin n → ℤ),
      each n (fun i => gauss s (u i + w i)) (y + w) = each n (fun i => gauss s (u i)) y := fun hs u w y => by
    simp only [each_apply, Pi.add_apply, gauss_shift hs]
  have a : (fun i => gauss s₁ ((m + lift v).1 i)) = fun i => gauss s₁ (m.1 i + v.1 i) := rfl
  have b : (fun i => gauss s₂ ((m + lift v).2 i)) = fun i => gauss s₂ (m.2 i + v.2 i) := rfl
  rw [Constants.gaussAt, Constants.gaussAt, pair_apply, pair_apply, a, b, Prod.fst_add, Prod.snd_add, e h₁, e h₂]
theorem gaussAt_map {s₁ s₂ : ℝ} (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) (m : Constants.RealPair) (v : Pair) :
    (Constants.gaussAt s₁ s₂ m).map (Equiv.addRight v) = Constants.gaussAt s₁ s₂ (m + lift v) := by
  ext x
  rw [map_equiv_apply, show (Equiv.addRight v).symm x = x - v from by simp [sub_eq_add_neg], ← gaussAt_shift h₁ h₂ m v (x - v),
    sub_add_cancel]

variable {D : ℕ}
def rest (hD : 0 < D) (x : ℤ) : Fin D := ⟨(x % D).toNat, by
  have h0 : 0 ≤ x % (D : ℤ) := Int.emod_nonneg x (by omega)
  have h1 : x % (D : ℤ) < D := Int.emod_lt_of_pos x (by omega)
  omega⟩
theorem rest_add (hD : 0 < D) (x : ℤ) : x = D * (x / D) + ((rest hD x : ℕ) : ℤ) := by
  have h0 : 0 ≤ x % (D : ℤ) := Int.emod_nonneg x (by omega)
  simp only [rest, Int.toNat_of_nonneg h0]
  exact (Int.mul_ediv_add_emod x D).symm
def whole (ρ : Row) (c : Challenge) (e : Pair) : Pair :=
  (fun i => -(scale c e.1 i / ρ.L), fun i => -(scale c e.2 i / (4 * ρ.L)))
abbrev Residues (ρ : Row) := Vec 7 (Fin ρ.L) × Vec 8 (Fin (4 * ρ.L))
def residues (ρ : Row) (hD : 0 < ρ.L) (c : Challenge) (e : Pair) : Residues ρ :=
  (fun i => rest hD (scale c e.1 i), fun i => rest (by omega) (scale c e.2 i))
def part (ρ : Row) (r : Residues ρ) : Constants.RealPair :=
  (fun i => -((r.1 i : ℕ) : ℝ) / ρ.L, fun i => -((r.2 i : ℕ) : ℝ) / (4 * ρ.L))
theorem centre_eq (ρ : Row) (hD : 0 < ρ.L) (c : Challenge) (e : Pair) :
    Constants.centre ρ.L c e = part ρ (residues ρ hD c e) + lift (whole ρ c e) := by
  have hD' : (ρ.L : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have h4 : 0 < 4 * ρ.L := by omega
  have h4' : ((4 * ρ.L : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h4.ne'
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h := rest_add hD (scale c e.1 i)
    have hx : ((scale c e.1 i : ℤ) : ℝ) = (ρ.L : ℝ) * ((scale c e.1 i / ρ.L : ℤ) : ℝ) +
        ((rest hD (scale c e.1 i) : ℕ) : ℝ) := by exact_mod_cast h
    simp only [Constants.centre, part, lift, whole, residues, Prod.fst_add, Pi.add_apply]
    rw [hx]; push_cast; field_simp; ring
  · have h := rest_add h4 (scale c e.2 i)
    have hx : ((scale c e.2 i : ℤ) : ℝ) = ((4 * ρ.L : ℕ) : ℝ) * ((scale c e.2 i / ((4 * ρ.L : ℕ) : ℤ) : ℤ) : ℝ) +
        ((rest h4 (scale c e.2 i) : ℕ) : ℝ) := by exact_mod_cast h
    simp only [Constants.centre, part, lift, whole, residues, Prod.snd_add, Pi.add_apply]
    push_cast at hx ⊢
    rw [hx]; field_simp; ring
theorem sumLaw_eq (ρ : Row) (hD : 0 < ρ.L) (h : ℕ) (c : Challenge) (e : Pair) (hV : 0 < ρ.V) (h1 : 1 ≤ h) :
    sumLaw ρ h c e = (Constants.gaussAt √(h * (32 * ρ.V + ρ.vx1)) √(h * (ρ.V + ρ.vx2)) (part ρ (residues ρ hD c e))).map
      (Equiv.addRight (whole ρ c e)) := by
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have hv : (0 : ℝ) < ρ.V := by exact_mod_cast hV
  rw [gaussAt_map (Real.sqrt_pos.2 (by positivity)).ne' (Real.sqrt_pos.2 (by positivity)).ne', ← centre_eq]
  rfl
end Rime.Mldsa87.Box.Wit
