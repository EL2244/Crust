import Rime.Mldsa87.Proof.IdealSpec
import Rime.Proof.Box.ManyJoinShift
open Rime.Constants Rime.Lemmas.Hybrids Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Constants (gaussAt weight RealPair)
open scoped ENNReal
variable {α : Type}
def cast (v : Pair) : Constants.RealPair := (fun i => (v.1 i : ℝ), fun i => (v.2 i : ℝ))
theorem gaussAt_shift {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (m : Constants.RealPair) (v : Pair) :
    (Constants.gaussAt s₁ s₂ m).map (Equiv.addRight v) = Constants.gaussAt s₁ s₂ (m + cast v) := by
  obtain ⟨c, e⟩ := Constants.gaussAt_prop h₁ h₂ m
  have w (x : Pair) : Constants.weight s₁ s₂ (m + cast v) x = Constants.weight s₁ s₂ m (x - v) := by
    unfold Constants.weight; congr 1; funext i
    rcases i with i | i <;> simp [Constants.ix, cast] <;> ring
  have a := (eq_wP (p := (Constants.gaussAt s₁ s₂ m).map (Equiv.addRight v))
    (f := fun x => ENNReal.ofReal (Constants.weight s₁ s₂ (m + cast v) x)) (c := c) fun x => by
      rw [map_equiv_apply, e, w, Equiv.addRight_symm,
        Equiv.coe_addRight, sub_eq_add_neg]).1
  rw [a, (Constants.gaussAt_eq h₁ h₂ _).1]
theorem given_cond [Inhabited α] (p : PMF α) (E : α → Prop) (h : ∃ x, E x ∧ p x ≠ 0) :
    given p E = Lemmas.Hybrids.cond p E := by
  refine (eq_wP (c := (∑' y, if E y then p y else 0)⁻¹) fun x => ?_).1
  rw [given_apply h]
theorem centre_split {D : ℕ} (hD : D ≠ 0) (c : Challenge) (s e : Pair) :
    Constants.centre D c (D • scaled s + e) + cast (scale c s.1, scale c s.2) = Constants.centre D c e := by
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have a : (D • scaled s + e).1 = (D : ℤ) • s.1 + e.1 := by funext i; simp [scaled]
  have b : (D • scaled s + e).2 = (4 * D : ℤ) • s.2 + e.2 := by funext i; simp [scaled]; ring
  have sm {n : ℕ} (k : ℤ) (v : Vec n ℤ) : scale c (k • v) = k • scale c v := by
    funext i; simp only [scale, ringMul, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]
  simp only [Constants.centre, cast, a, b, scale_add, sm, Prod.ext_iff, Prod.fst_add, Prod.snd_add, funext_iff,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro i <;> push_cast <;> field_simp <;> ring

variable {ρ : Row}
theorem value_split (hD : (ρ.L : Fq) ≠ 0) (c : Challenge) (s e y : Pair) :
    modq (y + (scale c s.1, scale c s.2)).1 + scale c ((ρ.L : Fq)⁻¹ • modq e.1) =
      modq y.1 + scale c ((ρ.L : Fq)⁻¹ • modq (ρ.L • scaled s + e).1) := by
  have : Fact q.Prime := ⟨by norm_num [q]⟩
  have a : (ρ.L : Fq)⁻¹ • modq (ρ.L • scaled s + e).1 = modq s.1 + (ρ.L : Fq)⁻¹ • modq e.1 := by
    funext i; simp [scaled, modq, mul_add, ← mul_assoc, inv_mul_cancel₀ hD]
  have b : modq (y + (scale c s.1, scale c s.2)).1 = modq y.1 + scale c (modq s.1) := by
    rw [← modq_scale]; funext i; simp [modq]
  rw [a, b, scale_add]; abel
theorem encode_onto (t : Bound 13) : ∃ v : Vec 8 Fq, encode 13 v = t := by
  refine ⟨fun i => ((t i).val * 2 ^ 13 : ℕ), funext fun i => Fin.ext ?_⟩
  have h := (t i).2
  norm_num at h
  have h1 : (t i).val * 2 ^ 13 < q := by simp only [q]; omega
  simp only [encode, Fin.val_ofNat, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mul_div_cancel _ (by norm_num : 0 < 2 ^ 13)]
  exact Nat.mod_eq_of_lt (by norm_num; omega)
theorem ev_iff {H : Finset (Fin ρ.n)} {lead : Fin ρ.n} (hl : lead ∈ H) (Y : Fin ρ.n → Vec 8 Fq → Prop) (w : Fin ρ.n → Vec 8 Fq)
    (hY : ∀ j ∈ H, j ≠ lead → ∀ v, Y j v ↔ v = w j) (A : Mat) (y : Pair) :
    (∃ w' : Fin ρ.n → Vec 8 Fq, (∀ j ∈ H, Y j (w' j)) ∧ image A y = ∑ j ∈ H, w' j) ↔
      Y lead (image A y - ∑ j ∈ H.erase lead, w j) := by
  constructor
  · rintro ⟨w', hw, e⟩
    have : ∑ j ∈ H.erase lead, w' j = ∑ j ∈ H.erase lead, w j :=
      sum_congr rfl fun j hj => (hY j (mem_of_mem_erase hj) (ne_of_mem_erase hj) _).1 (hw j (mem_of_mem_erase hj))
    rw [e, ← add_sum_erase _ _ hl, this, add_sub_cancel_right]; exact hw lead hl
  · intro h
    refine ⟨update w lead (image A y - ∑ j ∈ H.erase lead, w j), fun j hj => ?_, ?_⟩
    · by_cases e : j = lead
      · subst e; rwa [update_self]
      · rw [update_of_ne e]; exact (hY j hj e _).2 rfl
    · rw [← add_sum_erase _ _ hl, update_self, sum_congr rfl fun j hj => update_of_ne (ne_of_mem_erase hj) _ _, sub_add_cancel]
theorem map_add_apply (p : PMF Pair) (v y : Pair) : (p.map (Equiv.addRight v)) (Equiv.addRight v y) = p y := by
  rw [map_equiv_apply, Equiv.symm_apply_apply]
theorem sumLaw_ne_zero {h : ℕ} (hh : 0 < h) (hV : 0 < ρ.V) (c : Challenge) (e Z : Pair) : sumLaw ρ h c e Z ≠ 0 := by
  unfold sumLaw; apply Constants.gaussAt_ne_zero <;> positivity
theorem sumLaw_shift {h : ℕ} (hh : 0 < h) (hV : 0 < ρ.V) (hD : ρ.L ≠ 0) (c : Challenge) (s e : Pair) :
    (sumLaw ρ h c (ρ.L • scaled s + e)).map (Equiv.addRight (scale c s.1, scale c s.2)) = sumLaw ρ h c e := by
  unfold sumLaw; rw [gaussAt_shift (by positivity) (by positivity), centre_split hD]
theorem shift_law (A : Mat) (c : Challenge) {h : ℕ} (hh : 0 < h) (hV : 0 < ρ.V) (hD : ρ.L ≠ 0) (s e : Pair) (Ev E' : Pair → Prop)
    (hE : ∀ y, E' (y + (scale c s.1, scale c s.2)) ↔ Ev y) (hne : ∃ Z, E' Z) :
    (given (sumLaw ρ h c (ρ.L • scaled s + e)) Ev).map (Equiv.addRight (scale c s.1, scale c s.2)) =
      Lemmas.Hybrids.cond (sumLaw ρ h c e) E' := by
  rw [Rime.Core.Join.given_equiv (Equiv.addRight (scale c s.1, scale c s.2)) (p' := sumLaw ρ h c e) (E' := E') (fun y => ?_) hE]
  · obtain ⟨Z, hZ⟩ := hne
    exact given_cond (sumLaw ρ h c e) E' ⟨Z, hZ, sumLaw_ne_zero hh hV c e Z⟩
  · rw [← sumLaw_shift hh hV hD c s e, map_add_apply]
end Rime.Mldsa87.Box.Join
