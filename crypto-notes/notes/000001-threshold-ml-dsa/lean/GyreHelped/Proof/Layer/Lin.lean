import GyreHelped.Proof.Layer.Fill
import Common.Tools.Ring
/-! # Linearity of the rounds and of the locks

The values that the signers open at a challenge are linear in the challenge and in the key. So the vector `V(c)` of a
lock is `V₀` plus the key columns weighted by the challenge plus a public part, and its product with a uniform key is
uniform unless it is zero. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open Gyre.Online (View)
open scoped ENNReal

/-! ## High bits and challenges -/

/-- The digits of `w₁` give `w₁` back. -/
theorem highOf_digits (d : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) : highOf d (digits d w1) = w1 := by
  funext k
  have h : (-(((d k).val : ZMod 16)) - w1 k).val < q := (ZMod.val_lt _).trans (by norm_num [q])
  simp only [highOf, digits]
  rw [ZMod.val_cast_of_lt h, ZMod.natCast_zmod_val]
  abel
/-- Under a fixed hash, the challenge of an attempt is `Wrapped.chal`. -/
theorem challengeOf_fixed {Q : Type} {R : Q → Type} (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    challengeOf (fun x => (pure (H x) : Prog Q R Out)) mu w1 =
      pure (take 48 (H (mu ++ w1Encode w1)), Wrapped.chal H mu w1) := rfl
/-- The true view at one challenge gives the true values at any other. -/
theorem atChallenge_true (s : Pair) (c c' : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) (xi : Vec 5 Fq) (x : Vec 6 Fq) :
    Online.atChallenge s c c' ((w1, xi + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2)) : View) =
      (xi + 8 • scale c' (modq s.1), x - 16 • scale c' (modq s.2)) := by
  simp only [Online.atChallenge, add_sub_cancel_right, sub_add_cancel]

/-! ## Round 2 -/

/-- What a share `w` of `s₁` adds to round 2 at the challenge `c`, as a linear map. -/
def keyAt (A : Mat) (c : Fin 256 → ℤ) : Vec 5 Fq →ₗ[Fq] Vec 5 Fq × Vec 6 Fq where
  toFun w := (8 • scale c w, 16 • A.app (scale c w))
  map_add' w w' := by simp only [scale_add, app_add, smul_add, Prod.mk_add_mk]
  map_smul' a w := by
    simp only [scale_smul, app_smul, RingHom.id_apply, Prod.smul_mk]
    rw [smul_comm a 8, smul_comm a 16]
theorem keyAt_apply (A : Mat) (c : Fin 256 → ℤ) (w : Vec 5 Fq) :
    keyAt A c w = (8 • scale c w, 16 • A.app (scale c w)) := rfl
/-- The parts of round 2 that come from shares of `s₁` add up to the part of their sum. -/
theorem sum_keyAt {ι : Type} (S : Finset ι) (A : Mat) (c : Fin 256 → ℤ) (w : ι → Vec 5 Fq) :
    ∑ i ∈ S, ((8 • scale c (w i), 16 • A.app (scale c (w i))) : Vec 5 Fq × Vec 6 Fq) =
      (8 • scale c (∑ i ∈ S, w i), 16 • A.app (scale c (∑ i ∈ S, w i))) := (map_sum (keyAt A c) w S).symm
/-- `c t = A c s₁ + c s₂`. -/
theorem scale_image (A : Mat) (s : Pair) (c : Fin 256 → ℤ) :
    scale c (image A s) = A.app (scale c (modq s.1)) + scale c (modq s.2) := by
  unfold Common.image; rw [scale_add, app_scale]
/-- `ψ'(c) + 16 c t = x + 16 A c s₁`. -/
theorem round2_eq (A : Mat) (s : Pair) (c : Fin 256 → ℤ) (x : Vec 6 Fq) :
    x - 16 • scale c (modq s.2) + 16 • scale c (image A s) = x + 16 • A.app (scale c (modq s.1)) := by
  rw [scale_image, smul_add]; abel

/-! ## Locks -/

variable (L : LockField)
/-- `⟨K, ·⟩` as a linear map. -/
def dotLin (K : Fin L.ℓ → L.F) : (Fin L.ℓ → L.F) →ₗ[L.F] L.F where
  toFun := dot L K
  map_add' v w := by simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a v := by simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm]
/-- `⟨·, v⟩` as a linear map. -/
def dotLeft (v : Fin L.ℓ → L.F) : (Fin L.ℓ → L.F) →ₗ[L.F] L.F where
  toFun K := dot L K v
  map_add' K K' := by simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a K := by simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]
section Dot
variable (K v w : Fin L.ℓ → L.F)
theorem dot_add : dot L K (v + w) = dot L K v + dot L K w := (dotLin L K).map_add v w
theorem dot_sub : dot L K (v - w) = dot L K v - dot L K w := (dotLin L K).map_sub v w
theorem dot_neg : dot L K (-v) = -dot L K v := (dotLin L K).map_neg v
theorem dot_zero : dot L K 0 = 0 := (dotLin L K).map_zero
theorem dot_zsmul (a : ℤ) : dot L K (a • v) = a • dot L K v := map_zsmul (dotLin L K) a v
theorem dot_smul (a : Fq) : dot L K (a • v) = a • dot L K v := by
  simp only [dot, Pi.smul_apply, Finset.smul_sum, mul_smul_comm]
theorem dot_sum {ι : Type} (S : Finset ι) (f : ι → Fin L.ℓ → L.F) : dot L K (∑ i ∈ S, f i) = ∑ i ∈ S, dot L K (f i) :=
  map_sum (dotLin L K) f S
end Dot

/-- The key columns weighted by a challenge `c` pack what `s₁` adds to round 2 at `c`. -/
theorem sum_column (A : Mat) (s : Pair) (c : Fin 256 → ℤ) :
    ∑ k, c k • column L A s k = L.pack (0, 8 • scale c (modq s.1), 16 • A.app (scale c (modq s.1))) := by
  let Φ : (Fin 256 → ℤ) →+ (Fin L.ℓ → L.F) :=
    .mk' (fun c => L.pack (0, 8 • scale c (modq s.1), 16 • A.app (scale c (modq s.1)))) fun c c' => by
      rw [← map_add]; simp only [add_scale, app_add, smul_add, Prod.mk_add_mk, add_zero]
  have e : c = ∑ k, c k • (Pi.single k 1 : Fin 256 → ℤ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  show ∑ k, c k • Φ (Pi.single k 1) = Φ c
  conv_rhs => rw [e, map_sum]
  simp only [map_zsmul]
/-- `∑ₖ cₖ σₖ = ⟨K, ∑ₖ cₖ Σₖ⟩`. -/
theorem sum_sigma (A : Mat) (s : Pair) (K : Fin L.ℓ → L.F) (c : Fin 256 → ℤ) :
    ∑ k, c k • sigma L A s K k = dot L K (L.pack (0, 8 • scale c (modq s.1), 16 • A.app (scale c (modq s.1)))) := by
  rw [← sum_column, dot_sum]
  simp only [sigma, dot_zsmul]
/-- `V(c) = V₀ + ∑ₖ cₖ Σₖ + P(c)`. -/
theorem pack_at (A : Mat) (s : Pair) (c : Fin 256 → ℤ) (E) (xi : Vec 5 Fq) (x : Vec 6 Fq) :
    L.pack (E, xi + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2)) =
      L.pack (E, xi, x) + L.pack (0, 8 • scale c (modq s.1), 16 • A.app (scale c (modq s.1))) +
        pubPart L c (image A s) := by
  rw [pubPart, ← map_add, ← map_add, scale_image, smul_add]
  congr 1
  simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
  abel
/-- The tag and the weighted `σ` of a holder give `⟨K, V(c) - P(c)⟩`. -/
theorem tag_add_sigma (A : Mat) (s : Pair) (K : Fin L.ℓ → L.F) (c : Fin 256 → ℤ) (E) (xi : Vec 5 Fq)
    (x : Vec 6 Fq) : dot L K (L.pack (E, xi, x)) + ∑ k, c k • sigma L A s K k =
      dot L K (L.pack (E, xi + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2)) - pubPart L c (image A s)) := by
  rw [pack_at, add_sub_cancel_right, dot_add, sum_sigma]

/-- The product of a uniform key with a vector other than zero is uniform. -/
theorem dot_surjective {v : Fin L.ℓ → L.F} (hv : v ≠ 0) : Surjective fun K => dot L K v := fun y => by
  obtain ⟨a, ha⟩ := ne_iff.1 hv
  refine ⟨Pi.single a (y / v a), ?_⟩
  simp only [dot]
  rw [sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, div_mul_cancel₀ _ ha]
theorem dot_unif {v : Fin L.ℓ → L.F} (hv : v ≠ 0) : (unif (Fin L.ℓ → L.F)).map (fun K => dot L K v) = unif L.F :=
  map_unif_onto (dotLeft L v).toAddMonoidHom (dot_surjective L hv)
/-- The same for one holder's key among uniform keys of all holders. -/
theorem dot_unif_at {N : ℕ} (i : Fin N) {v : Fin L.ℓ → L.F} (hv : v ≠ 0) :
    (unif (Fin N → Fin L.ℓ → L.F)).map (fun K => dot L (K i) v) = unif L.F :=
  map_unif_onto ((dotLeft L v).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ => Fin L.ℓ → L.F) i))
    ((dot_surjective L hv).comp (surjective_eval i))
/-- A guess of `⟨Kᵢ, v⟩` for a uniform key and `v ≠ 0` is right with chance `1/|F|`. -/
theorem mean_dot_eq {N : ℕ} (i : Fin N) {v : Fin L.ℓ → L.F} (hv : v ≠ 0) (y : L.F) :
    mean (unif (Fin N → Fin L.ℓ → L.F)) (fun K => ind (dot L (K i) v = y)) = (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
  rw [← unif_apply y, ← dot_unif_at L i hv, ← mean_ind_eq, mean_map]

end GyreHelped.Layer
