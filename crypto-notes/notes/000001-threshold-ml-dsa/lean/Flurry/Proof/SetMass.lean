import Flurry.Proof.PlanGames
import Flurry.Proof.Base.Ring
import ShortLived.Proof.Mass
import ShortLived.Proof.Commit
import Common.Tools.EntropyGauss
/-! # The step Sets: the point at which a last binder sets H has small mass

The point is mu followed by w1, and w1 reads the last binder's nonce through the decoded sum. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Common.Entropy
open scoped ENNReal
variable {G : Setting}

/-! ## lowPart, full and rot -/
theorem low_apply (b : ℕ) (x : Cover) (i : Fin (6 * 256)) : lowPart b x i = ((x i).2.val : ZMod (2 ^ b)) := rfl
/-- lowPart is the ring map from values mod 2^23 to values mod 2^b, value by value. -/
theorem low_eq_cast {b : ℕ} (hb : b ≤ 23) (x : Cover) (i : Fin (6 * 256)) :
    lowPart b x i = ZMod.castHom (pow_dvd_pow 2 hb) (ZMod (2 ^ b)) (x i).2 := by
  rw [low_apply, ZMod.castHom_apply, ZMod.cast_eq_val]
theorem low_add {b : ℕ} (hb : b ≤ 23) (x y : Cover) : lowPart b (x + y) = lowPart b x + lowPart b y := by
  funext i; simp only [low_eq_cast hb, Pi.add_apply, Prod.snd_add, map_add]
theorem low_full {b : ℕ} (hb : b ≤ 23) (x : Pad b) : lowPart b (full x) = x := by
  funext i
  show (((((x i).val : ℕ) : ZMod (2 ^ 23))).val : ZMod (2 ^ b)) = x i
  have h1 : (x i).val < 2 ^ 23 := lt_of_lt_of_le (ZMod.val_lt (x i)) (Nat.pow_le_pow_right (by norm_num) hb)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.natCast_zmod_val]
theorem low_rot {b : ℕ} (hb : b ≤ 23) (g : ZMod 512) (x : Cover) : lowPart b (rot g x) = rot g (lowPart b x) := by
  funext i
  rw [low_eq_cast hb, Negacyclic.rot_apply, Negacyclic.rot_apply]
  split_ifs
  · rw [Prod.snd_neg, map_neg, low_eq_cast hb]
  · rw [low_eq_cast hb]

/-! ## The mass of the point -/
/-- The bound on the mass of a value of the high bits at one shift, which reads the matrix alone. -/
def Row.mass (ρ : Row) (A : Mat) : ℝ≥0∞ := eps + eps⁻¹ * clash (gauss ρ.σ1) (fun x : ℤ => (x : Fq)) A
theorem mean_mass {ρ : Row} (h : 64 ≤ ρ.σ1) : mean (unif Mat) ρ.mass ≤ 2⁻¹ ^ 1000 := by
  refine le_trans ?_ numbers
  unfold Row.mass
  rw [mean_add, mean_const, mean_mul]
  gcongr
  exact mean_clash _ _ fun c => (residue h c).trans (ENNReal.div_le_div_left (by norm_num) _)
theorem wide_one (ρ : Row) : ρ.wide 1 = gauss₂ ρ.σ1 ρ.σ2 := by simp [Row.wide]
/-- The point of a last binder, with its pad written for the nonce x, has mass at most 16 times that bound at each input. -/
theorem point_mass (A : Mat) {ρ : Row} (hb : 7 ≤ ρ.b) (hb' : ρ.b ≤ 23) (ct : Request G) (g : Party G → ZMod 512)
    (pads : Party G → Cover) {i : Party G} (hi : i ∈ ct.S) (sw : Cover) (y : Bytes) :
    ((ρ.wide 1).map fun x => (point A ρ ct g (update pads i (sw - full (enc ρ.b (rot (-g i) (image A x))))), x)).map
      Prod.fst y ≤ 16 * ρ.mass A := by
  set o := lowPart ρ.b (ct.sum - ∑ j ∈ ct.S.erase i, rot (g j) (pads j) - rot (g i) sw)
  have hx (x : Pair) : point A ρ ct g (update pads i (sw - full (enc ρ.b (rot (-g i) (image A x))))) =
      ct.mu ++ w1Encode (steered ρ.R A (dec (o + enc ρ.b (image A (ShortLived.rotP 0 x))))) := by
    have e : ct.sum - ∑ j ∈ ct.S, rot (g j) (update pads i (sw - full (enc ρ.b (rot (-g i) (image A x)))) j) =
        ct.sum - ∑ j ∈ ct.S.erase i, rot (g j) (pads j) - rot (g i) sw + rot (g i) (full (enc ρ.b (rot (-g i) (image A x)))) := by
      rw [← Finset.sum_erase_add _ _ hi, update_self, Finset.sum_congr rfl fun j hj => by
        rw [update_of_ne (Finset.ne_of_mem_erase hj)], rot_sub]
      abel
    rw [point, e, low_add hb', low_rot hb', low_full hb', ← ShortLived.enc_rot, rot_rot_neg, ShortLived.image_rotP, rot_zero]
  rw [wide_one, PMF.map_comp, ← mean_ind_eq, mean_map]
  calc _ ≤ mean (gauss₂ ρ.σ1 ρ.σ2) fun x => ind (∃ κ ∈ (univ : Finset (Fin 16)), ct.mu ++ w1Encode (highBits
          (dec (o + enc ρ.b (image A (ShortLived.rotP 0 x))) + rot κ.val (ShortLived.column A))) = y) :=
        mean_mono _ fun x _ => ind_mono fun h => ⟨_, mem_univ _, (hx x).symm.trans h⟩
    _ ≤ ∑ _κ : Fin 16, ρ.mass A := by
        refine (mean_ind_exists_le _ _ _).trans (sum_le_sum fun κ _ => ?_)
        by_cases hw : ∃ w, ct.mu ++ w1Encode w = y
        · obtain ⟨w, rfl⟩ := hw
          exact le_trans (mean_mono _ fun x _ => ind_mono fun h => encodings.2.1 (List.append_cancel_left h))
            (ShortLived.Mass.one_shift (gauss ρ.σ1) (each _ fun _ => gauss ρ.σ2) hb A o _ 0 w)
        · exact (mean_le _ fun x _ => (if_neg fun h => hw ⟨_, h⟩).le).trans zero_le
    _ = _ := by simp
end Flurry
