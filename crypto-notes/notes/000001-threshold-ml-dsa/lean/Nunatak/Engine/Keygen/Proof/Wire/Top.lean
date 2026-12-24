import Nunatak.Engine.Keygen.Proof.Wire.Link
import Nunatak.Engine.Keygen.Proof.Wire.Near
import Nunatak.Engine.Keygen.Proof.Wire.Counts
/-! # The claims on the links as bytes -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Common.Channels Nunatak.Protocol Hybrids
open scoped ENNReal

instance {G : FieldQ} {κ : Kem} (x : Call G κ) : Countable x.Reply := by cases x <;> exact inferInstance

theorem links : Links := by
  intro G κ Yb _ _ L C nm Mac F expandA c B d hd
  let far {υ : Type} (g : (y : Handle × Bytes) → υ → PMF (Tag × υ)) (t : υ) : ℝ≥0∞ :=
    wins (both (ro Call.law) (macHost g)) (macPlay C nm Mac F c expandA B) (fun _ => none, fun _ => none, fun _ => none, t)
  let near : ℝ≥0∞ := wins (both (ro Call.law) tabled) (playWith F c expandA modeP (toLink C nm Mac F c B))
    (fun _ => none, fun _ => none)
  have e₁ : simPr C nm Mac F c expandA B = (far (keyed Mac) fun _ => none).toReal := by
    rw [sim_eq, odds, pair_random, split_eq]
  have e₂ : prfMany (O := Empty) (RO := fun _ => Unit) .closed Mac (toPrfMac C nm Mac F c expandA B) =
      (far (keyed Mac) fun _ => none).toReal - (far tabled fun _ => none).toReal := by
    rw [prfMany, pr_underKeys, pr_random, wins_toPrfMac, wins_toPrfMac]
  have e₃ : Keygen.simPr F c expandA (toLink C nm Mac F c B) = near.toReal := by
    rw [Hybrids.sim_eq, Hybrids.chance, Hybrids.pair_random]
  have both' : (far tabled fun _ => none) ≤ near + d * (2 ^ 256)⁻¹ ∧ near ≤ (far tabled fun _ => none) + d * (2 ^ 256)⁻¹ := by
    simp only [far, near, whole_three, whole_two]
    constructor <;> refine whole_le _ fun T => whole_le _ fun U => ?_ <;> rw [mid_real, ← mid_ideal, ← mid_ghost]
    exacts [(mid_near B hd).1, (mid_near B hd).2]
  have ε : ((d : ℝ≥0∞) * (2 ^ 256)⁻¹).toReal = d / 2 ^ 256 := by simp [div_eq_mul_inv]
  have fin : (d : ℝ≥0∞) * (2 ^ 256)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
  have a := toReal_le_add (ne_top_of_le_ne_top ENNReal.one_ne_top (wins_le_one ..)) fin both'.1
  have b := toReal_le_add (ne_top_of_le_ne_top ENNReal.one_ne_top (wins_le_one ..)) fin both'.2
  rw [ε] at a b
  rw [e₁, e₂, e₃]
  refine (abs_sub_le _ (far tabled fun _ => none).toReal _).trans (add_le_add le_rfl (abs_sub_le_iff.2 ⟨?_, ?_⟩)) <;> linarith

theorem realizes_of (hm : Simulates) : Realizes := by
  intro G κ Yb _ _ L C nm Mac F expandA c B n d q hE hn hd hq
  obtain ⟨p₁, p₂, p₃, -⟩ := counts G κ Yb L C nm Mac F expandA c B n d q hn hd hq
  have h₁ := hybrids C nm Mac F c expandA B hn
  have h₂ := links G κ Yb L C nm Mac F expandA c B d hd
  have h₃ := hm G κ _ F expandA c (toLink C nm Mac F c B) n d (q + d) hE
    (p₁.of_le (by rintro (_ | _ | _ | _ | _ | _) <;> exact id)) (p₂.of_le (by rintro (_ | _ | _ | _ | _ | _) <;> exact id)) p₃
  have t₁ := abs_sub_le (realPr C nm Mac F c expandA B) (simPr C nm Mac F c expandA B) (idealPr F c expandA (toLink C nm Mac F c B))
  have t₂ := abs_sub_le (simPr C nm Mac F c expandA B) (Keygen.simPr F c expandA (toLink C nm Mac F c B))
    (idealPr F c expandA (toLink C nm Mac F c B))
  linarith

end Nunatak.Engine.Keygen.Wire
