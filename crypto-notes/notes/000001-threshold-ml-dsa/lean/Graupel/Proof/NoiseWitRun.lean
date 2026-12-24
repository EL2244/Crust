import Common.Hops.Proof.Eval
import Graupel.Proof.BindSlot
import Graupel.Proof.Gauss.Core.OneJoinBase
import Graupel.Proof.NoiseLawBounds
import Graupel.Proof.NoiseLawWitWide
import Graupel.Proof.NoiseRingAutos
import Graupel.Proof.NoiseWitSpec
import Graupel.Proof.Oracle.Lifted.Base
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.Signer.WCDitherCoset
import Graupel.Proof.TwoUpFit
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
noncomputable section
namespace Graupel.Proof.Noise.Wit
open Classical Finset Real Graupel.Proof.Rows Mldsa.LawG.VG
open Graupel.RingOk (zeta7 zeta11)
open Graupel.Proof.Two.Actual (engine Host)
set_option maxRecDepth 100000

theorem lifted (hc : Completes) (hs : Switches) : Lifted := fun K Z dS T => by
  have onto (Q : ℕ) : Function.Surjective (RingSk.reduce Q) := Ideal.Quotient.mk_surjective
  choose lift hl using onto
  let L (i : ℕ) : RingSk × RingSk := if h : i < rowsUnderSk.length then (lift _ (T.main ⟨i, h⟩), lift _ (T.a ⟨i, h⟩)) else 0
  let M (i : ℕ) : RingSk × RingSk := if h : i < rowsUnderOk.length then (lift _ (T.sub.1 ⟨i, h⟩), lift _ (T.a'.1 ⟨i, h⟩)) else 0
  have all (L M : ℕ → RingSk × RingSk) : ∃ G : Ground, G.listed = (List.range 42).map L ∧ G.key .ks1 = M :=
    ⟨⟨fun n g => match n with | .dealt j => if j = 1 then M g else L (![0, 0, 6, 12, 18, 21, 28, 30] j + g) | .made _ => 0,
      fun b => L (33 + b), fun i => L (36 + i), L 41, 0, 0⟩, rfl, rfl⟩
  obtain ⟨G, listed, sub⟩ := all L M
  obtain ⟨G', derives, key, seed, sbar, gamma⟩ := hc G
  obtain ⟨sw, rounds⟩ := hs G'
  have same : G'.listed = (List.range 42).map L := by simp only [← listed, Ground.listed, key, seed, sbar, gamma]
  refine ⟨G', sw, ⟨fun i => ?_, fun i => ?_⟩, derives, rounds⟩
  · have lt : i.val < 42 := i.2.trans_eq (by decide +kernel)
    rw [same, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range]
    simp only [L, dif_pos i.2, hl, and_self]
  · rw [show G'.key .ks1 = M from (key 1).trans sub]
    simp only [M, dif_pos i.2, hl, and_self]

theorem above_le {f : Emb → ℝ} {A : ℝ} (pos : 0 ≤ A) (h : ∀ σ, f σ ≤ A) (z : ℂ) : above f z ≤ 240 * A := by
  refine (sum_le_card_nsmul _ _ A fun σ _ => h σ).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ pos
  by_cases hz : z ∈ points
  · exact_mod_cast (card_held.2.2.2.1 z hz).le
  · rw [filter_eq_empty_iff.2 fun σ _ e => hz (mem_image.2 ⟨σ, mem_univ _, e⟩)]; simp
theorem rms_le {f : ℂ → ℝ} {A : ℝ} (pos : 0 ≤ A) (h0 : ∀ z, 0 ≤ f z) (h : ∀ z, f z ≤ A) : rms f ≤ A :=
  (Law.rms_mono h0 h).trans_eq (Law.rms_const card_held (fun _ _ => rfl) pos)
end Graupel.Proof.Noise.Wit
