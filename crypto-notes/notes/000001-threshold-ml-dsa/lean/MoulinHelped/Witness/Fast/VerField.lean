import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.Fast.AlgShort
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPut
import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.Runs.ReadyAll
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof
open Shared.Gauss (Chal)
variable {G : Setup} (t : Task G) (i : Party G)

theorem scale_chal_zero {n : ℕ} (v : Vec n Fq) : scale (0 : Chal) v = 0 := by
  funext k; simp [scale, ringMul]

theorem sentW_zero (A : Mat) (ts : List ℕ) (im : ℕ → Vec 6 Fq) (o : OutputShares) (h : ∀ τ ∈ ts, o (.nonce τ) = 0) :
    ((sentW (G := G) A ts im).body o).sum = 0 := by
  have e : ((sentW (G := G) A ts im).body o).sum = ((sentW (G := G) A ts im).body 0).sum := by
    simp only [sentW, briefSent_sum]
    exact rows_congr fun τ hτ => by rw [fieldW_congr A τ (o' := 0) ((h τ hτ).trans rfl)]
  rw [e]; exact (lin_sentW (G := G) A ts im).map_zero

theorem sentAcc_zero (c : ℕ → Option Chal) (live : List ℕ) (x : Vals) (o : OutputShares) (hg : o .macKeys = 0) (hp : o .part = 0) :
    ((sentAcc t i c live x).body o).sum = 0 := by
  have e : ((sentAcc t i c live x).body o).sum = ((sentAcc t i c live x).body 0).sum := by
    simp only [sentAcc, briefSent_sum]
    exact rows_congr fun τ _ => by rw [fieldAcc_congr t c live x τ (o' := 0) ⟨hg.trans rfl, hp.trans rfl⟩]
  rw [e]; exact (lin_sentAcc t i c live x).map_zero

theorem shutter_zero (live : List ℕ) (y : Vals) (τ : ℕ) : shutter t live y (0 : OutputShares) τ = 0 :=
  (lin_shutter t live y τ).map_zero

theorem sentShut_zero (c : ℕ → Option Chal) (live : List ℕ) (x y : Vals) (o : OutputShares) (hg : o .macKeys = 0) (hp : o .part = 0)
    (hnx : ∀ τ ∈ live, o (.nonce τ) = 0) (hc : ∀ τ ∈ live, (c τ).getD 0 = 0) : ((sentShut t i c live x y).body o).sum = 0 := by
  simp only [sentShut, briefSent_sum]
  have e : Brief.rows live (1280, 0) (fieldShut t c live y o) = Brief.rows live (1280, 0) (fun _ => 0) := by
    refine rows_congr fun τ hτ => ?_
    have h1 : lifted ((c τ).getD 0) τ o = 0 := by
      rw [lifted_congr ((c τ).getD 0) τ (o' := 0) fun k => by rw [hnx τ hτ, hc τ hτ, scale_chal_zero, scale_chal_zero]; rfl]
      exact lifted_zero _ _ ⟨rfl, rfl⟩
    have h2 : shutter t live y o τ = 0 :=
      (shutter_congr t live y τ (o' := 0) ⟨hg.trans rfl, hp.trans rfl⟩).trans (shutter_zero t live y τ)
    have h3 : fieldShut t c live y o τ = lifted ((c τ).getD 0) τ o + shutter t live y o τ := by
      simp only [fieldShut, shutter, add_assoc]
    rw [h3, h1, h2, add_zero]
  rw [e]; funext k
  simp only [Brief.rows, cut, byAttempt]
  refine Prod.ext ?_ (by simp)
  show (if k < 1280 * live.length then live[k / 1280]?.elim 0 fun _ => ((0 : Vals) (k % 1280)).1 else 0) = 0
  split_ifs
  · cases live[k / 1280]? <;> rfl
  · rfl
end MoulinHelped.Fast.Witness
