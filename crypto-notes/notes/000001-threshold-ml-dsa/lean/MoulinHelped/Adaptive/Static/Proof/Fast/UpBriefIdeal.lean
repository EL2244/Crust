-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpBriefIdeal`.
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Adaptive.Static.Model.Steps
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgShort
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpBrief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_sample)
open MoulinHelped.Adaptive.Brief (rows Flat)
open scoped ENNReal
variable {G : Setup} {g : Oracles} (s : State G) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals)

def all : Vals := ∑ j ∈ a.transcript.task.signers \ G.corrupt,
  (f.body (additiveShares a.transcript.task j (s.sharesOf a.own.1 j + vanishing a.transcript.task.committee j • s.fast.extra a.own.1))).sum
def plainNote : Vals := (f.body (update (s.secrets a) .part 0)).sum
def sent : Party G → Vals := (s.fast.pads.lookup a.transcript).getD 0
def message (u : Vals) : Vals :=
  if s.Last a then all s a f + s.macMask a u f.step - ∑ j ∈ (a.transcript.task.signers \ G.corrupt).erase a.party, sent s a j else u
def noted (u : Vals) : List (Transcript G × Vals) := (if s.Last a then [(a.transcript, plainNote s a f + s.macMask a u f.step)] else []) ++ s.fast.notes
def told (y : Vals) (n : List (Transcript G × Vals)) : Vals × State G :=
  State.formed { s with fast.pads := (a.transcript, update (sent s a) a.party y) :: s.fast.pads, fast.notes := n } a f (y + x)
theorem fixed_ideal : fixed g (State.ideal a f x s) = if f.holds (s.last a) then
    (unif Flat).map fun u => told s a f x (message s a f (nth u)) (noted s a f (nth u)) else PMF.pure (0, s) := by
  unfold State.ideal
  dsimp only
  by_cases h : f.holds (s.last a)
  · rw [if_pos h, if_pos h, fixed_bind, fixed_map, fixed_sample, PMF.bind_map]; rfl
  · rw [if_neg h, if_neg h]; rfl
theorem mean_shift (δ : Flat) {F F' : Flat → ℝ≥0∞} (h : ∀ u, F u ≤ F' (u + δ)) : avg (unif Flat) F ≤ avg (unif Flat) F' :=
  (Up.mean_mono _ fun u _ => h u).trans_eq (Up.mean_unif_add δ F')

def Alike (o o' : OutputShares) : Prop := ∀ y, y ≠ .pad → y ≠ .wideMask → o y = o' y
variable {t : Task G} {i : Party G} {o o' : OutputShares} (h : Alike o o')
include h
theorem Alike.two : o .macKeys = o' .macKeys ∧ o .part = o' .part := ⟨h _ nofun nofun, h _ nofun nofun⟩
theorem Alike.shares (t : Task G) (i : Party G) : Alike (additiveShares t i o) (additiveShares t i o') := fun y h1 h2 => by
  simp only [additiveShares, h y h1 h2]
theorem sentW_alike (A ts image) : ((sentW (G := G) A ts image).body o).sum = ((sentW (G := G) A ts image).body o').sum := by
  rw [sentW, briefSent_sum, briefSent_sum]
  exact congrArg _ (funext fun τ => fieldW_congr A τ (h _ nofun nofun))
theorem sentGv_alike (d c ts live w) : ((sentGv t d c ts live w).body o).sum = ((sentGv t d c ts live w).body o').sum := by
  rw [sentGv, briefSent_sum, briefSent_sum]
  exact congrArg _ (funext fun τ => fieldGv_congr t d c ts w τ
    (gvPoint_congr t d _ τ ⟨h _ nofun nofun, h _ nofun nofun, h _ nofun nofun, h _ nofun nofun⟩) h.two)
theorem sentAcc_alike (c live y) : ((sentAcc t i c live y).body o).sum = ((sentAcc t i c live y).body o').sum := by
  rw [sentAcc, briefSent_sum, briefSent_sum]
  exact congrArg _ (funext fun τ => fieldAcc_congr t c live y τ h.two)
theorem sentShut_alike (c live y z) : ((sentShut t i c live y z).body o).sum = ((sentShut t i c live y z).body o').sum := by
  rw [sentShut_sum, sentShut_sum]
  refine congrArg₂ (· + ·) (congrArg _ (funext fun τ => lifted_congr _ τ fun k => ?_))
    (congrArg _ (funext fun τ => shutter_congr t live z τ h.two))
  rw [h (.nonce τ) nofun nofun, h .key nofun nofun]
omit h

theorem rows_zero {l : List ℕ} {n : ℕ × ℕ} {y : ℕ → Vals} (h : ∀ τ ∈ l, cut n (y τ) = 0) : rows l n y = 0 := by
  rw [rows_congr (x' := fun _ => 0) fun τ hτ => (h τ hτ).trans (map_zero (cutL n)).symm]
  have := rows_add l n (fun _ => 0) fun _ => 0
  simp only [add_zero] at this
  exact left_eq_add.1 this
variable {σ : OutputShares}
theorem sentW_zero {A : Mat} {ts : List ℕ} (image) (h : ∀ τ ∈ ts, imageOf A (fun n => (σ (.nonce τ) n).2) = 0) :
    ((sentW (G := G) A ts image).body σ).sum = 0 := by
  rw [sentW, briefSent_sum]
  refine rows_zero fun τ hτ => ?_
  funext k
  simp [fieldW, imaged, h τ hτ, cut, ofQ, nth]
theorem sentGv_zero {d c ts live w} (bare : σ .macKeys = 0 ∧ σ .part = 0) (h : ∀ τ ∈ live, testShare t d ((c τ).getD 0) τ σ = 0) :
    ((sentGv t d c ts live w).body σ).sum = 0 := by
  rw [sentGv, briefSent_sum]
  refine rows_zero fun τ hτ => ?_
  rw [fieldGv_congr t d c ts w τ (o' := 0) ((h τ hτ).trans (half_gvPoint t d _ τ).at_zero.symm) bare,
    (lin_fieldGv t d c ts w τ).map_zero]
  exact map_zero (cutL _)
theorem sentAcc_zero {c live y} (bare : σ .macKeys = 0 ∧ σ .part = 0) : ((sentAcc t i c live y).body σ).sum = 0 := by
  rw [sentAcc, briefSent_sum]
  refine rows_zero fun τ _ => ?_
  rw [fieldAcc_congr t c live y τ (o' := 0) bare, (lin_fieldAcc t c live y τ).map_zero]
  exact map_zero (cutL _)
theorem lin_less {L : OutputShares → Vals} (lin : Lin L) (z : L σ = 0) (c : Twin) (o : OutputShares) : L (o - c • σ) = L o := by
  rw [lin.map_sub, lin.map_smul, z, smul_zero, sub_zero]
theorem shares_less (part : σ .part = 0) (j : Party G) (c : Twin) (o : OutputShares) :
    additiveShares t j (o - c • σ) = additiveShares t j o - (weightIn t.signers j * c) • σ := by
  funext y
  simp only [additiveShares, Pi.sub_apply, Pi.smul_apply]
  split_ifs with e
  · rw [e, part, smul_zero, smul_zero]
  · rw [smul_sub, mul_smul]
end MoulinHelped.Adaptive.UpBrief
