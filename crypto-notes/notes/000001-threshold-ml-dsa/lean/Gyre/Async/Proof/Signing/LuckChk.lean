import Gyre.Async.Proof.Signing.LuckChkKeygen
import Gyre.Async.Proof.Signing.LuckDef
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Luck Gyre.Async.Hiding
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L]

def noChk (c : Ctx Fq (V L) ℕ) : Ctx Fq (V L) ℕ :=
  chkSwap c (fun _ _ _ _ _ _ _ _ => []) fun _ _ _ _ _ _ _ => ⟨0, 0⟩
def withW (c : Ctx Fq (V L) ℕ) (w : Digest ℕ (V L) → ℕ → V L) : Ctx Fq (V L) ℕ := { c with digestW := w }
theorem swap_noChk (c : Ctx Fq (V L) ℕ) : c = chkSwap (noChk c) c.chkMasked c.chkForms := rfl
theorem noChk_withW (c : Ctx Fq (V L) ℕ) : noChk c = withW (noChk c) c.digestW := rfl

theorem claims_withW (c : Ctx Fq (V L) ℕ) (w) : claims (withW c w) = claims c := by
  funext s i prev
  simp only [claims, Deal.coordClaims, withW]
theorem sums_noChk {c : Ctx Fq (V L) ℕ} [Fintype L] {dg : Digest ℕ (V L)} {θ : Fin 28 → L}
    (hw : ∀ v, c.digestW dg v = algebraMap L _ (digestWeight 28 θ v)) (h : c.LuckySums dg) :
    (withDigest (noChk c) 28 θ).LuckySums dg ∧ ∃ η vals k, dg.sums.length = ((noChk c).circ.prods dg.sid η vals k).length := by
  refine ⟨Own.luckySums_dig (c := noChk c) hw h, ?_⟩
  obtain ⟨vals, hm, e, -⟩ := h
  obtain ⟨k, hk⟩ := pre_of_mul _ hm.2.2
  have hm := hm.2.2
  rw [hk] at e hm
  simp only [Ctx.stepVals, Ctx.preVals, shapeOn_one] at e
  rw [if_pos (show c.circ.mode _ _ k = .mul from hm), List.length_map] at e
  exact ⟨_, _, _, e⟩
end Gyre.Async.Base.Luck
