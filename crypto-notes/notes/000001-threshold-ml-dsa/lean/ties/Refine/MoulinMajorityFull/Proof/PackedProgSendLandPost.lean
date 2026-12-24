import Refine.MoulinMajorityFull.Proof.PackedProgLandClaims
import Refine.MoulinMajorityFull.Proof.PackedProgLandClaimsEv
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutPost
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutTop
import Refine.MoulinMajorityFull.Proof.PackedProgLandPlain
import Refine.MoulinMajorityFull.Proof.PackedProgLandSumPost
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandIsA
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandIsD
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandIsF
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandIsG
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandReads
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed}
  {to_s to_w clear : Slice field.Fp} {reads : Slice (alloc.vec.Vec field.Fp)}
  {c0 : packed.program.Packed} {ms0 : Prog} {r : packed.program.Packed} {p : program.Program}
  {vals : List field.Fp} {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.post (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    ∃ ms', Is c' t seat keeps V' vq cov γ (n + 1) (landW t seat V' (γ 3) n mw) ms' ∧
      ms.Grows ms' (2 * t.slots * openedIn t n) ∧ ms.Quiet ms' ∧ ((∀ w, ms.wait w = false) → ∀ w, ms'.wait w = false) ∧
      ms'.kept.length ≤ ms.kept.length + 2 * t.slots * openedIn t n ∧ Ext c.wide c'.wide ∧ Ext c.summed c'.summed ∧
      c'.wide.claims = c.wide.claims ∧ c'.named = c.named ∧
      (c'.reads.val.map fun e => (e.1.val, e.2.val)) = (c.reads.val.map fun e => (e.1.val, e.2.val)) ++
        ((c.in_transit.val.map (·.1.val)).zip (reads.val.map (·.val))) := by
  have I := H.hI0
  have h3 := I.round.1
  have hn := H.hn
  obtain ⟨fL, fC, fQ, fK, fZ, fT, fS, fN, fNx, fF, fP, fCl, fR, fCd, fW, fSm, fD, fO, fOp, cW, cS, cP, cG, cGk, cCl, cR, cOp,
    cO, cN, cD, rS, rG, rGk⟩ := H.fields
  have hF' : ms.Fine (ptsS t V') := fineS_agree H.hsF H.hV h3 (by rw [H.hKp.2.1]; exact I.dealt.2.2.2)
    (by simp only [count, if_true]; omega)
  have hsum : (c.in_transit.val.map fun e => e.2.1.covers.val.length).sum ≤ openedIn t n := by
    have := sum_lens (l := c.in_transit.val.map (·.2.1)) I.okT h3 hn H.hflat
    simp only [List.map_map, Function.comp_def] at this; omega
  obtain ⟨sIs, sF, sG, sQ, sW, sK⟩ := H.summedPost hF' H.kk0 hsum
  obtain ⟨wIs, hwF, hfol⟩ := H.widePost
  have hwIs : Prog.Is c'.wide (landW t seat V' (γ 3) n mw) := by rw [fW]; exact wIs
  obtain ⟨sm1, sm2, sm3, sm4, sm5, sm6, sm7, sm8, sm9, sm10, sm11, sm12, sm13, sm14, sm15⟩ := H.same
  obtain ⟨lw1, lw2, lw3, lw4⟩ := landW_places (t := t) V' (γ 3) seat n mw
  refine ⟨_, ⟨sm1, sm2, sm3, ⟨hwIs, hwF, hfol⟩, ⟨by rw [fSm]; exact sIs, sF, by rw [sG.same.1, H.hKp.1]; exact I.summed.2.2⟩,
    ⟨by rw [lw4]; exact I.dealt.1, by rw [lw4]; exact I.dealt.2.1, by rw [sG.same.2.2.1, H.hKp.2.1]; exact I.dealt.2.2.1,
      by rw [sG.same.2.2.1, H.hKp.2.1]; exact I.dealt.2.2.2⟩, sm4, sm5, sm6, sm7, sm8, sm9, sm10, sm11, H.isNamed, sm12,
    H.isPlaces, H.isShows, H.isGiven, ?_, H.isClear, H.outsPost, ?_, H.isReads, H.outputsPost, sm13, H.isOk, sm14,
    H.isOkClear, H.isWithin, ?_, sm15, H.isInWide, H.isBoarded, ?_, H.isRecords, ?_⟩, sG, sQ, sW, sK, ?_, ?_, ?_, by rw [fN, cN],
    H.readsPost⟩
  ·
    rw [if_neg (by omega), fD]
    exact H.deltaPost H.roots3 H.rootsN
  ·
    intro e he m hm
    rw [fN, ← cN] at he
    obtain ⟨a, b, d⟩ := H.masksPost e he m hm
    exact ⟨by rw [fW]; exact a, b, d⟩
  ·
    obtain ⟨a, b⟩ := H.plainPost
    refine ⟨by rw [fD]; exact a, fun q => ?_⟩
    unfold outW; rw [fO]; exact b q
  ·
    exact H.landedClaimsPost H.hev
  ·
    have e1 : c'.wide.claims = c.wide.claims := by rw [H.wideClaims.1, cW]
    have e2 : c.wide = c0.wide := by rw [H.hcs]
    rw [e1, e2]; exact I.headPer
  · rw [fW]; exact H.wide.2.1.trans H.later.ext.1
  · rw [fSm]; exact H.later.ext.2
  · rw [H.wideClaims.1, cW]
end Refine.MoulinMajorityFull.Packed
