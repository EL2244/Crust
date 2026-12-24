import Refine.MoulinMajorityFull.Proof.PackedProgSendLandPost
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog}

theorem land_spec (hw : System.Platform.numBits = 64) {c : packed.program.Packed}
    (h : Aloft c t seat keeps V vq cov γ n mw ms) (hV : Agrees t n V V') (hz : seat = false → V' = 0)
    (hz' : keeps = false → V' true = 0)
    (to_s to_w clear : Slice field.Fp) (reads : Slice (alloc.vec.Vec field.Fp))
    (hs : to_s.val.map fpOf = if seat then (List.range (gives t false n)).map (fun g => V' false (place t false n + g)) else [])
    (hk : to_w.val.map fpOf = if keeps then (List.range (gives t true n)).map (fun g => V' true (place t true n + g)) else [])
    (hc : clear.val.map fpOf = if n = 11 then (List.range (t.slots * openedIn t 11)).map (fun x => ((γ 11).word x).1) else [])
    (ho : (∀ x ∈ to_s.val, FpOk x) ∧ (∀ x ∈ to_w.val, FpOk x) ∧ ∀ x ∈ clear.val, FpOk x)
    (hr : seat = true → reads.val = []) (hfw : mw.Fits (roots t)) (hfs : ms.Fits (2 * t.slots * openedIn t n))
    (hkk : ms.kept.length + 2 * t.slots * openedIn t n < 2 ^ 31) :
    c.receive to_s to_w clear reads ⦃ c' => ∃ ms', Is c' t seat keeps V' vq cov γ (n + 1) (landW t seat V' (γ 3) n mw) ms' ∧
      ms.Grows ms' (2 * t.slots * openedIn t n) ∧ ms.Quiet ms' ∧ ((∀ w, ms.wait w = false) → ∀ w, ms'.wait w = false) ∧
      ms'.kept.length ≤ ms.kept.length + 2 * t.slots * openedIn t n ∧ Ext c.wide c'.wide ∧ Ext c.summed c'.summed ∧
      c'.wide.claims = c.wide.claims ∧ c'.named = c.named ∧
      (c'.reads.val.map fun e => (e.1.val, e.2.val)) = (c.reads.val.map fun e => (e.1.val, e.2.val)) ++
        ((c.in_transit.val.map (·.1.val)).zip (reads.val.map (·.val))) ⦄ := by
  refine spec_mono (land_ctx hw h hV hz hz' to_s to_w clear reads hs hk hc ho hr hfw hfs hkk) ?_
  rintro c' ⟨c0, ms0, r, p, vals, latV, clV, rdV, x, i2, v5, H⟩
  exact H.post

end Refine.MoulinMajorityFull.Packed
