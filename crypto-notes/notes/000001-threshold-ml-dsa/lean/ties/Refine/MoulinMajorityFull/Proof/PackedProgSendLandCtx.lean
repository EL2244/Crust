import Refine.MoulinMajorityFull.Proof.PackedProgSendLandRun
open Common Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup}

structure LandCtx (t : MoulinMajority.Task G) (seat keeps : Bool) (V V' : Dealt) (vq : ℕ → Fq) (cov : ℕ → Fp)
    (γ : ℕ → Broadcast G) (n : ℕ) (mw ms : Prog) (c c' : packed.program.Packed)
    (to_s to_w clear : Slice field.Fp) (reads : Slice (alloc.vec.Vec field.Fp))
    (c0 : packed.program.Packed) (ms0 : Prog) (r : packed.program.Packed) (p : program.Program)
    (vals : List field.Fp) (latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize))
    (clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp))
    (x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)) (i2 : Usize)
    (v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) : Prop where
  hw : System.Platform.numBits = 64
  hV : Agrees t n V V'
  hz : seat = false → V' = 0
  hz' : keeps = false → V' true = 0
  hs : to_s.val.map fpOf = if seat then (List.range (gives t false n)).map (fun g => V' false (place t false n + g)) else []
  hk : to_w.val.map fpOf = if keeps then (List.range (gives t true n)).map (fun g => V' true (place t true n + g)) else []
  hc : clear.val.map fpOf = if n = 11 then (List.range (t.slots * openedIn t 11)).map (fun x => ((γ 11).word x).1) else []
  ho : (∀ x ∈ to_s.val, FpOk x) ∧ (∀ x ∈ to_w.val, FpOk x) ∧ ∀ x ∈ clear.val, FpOk x
  hr : seat = true → reads.val = []
  hfw : mw.Fits (roots t)
  hfs : ms.Fits (2 * t.slots * openedIn t n)
  hkk : ms.kept.length + 2 * t.slots * openedIn t n < 2 ^ 31
  hI0 : Is c0 t seat keeps V vq cov γ n mw ms0
  hB0 : Boardable c0 t seat V γ n mw
  hn : n ≤ 11
  hKp : Keeps ms0 ms
  hsIs : Prog.Is c.summed ms
  hsF : ms.Fine (ptsS t V)
  hcs : c = { c0 with next := c.next, zeros := c.zeros, in_transit := c.in_transit, summed := c.summed }
  hflat : flat (c.in_transit.val.map (·.2.1)) = opensIn t (γ 3) n
  hpos : ∀ x ∈ c.in_transit.val, 0 < x.2.1.covers.val.length
  hfl : c.in_transit.val.length = c0.wide.claims.val.length - c0.wide.received.val
  hplc : c.in_transit.val.map (·.1.val) = (placed (placesTo t n) (c.in_transit.val.map (·.2.1))).map (·.1)
  hE : ∀ x ∈ c.in_transit.val, EndsOk x.2.1.kind x.2.2
  hnx : c.next.val ≤ c0.named.val.length
  hbef : ∀ i, c0.next.val ≤ i → i < c.next.val → ∀ e, c0.named.val[i]? = some e → e.1.val < placesTo t n + openedIn t n
  haft : ∀ i, c.next.val ≤ i → ∀ e, c0.named.val[i]? = some e → placesTo t n + openedIn t n ≤ e.1.val
  hzs : c.zeros.val = start t (max (n + 1) 4)
  hcons : (c0.named.val.take c.next.val).drop c0.next.val = c.in_transit.val.filter fun x => x.2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie]
  hlens : c.in_transit.val.map (·.2.1.covers.val.length) = (waitRecs c0.wide).map (·.len.val)
  vals_eq : vals.map fpOf = (List.range (openedIn t n)).map (landedAt t V' (γ 3) n)
  vals_ok : ∀ y ∈ vals, FpOk y
  wide : Prog.Is p (mw.land (vals.map fpOf)) ∧ Ext c.wide p ∧ p.claims = c.wide.claims ∧ p.received.val = c.wide.claims.val.length
  later : LaterPost t seat to_s.val to_w.val clear.val c.in_transit (laterOf latV) c.outputs.val.length
    { c with wide := p, in_transit := x, places := i2, clear := clV, reads := rdV, outputs := v5 } (mw.land (vals.map fpOf)) ms r
  lat : latV.val.map (fun e => (e.1, e.2.1.val, e.2.2.1.val, e.2.2.2.val)) =
    (landFold c to_s.val clear.val (reads.val.map (·.val)) c.in_transit.val.length).2.2.2.2.2.2.2
  clr : clV.val.map (fun e => (e.1.val, e.2.val)) = (landFold c to_s.val clear.val (reads.val.map (·.val)) c.in_transit.val.length).1
  rds : rdV.val.map (fun e => (e.1.val, e.2.val)) = (landFold c to_s.val clear.val (reads.val.map (·.val)) c.in_transit.val.length).2.1
  x_nil : x.val = []
  i2_eq : i2.val = c.places.val + openedIn t n
  v5_eq : v5.val = c.outputs.val ++ List.replicate c.in_transit.val.length (alloc.vec.Vec.new field.Fp)
  out : c' = { r with reveals := c'.reveals, given := c'.given, given_kept := c'.given_kept }
  shows : c'.reveals.val = r.reveals.val ++ c.in_transit.val.map (·.2.1)
  given : (c'.given : alloc.vec.Vec field.Fp).val = (r.given : alloc.vec.Vec field.Fp).val ++ to_s.val
  givenKept : (c'.given_kept : alloc.vec.Vec field.Fp).val = (r.given_kept : alloc.vec.Vec field.Fp).val ++ to_w.val

variable {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp} {γ : ℕ → Broadcast G} {n : ℕ}
  {mw ms : Prog}

theorem land_ctx (hw : System.Platform.numBits = 64) {c : packed.program.Packed}
    (h : Aloft c t seat keeps V vq cov γ n mw ms) (hV : Agrees t n V V') (hz : seat = false → V' = 0)
    (hz' : keeps = false → V' true = 0)
    (to_s to_w clear : Slice field.Fp) (reads : Slice (alloc.vec.Vec field.Fp))
    (hs : to_s.val.map fpOf = if seat then (List.range (gives t false n)).map (fun g => V' false (place t false n + g)) else [])
    (hk : to_w.val.map fpOf = if keeps then (List.range (gives t true n)).map (fun g => V' true (place t true n + g)) else [])
    (hc : clear.val.map fpOf = if n = 11 then (List.range (t.slots * openedIn t 11)).map (fun x => ((γ 11).word x).1) else [])
    (ho : (∀ x ∈ to_s.val, FpOk x) ∧ (∀ x ∈ to_w.val, FpOk x) ∧ ∀ x ∈ clear.val, FpOk x)
    (hr : seat = true → reads.val = []) (hfw : mw.Fits (roots t)) (hfs : ms.Fits (2 * t.slots * openedIn t n))
    (hkk : ms.kept.length + 2 * t.slots * openedIn t n < 2 ^ 31) :
    c.receive to_s to_w clear reads ⦃ c' => ∃ c0 ms0 r p vals latV clV rdV x i2 v5,
      LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5 ⦄ := by
  obtain ⟨c0, ms0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -, a13, a14, a15, a16, a17, a18, a19⟩ := aloft_unpack h
  refine spec_mono (land_walk hw h hV hz hz' to_s to_w clear reads hs hk hc ho hr hfw hfs hkk) ?_
  rintro c' ⟨r, p, vals, latV, clV, rdV, x, i2, v5, w1, w2, w3, w4, w3', w4', w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩
  exact ⟨c0, ms0, r, p, vals, latV, clV, rdV, x, i2, v5, hw, hV, hz, hz', hs, hk, hc, ho, hr, hfw, hfs, hkk, a1, a2, a3, a4,
    a5, a6, a7, a8, a9, a10, a11, a13, a14, a15, a16, a17, a18, a19, w1, w2, ⟨w3, w4, w3', w4'⟩, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩
end Refine.MoulinMajorityFull.Packed
