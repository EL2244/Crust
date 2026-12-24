import Refine.MoulinMajorityFull.Proof.PackedProgMixed
import Refine.MoulinMajorityFull.Proof.PackedProgSendTake
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

theorem show_rec_spec {c : program.Program} {m : Prog} (h : Prog.Is c m) {v : program.Wires} {vv : Wv}
    (hv : IsW c v vv) (pre : m.PreClaim ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ vv) (hq : m.count + vv.len < 2 ^ 32 ∧ m.products + 0 < 2 ^ 32)
    (hl : 0 < vv.len) :
    c.reveal v ⦃ r => Prog.Is r.2 (m.shows vv).2 ∧ Prog.Places r.1 (m.shows vv).1 ∧ Ext c r.2 ∧
      ∃ rec : program.Claims, r.2.claims.val = c.claims.val ++ [rec] ∧ rec.len.val = vv.len ∧ r.2.received = c.received ⦄ := by
  unfold program.Program.reveal
  step with Prog.Vec.Wires.dealt_spec c ⟨0#usize, 0#usize⟩ (by simp) (by simp) as ⟨none1, hnone⟩
  have e0 : wv none1 = ⟨0, 0, 1, 0⟩ := hnone.1.symm
  have hl0 : none1.len.val = 0 := by have := congrArg Wv.len e0; simpa [wv] using this
  obtain ⟨ev, hv2⟩ := hv
  subst ev
  have hn : IsW c none1 (wv none1) := ⟨rfl, hnone.2⟩
  have hr : Prog.Claim.RecOk m c { x := none1, y := none1, v := v, len := v.len, per := 0#u32, less := 0#u32 } := by
    refine ⟨by simp [hl0], rfl, .inr rfl, by simp, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨hn, fun i hi => by omega⟩
    · exact ⟨hn, fun i hi => by omega⟩
    · exact ⟨⟨rfl, hv2⟩, pre.2.2.1⟩
  have pre' : m.PreClaim (wv none1) (wv none1) (wv v) := by rw [e0]; exact pre
  refine spec_mono (Prog.Claim.claim_spec h _ hr pre' (by simpa [hl0, wv] using hq) none) ?_
  rintro ⟨z1, z2⟩ ⟨hz, hp, cl, n1, n2, rfl, hcl⟩
  have e1 : m.claim (wv none1) (wv none1) (wv v) v.len.val (0#u32).val (decide ((0#u32).val = 1)) none = m.shows (wv v) := by
    rw [e0]; rfl
  rw [e1] at hz hp
  have hlv : v.len.val ≠ 0 := by simpa [wv] using Nat.pos_iff_ne_zero.1 hl
  refine ⟨hz, hp, Ext.push List.prefix_rfl List.prefix_rfl _ hcl,
    { x := none1, y := none1, v := v, len := v.len, per := 0#u32, less := 0#u32 }, ?_, by simp [wv], rfl⟩
  rw [hcl, if_neg hlv]

theorem tie_spec (h : Is c t seat keeps V vq cov γ n mw ms) {x : program.Wires} {vx : Wv} (hx : IsW c.wide x vx)
    (hroom : Packed.width t * mixing t + 11 * polysPerUnit t * t.candidates + c.ties.val + vx.len ≤ Packed.width t * (mixing t + tied t))
    (pre : mw.PreClaim ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ vx ∧ 0 < vx.len ∧ c.outs.val.length + 1 < Usize.size ∧
      mw.count + vx.len < 2 ^ 31 ∧ mw.products < 2 ^ 32) :
    c.tie x ⦃ r =>
      Is r.2 t seat keeps V vq cov γ n (mw.shows vx).2 ms ∧ Ext c.wide r.2.wide ∧ mw.Grows (mw.shows vx).2 0 ∧ Same c r.2 ∧
      r.2.outs.val.length = c.outs.val.length + 1 ∧ AddsRecord c r.2 vx.len ∧
      NamesOne c r.2 mw.count .Tie ((List.range vx.len).map fun i =>
        Packed.width t * mixing t + 11 * polysPerUnit t * t.candidates + c.ties.val + i) ∧
      (r.2.named.val.getLast?.bind fun e => outNumber e.2.2) = some c.outs.val.length ∧ r.1.val = c.outs.val.length ⦄ := by
  have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  have hL := h.layout
  have hR := room_of_ok h.okT
  have hz := sized h.okT
  obtain ⟨hpc, hl0, houts, hcnt, hprod⟩ := pre
  have hR1 := hR.1
  simp only [coverCount] at hR1
  have hw0 : 0 < Packed.width t := by
    have := hz.sizes; unfold Packed.width; unfold deg at this; omega
  have hcov : coverDealings t ≤ 2 ^ 21 := hz.counts.2.2.2.2.2.1
  have hw128 : Packed.width t ≤ 128 := by have := hz.sizes.2.2.2.2.1; unfold Packed.width; omega
  have hmt : mixing t + tied t ≤ coverDealings t := by unfold coverDealings; omega
  have hWmt : Packed.width t * (mixing t + tied t) ≤ 128 * 2 ^ 21 := Nat.mul_le_mul hw128 (hmt.trans hcov)
  have hcx : 11 * polysPerUnit t * t.candidates < 2 ^ 20 := by
    obtain ⟨hu1, hu2, -, -, -, -, hu7⟩ := hz.units
    have hk2 := hz.sizes.2.1
    have : polysPerUnit t < 256 := by nlinarith
    nlinarith
  have hnl : c.named.val.length ≤ mw.count := by
    have hnd : (c.named.val.map (·.1.val)).Nodup := h.named.2.1.nodup
    have hsub : (c.named.val.map (·.1.val)).toFinset ⊆ Finset.range mw.count := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      have := h.inWide e he
      simp only [Finset.mem_range]; omega
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at this
    exact this
  set FT := Packed.width t * mixing t + 11 * polysPerUnit t * t.candidates with hFT
  unfold packed.program.Packed.tie
  step with Prog.Vec.Wires.len_spec hx as ⟨len, hlen⟩
  have hfirst : takeFirst c true = FT + c.ties.val := by simp [takeFirst, hL.width, hL.mixing, hL.cx, hFT]
  have hend : takeEnd c true = Packed.width t * (mixing t + tied t) := by simp [takeEnd, hL.width, hL.mixing, hL.tied]
  step with take_spec c len true (by rw [hfirst, hend, hlen]; omega) (by rw [hend]; omega)
    (by rw [hL.width, hL.mixing, hL.tied, hL.cx]; omega) (by simp only [if_true]; rw [hlen]; omega)
    (by rw [hL.width]; exact hw0) as ⟨covers, c1, hcov1, hc1, hties1⟩
  simp only [if_true] at hc1 hties1
  rw [hfirst, hlen] at hcov1
  have hcl1 : c1.layout = c.layout := by rw [hc1]
  have hsv1 : c1.served = c.served := by rw [hc1]
  have hnm1 : c1.named = c.named := by rw [hc1]
  have hsb1 : ∀ x, servedBit c1 x = servedBit c x := fun x => by simp [servedBit, hsv1]
  have hdv : (alloc.vec.Vec.deref covers).val = covers.val := by simp [alloc.vec.Vec.deref]
  have hcvals : (alloc.vec.Vec.deref covers).val.map (·.val) = (List.range vx.len).map (FT + c.ties.val + ·) := by
    rw [hdv]; exact hcov1
  have hmemc : ∀ x ∈ (alloc.vec.Vec.deref covers).val, FT + c.ties.val ≤ x.val ∧ x.val < FT + c.ties.val + vx.len := by
    intro x hx
    have : x.val ∈ (alloc.vec.Vec.deref covers).val.map (·.val) := List.mem_map_of_mem hx
    rw [hcvals] at this
    obtain ⟨i, hi, hix⟩ := List.mem_map.1 this
    simp at hi; omega
  have hfree : ∀ x ∈ (alloc.vec.Vec.deref covers).val, servedBit c1 x.val = false := by
    intro x hx
    obtain ⟨h1, h2⟩ := hmemc x hx
    rw [hsb1, h.served.2 x.val (by omega)]
    simp only [decide_eq_false_iff_not, List.mem_flatMap, List.mem_map, not_exists, not_and]
    intro e he y hy hyx
    have := h.tieCovers e he y hy (by omega) (by omega)
    omega
  step with serve_once_spec (hcl1 ▸ hL) hR (alloc.vec.Vec.deref covers) (by rw [hsv1]; exact h.served.1)
    (fun x hx => by have := hmemc x hx; omega) (by rw [hcvals]; exact List.nodup_range.map (fun a b e => by omega)) hfree
    as ⟨c2, hc2, hc2l, hc2b⟩
  have hw2 : c2.wide = c.wide := by rw [hc2, hc1]
  rw [hw2]
  step with show_rec_spec h.wide.1 hx hpc (by omega) hl0 as ⟨places, p, hs1, hs2, hs3, rec, hrec, hreclen, hrecl⟩
  step with Prog.Vec.Wires.dealt_spec c.wide ⟨0#usize, 0#usize⟩ (by simp) (by simp) as ⟨z, hzw⟩
  have e0 : wv z = ⟨0, 0, 1, 0⟩ := by simpa [Wv.run] using hzw.1.symm
  have hzl : z.len.val = 0 := by have := congrArg Wv.len e0; simpa [wv] using this
  have hzli : z.listed.val = 0 := by
    have := congrArg Wv.listed e0; simpa [wv] using this
  have hou2 : c2.outs = c.outs := by rw [hc2, hc1]
  have hnm2 : c2.named = c.named := by rw [hc2, hc1]
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  have hsh : (mw.shows vx).1 = (mw.count, mw.count + vx.len) := by simp [Prog.shows, Prog.claim]
  have hpl0 : places.start.val = mw.count := by
    have := hs2; rw [hsh] at this; simp only [Prog.Places] at this; exact this.1
  have hg : mw.Grows (mw.shows vx).2 0 := by unfold Prog.shows; exact Prog.claim_grows mw _ _ _ _ _ _ _
  have hf0 := h.wide.2.1
  have hmz : mw.Made ⟨0, 0, 1, 0⟩ := fun i hi => by simp at hi
  have hfine : (mw.shows vx).2.Fine (ptsW t V) := by
    unfold Prog.shows; exact claim_fine' hf0 hmz hmz hpc.2.2.1 (by simp) (by simp) (.inr le_rfl) _ _
  have hpos : ∀ r ∈ p.claims.val, 0 < r.len.val := hs3.2.2.2 h.records.1
  have hsum2 : c2.summed = c.summed := by rw [hc2, hc1]
  have hnx2 : c2.next = c.next := by rw [hc2, hc1]
  have hrd2 : c2.reads = c.reads := by rw [hc2, hc1]
  have hsh2 : c2.reveals = c.reveals := by rw [hc2, hc1]
  have hop2 : c2.outputs = c.outputs := by rw [hc2, hc1]
  have hly2 : c2.layout = c.layout := by rw [hc2, hc1]
  have hti2 : c2.ties.val = c.ties.val + vx.len := by rw [hc2, ← hlen]; exact hties1
  have hcl2 : c2.ties = c1.ties := by rw [hc2]
  have hcvl : (alloc.vec.Vec.deref covers).val.length = vx.len := by
    have := congrArg List.length hcvals; simpa using this
  refine ⟨Is.addNamed h (e := (places.start, { kind := .Tie, covers := covers }, .Clear c2.outs.len)) ?_ hg hfine, hs3, hg,
    ⟨hly2, hsum2, hnx2, hrd2, hsh2, hop2⟩, by simp [hv, hou2], ⟨rec, hrec, hreclen, hrecl⟩, ⟨?_, ?_⟩, ?_, by simp [hou2]⟩
  · have hpre3 : c.wide.claims.val <+: p.claims.val := hs3.2.2.1
    refine ⟨⟨hs1, hg.claims⟩, ⟨hpre3, hrecl, hpos⟩, ⟨hpl0, ?_, ?_⟩, ⟨?_, trivial⟩, ⟨?_, fun x hx => ?_⟩, ⟨?_, fun x => ?_⟩,
      .inr ⟨?_, z, ?_, hzl, hzli⟩, ?_, ?_, ?_, ?_, hs3, fun mm hmm => by cases hmm⟩
    · simpa [hdv] using (show 0 < (alloc.vec.Vec.deref covers).val.length by omega)
    · have : (mw.shows vx).2.count = mw.count + vx.len := by simp [Prog.shows, Prog.claim, Prog.count]
      rw [this]; simpa [hdv] using (show (alloc.vec.Vec.deref covers).val.length ≤ vx.len by omega)
    · simp
    · rw [← hdv, hcvals]; exact List.nodup_range.map (fun a b e => by omega)
    · rw [← hdv] at hx
      obtain ⟨h1, h2⟩ := hmemc x hx
      refine ⟨by omega, ?_⟩
      simp only [namedCovers, List.mem_flatMap, List.mem_map, not_exists, not_and]
      intro e he y hy hyx
      have := h.tieCovers e he y hy (by omega) (by omega)
      omega
    · show c2.served.val.length = _; rw [hc2l, hsv1]
    · show servedBit c2 x = _
      rw [hc2b, hsb1, hdv]
    · simp [outNumber, hou2]
    · show v.val = _; rw [hv, hou2]
    · show c2.ties.val = _; rw [hti2]; simp only [if_true]; rw [← hdv, hcvl]
    · show v1.val = _; rw [hv1, hnm2]
    · intro y hy h1 h2
      rw [← hdv] at hy
      have := hmemc y hy
      show y.val < _ + c2.ties.val
      omega
    · rw [hc2, hc1]
  · show (v1.val.map _) = _
    have hcv' : covers.val.map (·.val) = (List.range vx.len).map (FT + c.ties.val + ·) := by rw [← hdv]; exact hcvals
    rw [hv1, hnm2]; simp [hpl0, hcv']
  · show c.named.val <+: v1.val
    rw [hv1, hnm2]; exact List.prefix_append _ _
  · rw [hv1]; simp [outNumber, hou2]

end Refine.MoulinMajorityFull.Packed
