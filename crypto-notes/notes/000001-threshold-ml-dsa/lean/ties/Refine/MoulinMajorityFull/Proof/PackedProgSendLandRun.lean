import Refine.MoulinMajorityFull.Proof.PackedDealRunKept
import Refine.MoulinMajorityFull.Proof.PackedProgLandLoop
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandFacts
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandFine
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandLaterOk
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandLoop
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandRoot
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandSmall
open Common
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog}

theorem fp_zero_ok' : FpOk field.Fp.ZERO := by unfold FpOk field.Fp.ZERO; simp

theorem lfold_vals_ok (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (cl rd : List (ℕ × List field.Fp))
    (F : List (ℕ × ℕ × packed.program.Ends)) (hok : ∀ x ∈ toS, FpOk x) :
    ∀ j, ∀ x ∈ (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j).2.2.2.2.2.2.1, FpOk x := by
  intro j
  induction j with
  | zero => simp [lfold]
  | succ j ih =>
    simp only [lfold]
    generalize lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j = st at ih
    obtain ⟨a, b, s, w, c, tot, vals, lat⟩ := st
    obtain ⟨pl, n, e⟩ := F.getD j (0, 0, .Receives)
    have hp : ∀ x ∈ partW toS s n, FpOk x := by
      intro x hx
      unfold partW at hx
      split at hx
      · rw [List.eq_of_mem_replicate hx]; exact fp_zero_ok'
      · exact hok x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    have hz : ∀ x ∈ List.replicate n field.Fp.ZERO, FpOk x := fun x hx => by
      rw [List.eq_of_mem_replicate hx]; exact fp_zero_ok'
    cases e <;> simp only [lstep] <;> intro x hx <;> rcases List.mem_append.1 hx with hx | hx <;>
      first | exact ih x hx | exact hp x hx | exact hz x hx

theorem landedTo_length (V : Dealt) (r : Broadcast G) (n : ℕ) : (landedTo t V r n).length = placesTo t n := by
  rw [placesTo_eq]; simp [landedTo, valuesTo, List.length_flatMap]

set_option maxHeartbeats 1000000 in
theorem land_walk (hw : System.Platform.numBits = 64) {c : packed.program.Packed}
    (h : Aloft c t seat keeps V vq cov γ n mw ms) (hV : Agrees t n V V') (hz : seat = false → V' = 0)
    (hz' : keeps = false → V' true = 0)
    (to_s to_w clear : Slice field.Fp) (reads : Slice (alloc.vec.Vec field.Fp))
    (hs : to_s.val.map fpOf = if seat then (List.range (Packed.gives t false n)).map (fun g => V' false (Packed.place t false n + g)) else [])
    (hk : to_w.val.map fpOf = if keeps then (List.range (Packed.gives t true n)).map (fun g => V' true (Packed.place t true n + g)) else [])
    (hc : clear.val.map fpOf = if n = 11 then (List.range (t.slots * Packed.openedIn t 11)).map (fun x => ((γ 11).word x).1) else [])
    (ho : (∀ x ∈ to_s.val, FpOk x) ∧ (∀ x ∈ to_w.val, FpOk x) ∧ ∀ x ∈ clear.val, FpOk x)
    (hr : seat = true → reads.val = []) (hfw : mw.Fits (Packed.roots t)) (hfs : ms.Fits (2 * t.slots * Packed.openedIn t n))
    (hkk : ms.kept.length + 2 * t.slots * Packed.openedIn t n < 2 ^ 31) :
    c.receive to_s to_w clear reads ⦃ c' => ∃ (r : packed.program.Packed) (p : program.Program)
      (vals : List field.Fp) (latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize))
      (clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)) (x : alloc.vec.Vec (Usize × Reveal × packed.program.Ends))
      (i2 : Usize) (v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))),
      vals.map fpOf = (List.range (Packed.openedIn t n)).map (landedAt t V' (γ 3) n) ∧ (∀ y ∈ vals, FpOk y) ∧
      Prog.Is p (mw.land (vals.map fpOf)) ∧ Ext c.wide p ∧ p.claims = c.wide.claims ∧ p.received.val = c.wide.claims.val.length ∧
      LaterPost t seat to_s.val to_w.val clear.val c.in_transit (laterOf latV) c.outputs.val.length
        { c with wide := p, in_transit := x, places := i2, clear := clV, reads := rdV, outputs := v5 }
        (mw.land (vals.map fpOf)) ms r ∧
      latV.val.map (fun e => (e.1, e.2.1.val, e.2.2.1.val, e.2.2.2.val)) =
        (landFold c to_s.val clear.val (reads.val.map (·.val)) c.in_transit.val.length).2.2.2.2.2.2.2 ∧
      clV.val.map (fun e => (e.1.val, e.2.val)) = (landFold c to_s.val clear.val (reads.val.map (·.val)) c.in_transit.val.length).1 ∧
      rdV.val.map (fun e => (e.1.val, e.2.val)) = (landFold c to_s.val clear.val (reads.val.map (·.val)) c.in_transit.val.length).2.1 ∧
      x.val = [] ∧ i2.val = c.places.val + Packed.openedIn t n ∧
      v5.val = c.outputs.val ++ List.replicate c.in_transit.val.length (alloc.vec.Vec.new field.Fp) ∧
      c' = { r with reveals := c'.reveals, given := c'.given, given_kept := c'.given_kept } ∧
      c'.reveals.val = r.reveals.val ++ c.in_transit.val.map (·.2.1) ∧
      (c'.given : alloc.vec.Vec field.Fp).val = (r.given : alloc.vec.Vec field.Fp).val ++ to_s.val ∧
      (c'.given_kept : alloc.vec.Vec field.Fp).val = (r.given_kept : alloc.vec.Vec field.Fp).val ++ to_w.val ⦄ := by
  obtain ⟨c0, ms0, hI0, hB0, hn, hKp, hsIs, hsF, hcs, hflat, hpos, hfl, hplc, -, hE, hnx, hbef, haft, hzs, hcons, -⟩ := aloft_unpack h
  have ht := hI0.okT
  have h3 := hI0.round.1
  have hL0 : c.layout = c0.layout := by rw [hcs]
  have hkk0 : c.layout.k.val = t.slots := by rw [hL0]; exact hI0.layout.k
  have hcl0 : c.clear = c0.clear := by rw [hcs]
  have hrd0 : c.reads = c0.reads := by rw [hcs]
  have hR := room_of_ok ht
  have hshow : c0.reveals.val.length ≤ mw.count := by
    rw [← hI0.records.2.1]
    have := hI0.wide.1.landed.1; have := hI0.wide.1.sizes.1; omega
  have hcount : mw.count < 2 ^ 31 := by
    rw [hB0.count, hI0.places.2.1]
    have : placesTo t n + Packed.openedIn t n ≤ placesTo t 12 := by
      unfold placesTo
      rw [← Finset.sum_Ico_succ_top h3]
      exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))
    have := hR.1; omega
  have hFl : c.in_transit.val.length ≤ mw.count := by
    rw [hfl]; have := hI0.wide.1.sizes.1; omega
  have hclr : c.clear.val.length ≤ c0.reveals.val.length := by
    rw [hcl0]
    have := congrArg List.length hI0.clear
    simp only [List.length_map] at this
    rw [this]
    have := List.length_filter_le (fun p => decide (p.2.kind = Kind.Good)) (placed 0 c0.reveals.val)
    have hpl : (placed 0 c0.reveals.val).length = c0.reveals.val.length := by
      simpa using congrArg List.length (placed_snd_w 0 c0.reveals.val)
    omega
  have hrdl : c.reads.val.length ≤ c0.reveals.val.length := by rw [hrd0]; exact hI0.reads.2
  have hok := lstepOk_all ht h3 hn hw to_s.val clear.val (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)))
    (c.reads.val.map (fun e => (e.1.val, e.2.val))) c.in_transit.val hE hflat
    (fun hne => by
      cases seat
      · rw [if_neg (by simp)] at hs; exact absurd (by simpa using hs) hne
      · have := congrArg List.length hs; rw [if_pos rfl] at this; simpa using this)
    (by have := congrArg List.length hc; split_ifs at this ⊢ <;> simpa using this)
    (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega)
  rw [← hkk0] at hok
  unfold packed.program.Packed.receive
  simp only [core.mem.take, bind_tc_ok]
  step*
  obtain ⟨res0, e0, hres0⟩ := spec_imp_exists (land_loop0_spec c.layout.k to_s clear reads c.in_transit c.clear c.reads values
    (by rw [values_post]; rfl) (alloc.vec.Vec.new _) rfl hok)
  obtain ⟨clV, rdV, sV, wV, cV, totV, valsV, latV⟩ := res0
  simp only [e0, bind_tc_ok]
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hres0
  rw [hkk0] at q1 q2 q3 q4 q5 q6 q7 q8
  have hcnt := lfold_counts t.slots to_s.val clear.val (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)))
    (c.reads.val.map (fun e => (e.1.val, e.2.val))) c.in_transit.val hE c.in_transit.val.length le_rfl
  have etk : (c.in_transit.val.map (·.2.1)).take c.in_transit.val.length = c.in_transit.val.map (·.2.1) :=
    List.take_of_length_le (by simp)
  rw [etk, hflat] at hcnt
  obtain ⟨s0, s1, s2⟩ := sides_three ht (γ 3) h3 hn
  obtain ⟨hsL, hkL, hcL⟩ := land_lens hs hk hc
  have hsh := (sides_round ht (γ 3) h3 hn).2
  have hcV : cV.val = clear.val.length := by rw [q5, hcnt.2.2.1, s2, hcL]
  have hsV : to_s.val ≠ [] → sV.val = to_s.val.length := fun hne => by
    rw [q3, hcnt.1, s0]
    cases seat
    · rw [if_neg (by simp)] at hs; exact absurd (by simpa using hs) hne
    · exact (hsL rfl).symm
  have hwV : to_w.val ≠ [] → wV.val = to_w.val.length := fun hne => by rw [q4, hcnt.2.1, s1, hkL hne]
  have htot : totV.val = Packed.openedIn t n := by rw [q6, hcnt.2.2.2, hsh]
  have hcU : cV = clear.len := UScalar.eq_of_val_eq (by rw [hcV]; simp [Slice.len])
  step*
  have hsU : b = false → sV = to_s.len := fun hb => by
    have hne : to_s.val ≠ [] := by
      intro e; rw [hb] at b_post; simp [e] at b_post
    exact UScalar.eq_of_val_eq (by rw [hsV hne]; simp [Slice.len])
  have hif : ∀ (bb : Bool) (x y : Usize), (bb = false → x = y) →
      (if bb = true then ok () else massert (x = y)) = (ok () : Result Unit) := by
    intro bb x y hh; cases bb <;> simp [massert, hh]
  rw [hif b sV to_s.len hsU]
  simp only [bind_tc_ok]
  step*
  have hwU : b1 = false → wV = to_w.len := fun hb => by
    have hne : to_w.val ≠ [] := by
      intro e; rw [hb] at b1_post; simp [e] at b1_post
    exact UScalar.eq_of_val_eq (by rw [hwV hne]; simp [Slice.len])
  rw [hif b1 wV to_w.len hwU]
  simp only [bind_tc_ok]
  step*
  have hvok : ∀ x ∈ (valsV : alloc.vec.Vec field.Fp).val, FpOk x := by
    rw [q7]; exact lfold_vals_ok _ _ _ _ _ _ _ ho.1 _
  have hvals := lfold_vals ht h3 hn to_s.val clear.val (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)))
    (c.reads.val.map (fun e => (e.1.val, e.2.val))) c.in_transit.val hE hflat hs hz (fun i hi hR => by
      have hk := (ends_kind (hE _ (List.getElem_mem hi))).1 hR
      have hmemF : c.in_transit.val[i] ∈ (c0.named.val.take c.next.val).drop c0.next.val := by
        rw [hcons, List.mem_filter]; exact ⟨List.getElem_mem hi, by simp [hk]⟩
      have hmem : c.in_transit.val[i] ∈ c0.named.val := List.mem_of_mem_take (List.mem_of_mem_drop hmemF)
      have h0 := square_place_zero hI0.squares hmem hk
      have hpl := List.getElem_of_eq hplc (by simpa using hi)
      simp only [List.getElem_map] at hpl
      rw [placed_at _ _ (by simpa using hi)] at hpl
      omega) hpos c.in_transit.val.length le_rfl
  rw [etk, hflat, (sides_round ht (γ 3) h3 hn).2, ← q7] at hvals
  have hcw : c.wide = c0.wide := by rw [hcs]
  have hdv : (alloc.vec.Vec.deref (valsV : alloc.vec.Vec field.Fp)).val = (valsV : alloc.vec.Vec field.Fp).val := by
    simp [alloc.vec.Vec.deref]
  have hpre : mw.PreLand ((alloc.vec.Vec.deref (valsV : alloc.vec.Vec field.Fp)).val.map fpOf) := by
    unfold Prog.PreLand
    rw [hdv, hvals, hI0.places.2.2, landedTo_length, List.length_map, List.length_range, hB0.count, hI0.places.2.1]
  have hwI : Prog.Is c.wide mw := by rw [hcw]; exact hI0.wide.1
  subst v3
  step with Prog.Round.land_frame hwI (alloc.vec.Vec.deref valsV) (by rw [hdv]; exact hvok) hpre as ⟨p, hp, hext, hpcl, hpld⟩
  have hpl : c.places.val = placesTo t n := by rw [hcs]; exact hI0.places.1
  have hp12 : placesTo t n + Packed.openedIn t n < 2 ^ 31 := by
    have := hB0.count; rw [hI0.places.2.1] at this; omega
  have hi2b : c.places.val + totV.val ≤ Usize.max := by
    rw [hpl, htot]; have : (2 : ℕ) ^ 40 ≤ Usize.max := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]
    omega
  step as ⟨i2, hi2⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.is_empty, bind_tc_ok]
  have hol : c.outputs.val.length + c.in_transit.val.length ≤ Usize.max := by
    have ho1 : c.outputs.val.length = c0.reveals.val.length := by rw [hcs]; exact hI0.outputs.1
    have : (2 : ℕ) ^ 40 ≤ Usize.max := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]
    omega
  step with land_loop1_spec c.in_transit.len c.outputs (by simpa using hol) as ⟨v5, hv5⟩
  have hcov : c.covers = c0.covers := by rw [hcs]
  have hb2 : (decide ¬(c.covers : alloc.vec.Vec field.Fp).val.isEmpty = true) = seat := by
    have hcc := hI0.covers.1
    have hcp := (coverCount_bounds ht).1
    rw [← hcov] at hcc
    cases seat
    · rw [if_neg (by simp)] at hcc
      unfold wordsP at hcc
      have : (c.covers : alloc.vec.Vec field.Fp).val = [] := List.map_eq_nil_iff.1 hcc
      rw [this]; rfl
    · rw [if_pos rfl] at hcc
      unfold wordsP at hcc
      have : (c.covers : alloc.vec.Vec field.Fp).val ≠ [] := by
        intro e; rw [e] at hcc; have := congrArg List.length hcc; simp at this; omega
      simp [List.isEmpty_iff, this]
  rw [hb2]
  have hmsf : ms.follows = !keeps := by rw [hKp.1]; exact hI0.summed.2.2
  have hmsd : ms.dealt false = 0 ∧ ms.dealt true = (Packed.count t true).1 := by
    rw [hKp.2.1]; exact ⟨hI0.dealt.2.2.1, hI0.dealt.2.2.2⟩
  have hwF : (mw.land ((alloc.vec.Vec.deref (valsV : alloc.vec.Vec field.Fp)).val.map fpOf)).Fine (ptsW t V') :=
    fineW_agree (Prog.Fine.land hI0.wide.2.1 hpre) hV h3 hI0.dealt.1
      (by simp only [Packed.count, Bool.false_eq_true, if_false]; omega)
  have hsF' : ms.Fine (ptsS t V') := fineS_agree hsF hV h3 hmsd.2 (by simp only [Packed.count, if_true]; omega)
  have hlat : latV.val.map (fun e => (e.1, e.2.1.val, e.2.2.1.val, e.2.2.2.val)) =
      (landFold c to_s.val clear.val (reads.val.map (·.val)) c.in_transit.val.length).2.2.2.2.2.2.2 := by
    unfold landFold; rw [hkk0]; exact q8
  have hLok := laterOk_all hw hI0 hn hcs hflat hpos hE hcons to_s to_w clear reads hs hk hc
    (alloc.vec.Vec.deref (valsV : alloc.vec.Vec field.Fp)).val p hp hext latV hlat
    ⟨p, c.summed, c.layout, c.covers, c.kept_q, c.kept, c.zeros, c.ties, c.served, c.named, c.next, x, i2, c.reveals,
      c.given, c.given_kept, c.delta, clV, c.outs, rdV, v5, c.closed⟩ rfl rfl (by rw [hv5]; rfl) hfw hfs hkk hmsf
  step with later_spec ht seat keeps V' to_s to_w clear c.in_transit latV c.outputs.len
    ⟨p, c.summed, c.layout, c.covers, c.kept_q, c.kept, c.zeros, c.ties, c.served, c.named, c.next, x, i2, c.reveals,
      c.given, c.given_kept, c.delta, clV, c.outs, rdV, v5, c.closed⟩
    (mw.land ((alloc.vec.Vec.deref (valsV : alloc.vec.Vec field.Fp)).val.map fpOf)) ms
    (by rw [hL0]; exact hI0.layout) ⟨hp, hwF, hI0.wide.2.2⟩ ⟨hsIs, hsF', hmsf, hmsd⟩ ho
    (fun e => by rw [if_neg (by simp [e])] at hs; simpa using hs) (by simpa using hLok) as ⟨rW, rS, rL, rC, rKq, rK, rZ, rT, rSv, rN, rNx, rF, rP, rSh, rG, rGk, rD, rCl, rO, rR, rOp, rCd⟩
  rename_i hr2
  have hrest := hr2.rest
  simp only [pkOf, packed.program.Packed.mk.injEq] at hrest
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, eSh, eG, eGk, -, -, -, -, -, -⟩ := hrest
  subst eSh eG eGk
  have hmax40 : (2 : ℕ) ^ 40 ≤ Usize.max := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]
  have hshl : c.reveals.val.length + c.in_transit.val.length ≤ Usize.max := by
    have : c.reveals = c0.reveals := by rw [hcs]
    rw [this]; omega
  step with land_loop3_spec c.in_transit c.reveals hshl as ⟨v14, hv14⟩
  have hpd0 := place_diff_le ht (γ 3) false h3 (by omega : n ≤ 12)
  have hpd1 := place_diff_le ht (γ 3) true h3 (by omega : n ≤ 12)
  have hgv0 := gives_le ht (γ 3) false h3 hn
  have hgv1 := gives_le ht (γ 3) true h3 hn
  have hkt := (room_of_ok ht).2.2.2.1
  have hbig : (t.slots + 2) * (placesTo t n + Packed.openedIn t n) < 2 ^ 40 := by
    calc (t.slots + 2) * (placesTo t n + Packed.openedIn t n) ≤ 258 * (placesTo t n + Packed.openedIn t n) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 40 := by omega
  have hcg : c.given = c0.given ∧ c.given_kept = c0.given_kept := by rw [hcs]; exact ⟨rfl, rfl⟩
  have hgl := congrArg List.length hI0.given.1
  have hgkl := congrArg List.length hI0.given.2
  unfold wordsP at hgl hgkl
  rw [← hcg.1] at hgl; rw [← hcg.2] at hgkl
  have htsl := congrArg List.length hs
  have htwl := congrArg List.length hk
  simp only [List.length_map] at hgl hgkl htsl htwl
  have hg1 : (c.given : alloc.vec.Vec field.Fp).val.length + to_s.val.length ≤ Usize.max := by
    have hma := Nat.mul_add (t.slots + 2) (placesTo t n) (Packed.openedIn t n)
    rw [hgl, htsl]; split_ifs <;> (try simp only [List.length_map, List.length_range, List.length_nil]) <;> omega
  have hg2 : (c.given_kept : alloc.vec.Vec field.Fp).val.length + to_w.val.length ≤ Usize.max := by
    have hma := Nat.mul_add (t.slots + 2) (placesTo t n) (Packed.openedIn t n)
    rw [hgkl, htwl]; split_ifs <;> (try simp only [List.length_map, List.length_range, List.length_nil]) <;> omega
  step with Check.secret_extend c.given to_s hg1 as ⟨s7, hs7⟩
  step with Check.secret_extend c.given_kept to_w hg2 as ⟨s8, hs8⟩
  refine ⟨pkOf (rW, rS, rL, rC, rKq, rK, rZ, rT, rSv, rN, rNx, rF, rP, c.reveals, c.given, c.given_kept, rD, rCl, rO, rR, rOp, rCd), p, (alloc.vec.Vec.deref valsV).val, latV, clV, rdV, x, i2, v5,
    by rw [hdv]; exact hvals, by rw [hdv]; exact hvok, hp, hext, hpcl, hpld, hr2, hlat, by unfold landFold; rw [hkk0]; exact q1,
    by unfold landFold; rw [hkk0]; exact q2, x_post, by rw [hi2, htot], hv5, rfl, by rw [hv14]; rfl, hs7, hs8⟩
end Refine.MoulinMajorityFull.Packed
