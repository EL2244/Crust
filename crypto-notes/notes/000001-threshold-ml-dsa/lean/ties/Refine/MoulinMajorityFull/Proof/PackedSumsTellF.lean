import Refine.MoulinMajorityFull.Proof.PackedSumsEntries
import Refine.MoulinMajorityFull.Proof.PackedSumsTellA
import Refine.MoulinMajorityFull.Proof.PackedSumsTellD
import Refine.MoulinMajorityFull.Proof.PackedSumsTellE
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]
variable {lay : packed.sums.Layout} {ds ss : List ℕ} {dg wd ct : ℕ}

theorem layout_tell_proof (hw64 : System.Platform.numBits = 64) (L : Laws I m) (h : SumsIs lay ds ss dg wd ct)
    (hf : Fits ds ss wd ct) (hm : Distinct m ds) (hdg : dg ≤ 255)
    (dealer : U8) (streams «at» : Slice F) (hs : ∀ x ∈ streams.val, L.good x) (ha : ∀ x ∈ «at».val, L.good x)
    (hsl : dealingsN wd ct * (othersN ss dealer.val).length ≤ streams.val.length)
    (hal : «at».val.length ≤ 256) (hr0 : 0 < ss.length) :
    lay.tell I dealer streams «at» ⦃ res =>
      let D := dealingsN wd ct; let d := dealer.val
      let z : ℕ → ℕ → ZMod m := fun o g => (streams.val.map L.val).getD (D * o + g) 0
      if d ∈ ds then
        (∀ x ∈ res.own.val, L.good x) ∧ (∀ x ∈ res.entries.val, L.good x) ∧ (∀ x ∈ res.at.val, L.good x) ∧
        res.own.val.map L.val = (List.range D).map (fun g => polyZ ss dg d z g (if d ∈ ss then (d : ZMod m) else 0)) ∧
        res.entries.val.map L.val = entriesZ ss dg d D z ∧
        res.at.val.map L.val = (List.range D).flatMap (fun g => («at».val.map L.val).map (polyZ ss dg d z g))
      else res.own.val = [] ∧ res.entries.val = [] ∧ res.at.val = [] ⦄ := by
  have hmx := usize64 hw64
  have hsm := hf.small
  have hss := ss_small hf
  have hsn : lay.parties.val.Nodup := parties_nodup h hf
  have hsl' := parties_len h
  have hdl : lay.dealers.val.length = ds.length := by rw [← h.dealers, List.length_map]
  have hdn : lay.dealers.val.Nodup := by have := hf.ds_nodup; rw [← h.dealers] at this; exact this.of_map _
  obtain ⟨t, et, ht1, ht2⟩ := spec_imp_exists L.zero
  unfold packed.sums.Layout.tell
  step with layout_dealings_spec h as ⟨D, hD⟩
  step with sums_place_vec_spec lay.dealers hdn dealer as ⟨i, hi⟩
  have hmem : dealer ∈ lay.dealers.val ↔ dealer.val ∈ ds := by rw [← h.dealers, val_mem]
  split
  · rename_i e
    have hnm : dealer ∉ lay.dealers.val := by
      intro hm'; rw [if_pos hm'] at hi
      have : i.val = lay.dealers.val.length := by rw [e]; simp
      have := List.idxOf_lt_length_iff.2 hm'; omega
    simp only [secret.Secret.new, bind_tc_ok, spec_ok]
    rw [if_neg (fun x => hnm (hmem.2 x))]
    simp [alloc.vec.Vec.new]
  · rename_i e
    have hdm : dealer ∈ lay.dealers.val := by
      by_contra hm'; rw [if_neg hm'] at hi; exact e (UScalar.eq_of_val_eq (by rw [hi]; simp))
    have hiv : i.val = lay.dealers.val.idxOf dealer := by rw [hi, if_pos hdm]
    have hil : i.val < ds.length := by rw [hiv, ← hdl]; exact List.idxOf_lt_length_iff.2 hdm
    step with tell_others_spec lay.parties dealer (alloc.vec.Vec.len lay.parties) (by simp) as ⟨oth, hoth⟩
    step with sums_has_spec (alloc.vec.Vec.deref lay.parties) dealer as ⟨b, hb⟩
    have hOP : (if b = true then (do let i2 ← Std.lift (UScalar.hcast .I64 dealer); I.small i2) else I.ZERO) ⦃ r =>
        L.good r ∧ L.val r = if dealer ∈ lay.parties.val then ((dealer.val : ℕ) : ZMod m) else 0 ⦄ := by
      rw [Check.deref_val] at hb
      by_cases hbt : b = true
      · have hin : dealer ∈ lay.parties.val := by rw [hb] at hbt; simpa using hbt
        rw [if_pos hbt, if_pos hin]; simp only [Std.lift, bind_tc_ok]; exact small_u8 L dealer
      · have hin : dealer ∉ lay.parties.val := by intro x; apply hbt; rw [hb]; simpa using x
        rw [if_neg hbt, if_neg hin]; exact L.zero
    step with hOP as ⟨op, hop1, hop2⟩
    have hr : (alloc.vec.Vec.len lay.parties).val = ss.length := by simp [hsl']
    have hfirst : (if D < alloc.vec.Vec.len lay.parties then ok D else ok (alloc.vec.Vec.len lay.parties)) ⦃ f =>
        f.val = min D.val (alloc.vec.Vec.len lay.parties).val ⦄ := by
      split
      · rename_i hlt; simp only [spec_ok]; have : D.val < (alloc.vec.Vec.len lay.parties).val := hlt; omega
      · rename_i hlt; simp only [spec_ok]; have : ¬ D.val < (alloc.vec.Vec.len lay.parties).val := hlt; omega
    step with hfirst as ⟨fst, hfst⟩
    have honn : oth.val.Nodup := by rw [hoth]; exact hsn.filter _
    have hdeg := h.degree
    step with tell_turns_spec L lay.parties oth hsn honn lay.degree dealer «at» ha op hop1 fst
      (by rw [hdeg, hmx]; omega) (by rw [hfst, hmx]; simp [hsl']; omega) fst as ⟨ts, htsl, hts⟩
    have hdi : ds.getD i.val 0 = dealer.val := by
      rw [hiv, ← h.dealers, getD_val, List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hdm), List.getElem_idxOf]
    set cD : ℕ → ℕ := fun b => cntT lay.parties.val dg ss.length dealer b (dealingsN wd ct) with hcD
    have htf : (fun b => tellsN ds ss dg (dealingsN wd ct) i.val b) = cD := by
      funext b
      have := tellsN_cntT lay.parties.val hsn ds dg (dealingsN wd ct) dealer i.val hdi b (by rw [hsl']; exact hr0)
      rw [← h.parties, this, hsl']
    set A := ((List.range i.val).map fun a => ((List.range ss.length).map fun b => tellsN ds ss dg (dealingsN wd ct) a b).sum).sum
    have hsN : ∀ j ≤ ss.length, (lay.starts.val.map (·.val)).getD ((ss.length + 1) * i.val + j) 0 = A + blockAt cD j := by
      intro j hj
      rw [h.starts, startsN_getD ds ss dg _ i.val j hil hj, ← htf]; rfl
    have hstl : lay.starts.val.length = (ss.length + 1) * ds.length := by
      have := congrArg List.length h.starts; simp [startsN] at this; exact this
    have hidxr : (ss.length + 1) * i.val + ss.length < lay.starts.val.length := by
      rw [hstl]; have : (ss.length + 1) * i.val + (ss.length + 1) ≤ (ss.length + 1) * ds.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hil
      omega
    have hsget : ∀ (x : Usize) (n : ℕ) (hn : n < lay.starts.val.length), x = lay.starts.val[n] →
        x.val = (lay.starts.val.map (·.val)).getD n 0 := by
      intro x n hn e
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hn, e]; rfl
    have hbig : (ss.length + 1) * i.val + ss.length ≤ Usize.max := by have := lay.starts.property; omega
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨base, hbase⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    have hi3v : i3.val = (ss.length + 1) * i.val := by rw [hi3, hi2, hr]
    have hi6v : i6.val = (ss.length + 1) * i.val + ss.length := by rw [hi6, hi5, hi4, hr]
    have hbv : base.val = A + blockAt cD 0 := by
      rw [hsget base _ (by rw [hi3v]; omega) hbase, hi3v, ← hsN 0 (Nat.zero_le _)]; rfl
    have h7v : i7.val = A + blockAt cD ss.length := by
      rw [hsget i7 _ (by rw [hi6v]; omega) hi7, hi6v, hsN ss.length le_rfl]
    step as ⟨i8, hi8⟩
    · rw [hbv, h7v]; have := blockAt_mono cD (Nat.zero_le ss.length); omega
    have hi8v : i8.val = blockAt cD ss.length := by
      rw [hi8, hbv, h7v]; have : blockAt cD 0 = 0 := rfl; omega
    simp only [et, bind_tc_ok, secret.Secret.new]
    step with alloc.vec.from_elem_spec _ t i8 (L.clone t) as ⟨ent, hent, hentl⟩
    step with tell_next_spec lay.starts (alloc.vec.Vec.len lay.parties) i base (by rw [hr]; exact hidxr)
      (by
        intro j hj
        rw [hr] at hj ⊢
        rw [hsN j hj, hbv]
        have := blockAt_mono cD (Nat.zero_le j); omega) as ⟨nx, hnx⟩
    have hDb : D.val ≤ 2 ^ 26 + 128 := by
      rw [hD]; unfold dealingsN
      split_ifs
      · omega
      · simp only [MoulinMajority.Check.ceilDiv]; exact (Nat.div_le_self _ _).trans (by omega)
    step with alloc.vec.from_elem_spec _ t D (L.clone t) as ⟨ov, hov, hovl⟩
    step as ⟨i10, hi10⟩
    step with alloc.vec.from_elem_spec _ t i10 (L.clone t) as ⟨vv, hvv, hvvl⟩
    step as ⟨i11, hi11⟩
    step with alloc.vec.from_elem_spec _ t i11 (L.clone t) as ⟨cv, hcv, hcvl⟩
    have hgood : ∀ (n : Usize) (v : alloc.vec.Vec F), v.val = List.replicate n.val t → Goods L v.val := by
      intro n v hv x hx; rw [hv] at hx; rw [List.eq_of_mem_replicate hx]; exact ht1
    have hoth' : oth.val.length = (othersN ss dealer.val).length := by
      rw [hoth, ← h.parties]; unfold othersN; rw [List.filter_map, List.length_map]; congr 1
      apply List.filter_congr; intro y _
      simp only [Function.comp, ne_eq, decide_eq_decide]
      exact not_congr ⟨fun e => by rw [e], fun e => map_val_injective e⟩
    have hN : ∀ s (hs : s < nx.val.length), (nx.val[s]).val = blockAt cD s + cntT lay.parties.val dg (alloc.vec.Vec.len lay.parties).val dealer s 0 := by
      intro s hs
      have hsl2 : s < ss.length := by have := congrArg List.length hnx; simp at this; rw [← hr]; omega
      have := congrArg (·[s]?) hnx
      simp only [List.getElem?_map, List.getElem?_eq_getElem hs, List.getElem?_range (show s < (alloc.vec.Vec.len lay.parties).val by rw [hr]; exact hsl2),
        Option.map_some, Option.some.injEq] at this
      rw [this, hr, hsN s hsl2.le, hbv]
      simp [cntT, blockAt]
    have hpos : ∀ g < D.val, ∀ s < (alloc.vec.Vec.len lay.parties).val,
        lay.parties.val.getD s 0#u8 ∈ tlAt lay.parties.val dg (alloc.vec.Vec.len lay.parties).val dealer g →
        blockAt cD s + cntT lay.parties.val dg (alloc.vec.Vec.len lay.parties).val dealer s g < blockAt cD ss.length := by
      intro g hg s hs ht
      rw [hr] at hs ht ⊢
      have h1 := cntT_lt lay.parties.val dg ss.length dealer s (show g < dealingsN wd ct by rw [← hD]; exact hg) ht
      have h2 := blockAt_mono cD (show s + 1 ≤ ss.length by omega)
      rw [blockAt_succ] at h2
      have : cD s = cntT lay.parties.val dg ss.length dealer s (dealingsN wd ct) := rfl
      omega
    have hinj : ∀ g < D.val, ∀ g' < D.val, ∀ s < (alloc.vec.Vec.len lay.parties).val, ∀ s' < (alloc.vec.Vec.len lay.parties).val,
        lay.parties.val.getD s 0#u8 ∈ tlAt lay.parties.val dg (alloc.vec.Vec.len lay.parties).val dealer g →
        lay.parties.val.getD s' 0#u8 ∈ tlAt lay.parties.val dg (alloc.vec.Vec.len lay.parties).val dealer g' →
        blockAt cD s + cntT lay.parties.val dg (alloc.vec.Vec.len lay.parties).val dealer s g =
          blockAt cD s' + cntT lay.parties.val dg (alloc.vec.Vec.len lay.parties).val dealer s' g' → s = s' := by
      intro g hg g' hg' s hs s' hs' ht ht' e
      rw [hr] at ht ht' e
      exact block_inj cD (cntT_lt lay.parties.val dg ss.length dealer s (show g < dealingsN wd ct by rw [← hD]; exact hg) ht)
        (cntT_lt lay.parties.val dg ss.length dealer s' (show g' < dealingsN wd ct by rw [← hD]; exact hg') ht') e
    have hts' : ∀ q (hq : q < ts.val.length), TurnIs L lay.parties.val oth.val (toldB lay.parties.val dg q dealer) (L.val op) «at».val (ts.val[q]) := by
      intro q hq; have := hts q hq; rw [hdeg] at this; exact this
    refine Aeneas.Std.WP.spec_bind (tell_loop3_spec L lay.parties oth hsn dealer hoth ds hm (fun x hx => by rw [← h.parties] at hss; exact hf.ss_sub _ (by rw [← h.parties]; exact List.mem_map_of_mem hx))
      dg hdg streams hs «at» D (alloc.vec.Vec.len lay.parties) (by simp) (by rw [hr]; exact hr0)
      (by rw [hD, hoth']; exact hsl) (L.val op) ts (by rw [htsl, hfst]) hts' (blockAt cD) (blockAt cD ss.length) hpos hinj
      ent nx ov vv cv (by
        have hnxl : nx.val.length = (alloc.vec.Vec.len lay.parties).val := by have := congrArg List.length hnx; simpa using this
        refine ⟨hgood _ _ hent, by rw [hent]; simp [hi8v], fun g hg => absurd hg (by omega), hnxl, hN,
          hgood _ _ hov, by rw [hov]; simp [hD], fun g hg => absurd hg (by omega),
          hgood _ _ hvv, by rw [hvv]; simp [hi10, hD], fun g hg => absurd hg (by omega),
          hgood _ _ hcv, by rw [hcv]; simp [hi11, hdeg]⟩)) ?_
    rintro ⟨e3, o3, v3⟩ ⟨nx', cl', T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13⟩
    dsimp only at T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 ⊢
    refine (spec_ok _).2 ?_
    rw [if_pos (hmem.1 hdm)]
    have hz : zS L streams.val D.val = fun o g => (streams.val.map L.val).getD (dealingsN wd ct * o + g) 0 := by
      unfold zS; rw [hD]
    rw [hz, h.parties] at T3 T8 T11
    have hiff : dealer ∈ lay.parties.val ↔ dealer.val ∈ ss := by rw [← h.parties, val_mem]
    have hopv : L.val op = if dealer.val ∈ ss then ((dealer.val : ℕ) : ZMod m) else 0 := by
      rw [hop2]; by_cases hd : dealer ∈ lay.parties.val
      · rw [if_pos hd, if_pos (hiff.1 hd)]
      · rw [if_neg hd, if_neg (fun x => hd (hiff.2 x))]
    refine ⟨T6, T1, T9, ?_, ?_, ?_⟩
    · apply List.ext_getElem
      · simp [T7, hD]
      · intro g h1 h2
        have hg : g < D.val := by rw [hD]; simpa using h2
        have := T8 g hg
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by rw [T7]; exact hg)] at this
        simp only [Option.map_some, Option.getD_some] at this
        rw [List.getElem_map, List.getElem_map, List.getElem_range, this, hopv]
    · have hpred : ∀ s g, decide (ss.getD s 0 ∈ toldN ss dg dealer.val g) =
          decide (lay.parties.val.getD s 0#u8 ∈ tlAt lay.parties.val dg ss.length dealer g) := by
        intro s g
        have : ss.getD s 0 ∈ toldN ss dg dealer.val g ↔ lay.parties.val.getD s 0#u8 ∈ tlAt lay.parties.val dg ss.length dealer g := by
          rw [← h.parties, getD_val, ← toldN_mod, List.length_map, ← mem_toldB_val _ hsn]
          unfold tlAt; rw [hsl']
        exact decide_eq_decide.2 this
      have hoN : othersN ss dealer.val = oth.val.map (·.val) := by
        rw [hoth, ← h.parties]; unfold othersN; rw [List.filter_map]; congr 1
        apply List.filter_congr; intro y _
        simp only [Function.comp, ne_eq, decide_eq_decide]
        exact not_congr ⟨fun e => map_val_injective e, fun e => by rw [e]⟩
      unfold entriesZ
      have hfm : ∀ {β : Type} (l : List ℕ) (f : ℕ → List β), l.flatMap f = (List.range l.length).flatMap (fun k => f (l.getD k 0)) := by
        intro β l f
        have hO' : (List.range l.length).map (fun k => l.getD k 0) = l := by simpa using map_range_getD l id
        conv_lhs => rw [← hO']
        rw [List.flatMap_map]
      rw [hfm]
      apply block_list _ ss.length cD
      · intro s hs
        rw [List.length_map]
        show _ = cntT lay.parties.val dg ss.length dealer s (dealingsN wd ct)
        unfold cntT
        congr 1
        apply List.filter_congr; intro g _; exact hpred s g
      · rw [List.length_map, T2]
      · intro s hs c hc h1 h2
        rw [← List.getD_eq_getElem _ 0 h1]
        have hfe : (List.range (dealingsN wd ct)).filter (fun g => decide (ss.getD s 0 ∈ toldN ss dg dealer.val g)) =
            (List.range (dealingsN wd ct)).filter (fun g => decide (lay.parties.val.getD s 0#u8 ∈ tlAt lay.parties.val dg ss.length dealer g)) := by
          apply List.filter_congr; intro g _; exact hpred s g
        simp only [List.getElem_map, hfe]
        set Lf := (List.range (dealingsN wd ct)).filter (fun g => decide (lay.parties.val.getD s 0#u8 ∈ tlAt lay.parties.val dg ss.length dealer g)) with hLf
        have hcL : c < Lf.length := hc
        have hmemL : Lf[c] ∈ Lf := List.getElem_mem hcL
        have hcnt : cntT lay.parties.val dg ss.length dealer s Lf[c] = c := count_before _ (dealingsN wd ct) c hcL
        generalize Lf[c] = gc at hmemL hcnt ⊢
        rw [hLf, List.mem_filter, List.mem_range] at hmemL
        have htold : lay.parties.val.getD s 0#u8 ∈ tlAt lay.parties.val dg ss.length dealer gc := by simpa using hmemL.2
        rw [hr] at T3
        have := T3 gc (by rw [hD]; exact hmemL.1) s hs htold
        rw [hcnt] at this
        have hss' : ss.getD s 0 = (lay.parties.val.getD s 0#u8).val := by rw [← h.parties, getD_val]
        rw [this, hoN, hss', idxOf_map_val]
    · have hbc : ∀ g, blockAt (fun _ => «at».val.length) g = «at».val.length * g := by
        intro g; induction g with
        | zero => rfl
        | succ g ih => rw [blockAt_succ, ih]; ring
      apply block_list _ (dealingsN wd ct) (fun _ => «at».val.length)
      · intro g _; simp
      · rw [List.length_map, T10, hbc, hD, Nat.mul_comm]
      · intro g hg c hc h1 h2
        rw [← List.getD_eq_getElem _ 0 h1, hbc]
        have := T11 g (by rw [hD]; exact hg) c hc
        simp only [List.map_map] at this ⊢
        rw [this, List.getElem_map, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]; rfl
end Refine.MoulinMajorityFull.Packed
