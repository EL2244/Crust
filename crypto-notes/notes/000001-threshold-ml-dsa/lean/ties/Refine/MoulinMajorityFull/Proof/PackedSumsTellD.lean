import Refine.MoulinMajorityFull.Proof.PackedSumsTellB
import Refine.MoulinMajorityFull.Proof.PackedSumsTellC
import Refine.MoulinMajorityFull.Proof.PackedSumsTellDefs
import Refine.MoulinMajorityFull.Proof.PackedSumsTellLen
import Refine.MoulinMajorityFull.Proof.PackedSumsTellMath
import Refine.MoulinMajorityFull.Proof.PackedSumsTurnNew
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

theorem tell_loop3_spec (L : Laws I m) (seatsV othersV : alloc.vec.Vec U8) (hsn : seatsV.val.Nodup) (dealer : U8)
    (ho : othersV.val = seatsV.val.filter (fun x => decide (x ≠ dealer))) (ds : List ℕ) (hm : Distinct m ds)
    (hss : ∀ x ∈ seatsV.val, x.val ∈ ds) (dg : ℕ) (hdg : dg ≤ 255) (streams : Slice F) (hsg : ∀ x ∈ streams.val, L.good x)
    (atS : Slice F) (D r : Usize)
    (hr : r.val = seatsV.val.length) (hr0 : 0 < r.val) (hst : D.val * othersV.val.length ≤ streams.val.length)
    (ownV : ZMod m) (ts : alloc.vec.Vec (packed.sums.Turn F)) (htsl : ts.val.length = min D.val r.val)
    (hts : ∀ q (hq : q < ts.val.length), TurnIs L seatsV.val othersV.val (toldB seatsV.val dg q dealer) ownV atS.val (ts.val[q]))
    (N0 : ℕ → ℕ) (E0 : ℕ)
    (hpos : ∀ g < D.val, ∀ s < r.val, seatsV.val.getD s 0#u8 ∈ tlAt seatsV.val dg r.val dealer g →
      N0 s + cntT seatsV.val dg r.val dealer s g < E0)
    (hinjG : ∀ g < D.val, ∀ g' < D.val, ∀ s < r.val, ∀ s' < r.val, seatsV.val.getD s 0#u8 ∈ tlAt seatsV.val dg r.val dealer g →
      seatsV.val.getD s' 0#u8 ∈ tlAt seatsV.val dg r.val dealer g' →
      N0 s + cntT seatsV.val dg r.val dealer s g = N0 s' + cntT seatsV.val dg r.val dealer s' g' → s = s')
    (ent : alloc.vec.Vec F) (nx : alloc.vec.Vec Usize) (ow vs cl : secret.Secret (alloc.vec.Vec F))
    (h0 : TellAt L seatsV.val othersV.val dg r.val dealer streams.val D.val atS.val ownV N0 E0 0 (ent, nx, ow, vs, cl)) :
    packed.sums.Layout.tell_loop3 I { start := 0#usize, «end» := D } streams atS D r ts ent nx ow vs cl ⦃ res =>
      ∃ nx' cl', TellAt L seatsV.val othersV.val dg r.val dealer streams.val D.val atS.val ownV N0 E0 D.val
        (res.1, nx', res.2.1, res.2.2, cl') ⦄ := by
  unfold packed.sums.Layout.tell_loop3
  refine span_loop _ (TellAt L seatsV.val othersV.val dg r.val dealer streams.val D.val atS.val ownV N0 E0) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro g it it' ⟨e1, n1, o1, v1, c1⟩ hg en ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12, j13⟩
    simp only [packed.sums.Layout.tell_loop3.body, en, bind_tc_ok]
    dsimp only at j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 ⊢
    have hq : g.val % r.val < ts.val.length := by
      rw [htsl]; have := Nat.mod_lt g.val hr0; have := Nat.mod_le g.val r.val; omega
    step as ⟨i, hi⟩
    step as ⟨tn, htn⟩
    have hT : TurnIs L seatsV.val othersV.val (toldB seatsV.val dg (g.val % r.val) dealer) ownV atS.val tn := by
      rw [htn]; simp only [hi]; exact hts _ hq
    have hfl : tn.fixing.val.length ≤ dg + 1 := by
      have := congrArg List.length hT.fixing
      simp only [List.length_map] at this
      rw [this]
      have e := map_filter_range_idx othersV.val (by rw [ho]; exact hsn.filter _)
        (fun y => decide (y ∉ toldB seatsV.val dg (g.val % r.val) dealer)) id
      simp only [List.map_id] at e
      rw [e, List.length_map, ho]
      exact fixing_len seatsV.val hsn dg (g.val % r.val) dealer
    have hfxb : ∀ k ∈ tn.fixing.val, D.val * k.val + g.val < streams.val.length := by
      intro k hk
      have hk' : k.val ∈ tn.fixing.val.map (·.val) := List.mem_map_of_mem hk
      rw [hT.fixing, List.mem_filter, List.mem_range] at hk'
      have : D.val * k.val + D.val ≤ D.val * othersV.val.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk'.1
      have hgD : g.val < D.val := by simpa using hg
      omega
    step with tell_column_spec L streams hsg D g tn.fixing hfxb c1 (by rw [j13]; exact hfl) j12 as ⟨c2, hc1, hc2, hc3⟩
    have hgD : g.val < D.val := by simpa using hg
    have hTV : ∀ x, weighL (lagrL ((othersV.val.filter (fun y => decide (y ∉ toldB seatsV.val dg (g.val % r.val) dealer))).map
        (fun y => ((y.val : ℕ) : ZMod m))) x) (c2.val.map L.val) =
        polyZ (seatsV.val.map (·.val)) dg dealer.val (zS L streams.val D.val) g.val x := by
      intro x
      apply turn_value L seatsV.val hsn ds hm hss dg (g.val % r.val) dealer othersV.val ho streams.val D.val g.val
        (by rw [← hr]) (tn.fixing.val.map (·.val)) hT.fixing
      · rw [List.length_map, hc3, List.map_map]; rfl
      · rw [List.length_map, List.length_map, hc1, j13]; exact hfl
    step as ⟨c3, hc3'⟩
    subst hc3'
    have hc3l : c3.val.length = dg + 1 := by rw [hc1]; exact j13
    step with L.dot (alloc.vec.Vec.deref tn.to_own) (alloc.vec.Vec.deref c3) (by rw [Check.deref_val]; exact hT.own_good)
      (by rw [Check.deref_val]; exact hc2) (by rw [Check.deref_val, Check.deref_val, hc3l]; omega) as ⟨tw, htw1, htw2⟩
    have htw : L.val tw = polyZ (seatsV.val.map (·.val)) dg dealer.val (zS L streams.val D.val) g.val ownV := by
      rw [htw2, Check.deref_val, Check.deref_val, dotOf_eq_weighL, hT.own_val, hTV]
    step as ⟨o2, dmb, ho2, hdmb⟩
    subst ho2 hdmb
    step as ⟨old, back, hold, hback⟩
    set tl := toldB seatsV.val dg (g.val % r.val) dealer with htl
    have htlsub : ∀ x ∈ tl, x ∈ seatsV.val := toldB_sub _ _ _ _
    have htlnd : tl.Nodup := toldB_nodup _ hsn _ _ _
    have htlo : ∀ x ∈ tl, x ∈ othersV.val := by
      intro x hx; rw [ho, List.mem_filter]; refine ⟨htlsub x hx, ?_⟩
      have : x ≠ dealer := by intro e; subst e; exact toldB_not_dealer seatsV.val dg (g.val % r.val) x hx
      simpa using this
    have hsal : tn.parties_at.val.length = tl.length := by have := congrArg List.length hT.parties_at; simpa using this
    have htal : tn.told_at.val.length = tl.length := by have := congrArg List.length hT.told_at; simpa using this
    have httl : tn.to_told.val.length = tl.length := by have := congrArg List.length hT.told_val; simpa using this
    have hsaV : tn.parties_at.val.map (·.val) = tl.map (fun x => seatsV.val.idxOf x) := by
      rw [hT.parties_at]; apply List.map_congr_left; intro x hx; rw [if_pos (htlsub x hx)]
    have htaV : tn.told_at.val.map (·.val) = tl.map (fun x => othersV.val.idxOf x) := by
      rw [hT.told_at]; apply List.map_congr_left; intro x hx; rw [if_pos (htlo x hx)]
    have hsa_mem : ∀ s ∈ tn.parties_at.val, ∃ x ∈ tl, s.val = seatsV.val.idxOf x := by
      intro s hs
      have : s.val ∈ tn.parties_at.val.map (·.val) := List.mem_map_of_mem hs
      rw [hsaV, List.mem_map] at this
      obtain ⟨x, hx, e⟩ := this; exact ⟨x, hx, e.symm⟩
    have hgetS : ∀ x ∈ tl, seatsV.val.getD (seatsV.val.idxOf x) 0#u8 = x := by
      intro x hx
      have hl := List.idxOf_lt_length_iff.2 (htlsub x hx)
      rw [List.getD_eq_getElem _ _ hl, List.getElem_idxOf]
    have hN0 : ∀ s ∈ tn.parties_at.val, N0 s.val + cntT seatsV.val dg r.val dealer s.val g.val < e1.val.length := by
      intro s hs
      obtain ⟨x, hx, e⟩ := hsa_mem s hs
      rw [j2]
      refine hpos g.val hgD s.val (by rw [e, hr]; exact List.idxOf_lt_length_iff.2 (htlsub x hx)) ?_
      rw [e, hgetS x hx]; exact hx
    step with tell_entries_spec L streams hsg D g c3 hc2 (by rw [hc3l]; omega) tn.parties_at tn.told_at tn.to_told
      hT.told_good (by rw [hsal, htal]) (by rw [hsal, httl])
      (by
        intro o ho'
        have : o.val ∈ tn.told_at.val.map (·.val) := List.mem_map_of_mem ho'
        rw [htaV, List.mem_map] at this
        obtain ⟨x, hx, e⟩ := this
        have hxl : othersV.val.idxOf x < othersV.val.length := List.idxOf_lt_length_iff.2 (htlo x hx)
        rw [← e]
        have : D.val * othersV.val.idxOf x + D.val ≤ D.val * othersV.val.length := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hxl
        omega)
      (fun s => N0 s + cntT seatsV.val dg r.val dealer s g.val) n1 j5
      (by
        intro s hs
        obtain ⟨x, hx, e⟩ := hsa_mem s hs
        rw [j4, e, hr]; exact List.idxOf_lt_length_iff.2 (htlsub x hx))
      (by
        rw [hsaV]
        refine htlnd.map_on ?_
        intro x hx y hy e
        have := congrArg (seatsV.val.getD · 0#u8) e
        simp only [hgetS x hx, hgetS y hy] at this
        exact this)
      e1 j1 hN0
      (by
        intro s hs s' hs' e
        obtain ⟨x, hx, ex⟩ := hsa_mem s hs
        obtain ⟨y, hy, ey⟩ := hsa_mem s' hs'
        have hsl : s.val < r.val := by rw [ex, hr]; exact List.idxOf_lt_length_iff.2 (htlsub x hx)
        have hsl' : s'.val < r.val := by rw [ey, hr]; exact List.idxOf_lt_length_iff.2 (htlsub y hy)
        apply UScalar.eq_of_val_eq
        exact hinjG g.val hgD g.val hgD s.val hsl s'.val hsl' (by rw [ex, hgetS x hx]; exact hx)
          (by rw [ey, hgetS y hy]; exact hy) e) as ⟨e2, n2, k1, k2, k3, k4, k5, k6⟩
    have htal2 : tn.to_at.val.length = atS.val.length := by have := congrArg List.length hT.at_val; simpa using this
    have hvl0 : atS.val.length * g.val + atS.val.length ≤ atS.val.length * D.val := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hgD
    have hvl : atS.val.length * g.val + atS.val.length ≤ (show alloc.vec.Vec F from v1).val.length := by
      rw [j10, Nat.mul_comm D.val]; exact hvl0
    step with tell_values_spec L atS c3 hc2 (by rw [hc3l]; omega) g tn.to_at hT.at_good (by rw [htal2])
      v1 j9 hvl as ⟨v2, l1, l2, l3⟩
    have htlAt : tlAt seatsV.val dg r.val dealer g.val = tl := rfl
    have hsa_iff : ∀ s < r.val, s ∈ tn.parties_at.val.map (·.val) ↔ seatsV.val.getD s 0#u8 ∈ tl := by
      intro s hs
      rw [hsaV, List.mem_map]
      constructor
      · rintro ⟨x, hx, e⟩; rw [← e, hgetS x hx]; exact hx
      · intro hm; refine ⟨_, hm, ?_⟩
        have hs' : s < seatsV.val.length := by rw [← hr]; exact hs
        rw [List.getD_eq_getElem _ _ hs']
        have := List.get_idxOf hsn ⟨s, hs'⟩
        simpa [List.get_eq_getElem] using this
    refine ⟨_, rfl, k1, by rw [k2, j2], ?_, by rw [k5, j4], ?_, ?_, ?_, ?_, l2, by rw [l1, j10], ?_, hc2, hc3l⟩
    · intro g' hg' s hs hts
      by_cases hgg : g' = g.val
      · subst hgg
        rw [htlAt] at hts
        set x := seatsV.val.getD s 0#u8 with hx
        have ht : tl.idxOf x < tl.length := List.idxOf_lt_length_iff.2 hts
        have htl' : tl[tl.idxOf x] = x := List.getElem_idxOf ht
        have hsat : (tn.parties_at.val.getD (tl.idxOf x) 0#usize).val = s := by
          have := congrArg (·[tl.idxOf x]?) hsaV
          simp only [List.getElem?_map, List.getElem?_eq_getElem (show tl.idxOf x < tn.parties_at.val.length by omega),
            List.getElem?_eq_getElem ht, Option.map_some, Option.some.injEq, htl'] at this
          rw [List.getD_eq_getElem _ _ (by omega), this, hx]
          have hs' : s < seatsV.val.length := by rw [← hr]; exact hs
          rw [List.getD_eq_getElem _ _ hs']
          have := List.get_idxOf hsn ⟨s, hs'⟩
          simpa [List.get_eq_getElem] using this
        have := k3 (tl.idxOf x) (by omega)
        rw [hsat] at this
        rw [this]
        unfold entryAt
        have hta_t : (tn.told_at.val.map (·.val)).getD (tl.idxOf x) 0 = othersV.val.idxOf x := by
          rw [htaV, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, htl']
        have htt_t : (tn.to_told.val.map fun v => v.val.map L.val).getD (tl.idxOf x) [] =
            lagrL ((othersV.val.filter (fun y => decide (y ∉ tl))).map (fun y => ((y.val : ℕ) : ZMod m))) ((x.val : ℕ) : ZMod m) := by
          rw [hT.told_val, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, htl']
        rw [hta_t, htt_t, hTV]
        rfl
      · have hlt : g' < g.val := by omega
        have hne : ∀ t < tn.parties_at.val.length,
            N0 (tn.parties_at.val.getD t 0#usize).val + cntT seatsV.val dg r.val dealer (tn.parties_at.val.getD t 0#usize).val g.val ≠
            N0 s + cntT seatsV.val dg r.val dealer s g' := by
          intro t ht e
          have hmt : tn.parties_at.val.getD t 0#usize ∈ tn.parties_at.val := by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
          obtain ⟨y, hy, ey⟩ := hsa_mem _ hmt
          have hyl : (tn.parties_at.val.getD t 0#usize).val < r.val := by rw [ey, hr]; exact List.idxOf_lt_length_iff.2 (htlsub y hy)
          have hts' : seatsV.val.getD (tn.parties_at.val.getD t 0#usize).val 0#u8 ∈ tlAt seatsV.val dg r.val dealer g.val := by
            rw [ey, hgetS y hy]; exact hy
          have := hinjG g.val hgD g' (by omega) _ hyl s hs hts' hts e
          rw [this] at e
          have := cntT_lt seatsV.val dg r.val dealer s hlt hts
          omega
        rw [k4 _ hne]
        exact j3 g' hlt s hs hts
    · intro s hs
      have hs' : s < r.val := by rw [k5, j4] at hs; exact hs
      rw [k6 s hs, cntT_succ, htlAt]
      by_cases hm : seatsV.val.getD s 0#u8 ∈ tl
      · rw [if_pos ((hsa_iff s hs').2 hm), if_pos hm]; ring
      · rw [if_neg (fun x => hm ((hsa_iff s hs').1 x)), if_neg hm]; ring
    · intro y hy; rw [hback, alloc.vec.Vec.set_val_eq] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | hy
      · exact j6 y hy
      · rw [hy]; exact htw1
    · rw [hback]; simp [j7]
    · intro g' hg'
      rw [hback, alloc.vec.Vec.set_val_eq]
      by_cases hgg : g' = g.val
      · subst hgg
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set_self (by omega)]
        simp [htw]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set_ne (Ne.symm hgg), ← List.getElem?_map,
          ← List.getD_eq_getElem?_getD]
        exact j8 g' (by omega)
    · intro g' hg' q hq'
      rw [l3]
      by_cases hgg : g' = g.val
      · subst hgg
        rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
        have hqa : q < tn.to_at.val.length := by rw [htal2]; exact hq'
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hqa]
        simp only [Option.map_some, Option.getD_some]
        have := congrArg (·[q]?) hT.at_val
        simp only [List.getElem?_map, List.getElem?_eq_getElem hqa, List.getElem?_eq_getElem hq', Option.map_some,
          Option.some.injEq] at this
        rw [this, hTV]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq']; rfl
      · have hlt : g' < g.val := by omega
        have : ¬ (atS.val.length * g.val ≤ atS.val.length * g' + q ∧ atS.val.length * g' + q < atS.val.length * g.val + atS.val.length) := by
          rintro ⟨h1, -⟩
          have : atS.val.length * g' + atS.val.length ≤ atS.val.length * g.val := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
          omega
        rw [if_neg this]
        exact j11 g' hlt q hq'
  · rintro it it' ⟨e1, n1, o1, v1, c1⟩ en I0
    simp only [packed.sums.Layout.tell_loop3.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n1, c1, I0⟩
end Refine.MoulinMajorityFull.Packed
