import Refine.MoulinMajorityFull.Proof.DealRowsLoops
import Refine.MoulinMajorityFull.Proof.DealRowsParts
open Common MoulinMajority.Check
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

set_option maxHeartbeats 1000000 in
theorem deal_rows_spec {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) (hm : m = Moulin.P ∨ m = q)
    (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hs : Small H.l.task) (hnp : NewPoints H.l.task)
    {d : engine.deal.Deal} {b : Bool} (hd : DealIs d H.l.task b) (hdealer : x.place.val < dealersEnd H.l.task)
    (hr64 : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) (hu : DealUnspent H b)
    (hbig : ceilDiv (dealCount H.l.task b m) H.l.task.width * ((allParties H.l.task).length + 1) ≤ Usize.max)
    (hc21 : ceilDiv (dealCount H.l.task b m) H.l.task.width ≤ 2 ^ 21) :
    d.rows I x ⦃ r => Goods L r.val ∧
      r.val.length = ceilDiv (dealCount H.l.task b m) H.l.task.width * (1 + (sentOf H.l.task b x.place.val
        (placesOf H.l.task (dealSide H.l.task b)).1 (placesOf H.l.task (dealSide H.l.task b)).2).length) ∧
      ∀ rr < 1 + (sentOf H.l.task b x.place.val (placesOf H.l.task (dealSide H.l.task b)).1 (placesOf H.l.task (dealSide H.l.task b)).2).length,
      ∀ g < ceilDiv (dealCount H.l.task b m) H.l.task.width,
        (r.val.map L.val).getD (ceilDiv (dealCount H.l.task b m) H.l.task.width * rr + g) 0 =
          rowVal m H b x.place.val (seededOf H.l.task (dealSide H.l.task b) x.place.val)
            (sentOf H.l.task b x.place.val (placesOf H.l.task (dealSide H.l.task b)).1 (placesOf H.l.task (dealSide H.l.task b)).2)
            (if (placesOf H.l.task (dealSide H.l.task b)).1 ≤ x.place.val ∧ x.place.val < (placesOf H.l.task (dealSide H.l.task b)).2
              then G.point H.l.party else 0) rr g ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_party hx.place
  have hside : d.«to» = dealSide H.l.task b := hd.side
  unfold engine.deal.Deal.rows
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with deal_dealings_spec L ok ht hx.group hs hd hm as ⟨count, hcount⟩
  rw [hside]
  step with quorum_seeded_spec ok ht hx.group hs b x.place hpl as ⟨sd, hsd⟩
  step with quorum_places_spec hx.group hs (dealSide H.l.task b) as ⟨pl, hp1, hp2⟩
  step with rows_loop0_spec ok ht hx.group hs hd x hpl pl.start pl.end (by rw [hp1, hp2]; exact placesOf_le _ _) (alloc.vec.Vec.new Usize) (by simp)
    as ⟨sent, hsent⟩
  have hsdv : sd.val.map (·.val) = seededOf H.l.task (dealSide H.l.task b) x.place.val := hsd
  have hsdlt : ∀ y ∈ sd.val, y.val < (allParties H.l.task).length := fun y hy =>
    seededOf_lt ok ht b _ _ (by rw [← hsdv]; exact List.mem_map_of_mem hy)
  have hsdl : sd.val.length ≤ (allParties H.l.task).length := by
    have hw := width_ge ok ht b
    have hle := placesOf_le_length H.l.task (circleSide (dealSide H.l.task b))
    have : sd.val.length = degreeOf H.l.task (dealSide H.l.task b) + 1 := by
      rw [← List.length_map (f := (·.val)), hsdv]; simp [seededOf]
    omega
  have hcs : count.val * sd.val.length ≤ Usize.max := by
    have := Nat.mul_le_mul_left count.val (show sd.val.length ≤ (allParties H.l.task).length + 1 by omega)
    rw [hcount] at this ⊢; omega
  step as ⟨i1, hi1⟩
  obtain ⟨z, ez, hz1, hz2⟩ := spec_imp_exists L.zero
  simp only [ez, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ z i1 (L.clone z) as ⟨v, ev, _⟩
  simp only [secret.Secret.new, bind_tc_ok]
  step with rows_loop1_spec ok hx.group hnp x count sd hsdlt hcs sd.len (by simp) (alloc.vec.Vec.new (Array Usize 2#usize))
    (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new U8) rfl rfl rfl
    as ⟨pairs, starts, nodes, hpa, hst, hno⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have sp : Spells (Rust.toStr "point") "point" := spells_toStr "point" (by decide +kernel)
  have hpl2 : pairs.val.length = sd.val.length := by simpa using congrArg List.length hpa
  have hpv : ∀ k < pairs.val.length, (pairs.val[k]!).val.map (·.val) = [x.place.val, (sd.val[k]!).val] := by
    intro k hk
    have := congrArg (·[k]?) hpa
    have hk2 : k < sd.val.length := by omega
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk2] using this
  have hstl : starts.val.length = sd.val.length := by simpa using congrArg List.length hst
  have hsk : ∀ k < sd.val.length, (starts.val[k]!).val = count.val * k := by
    intro k hk
    have e1 := congrArg (·[k]?) hst
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show k < starts.val.length by omega), List.getElem?_range hk,
      Option.map_some, Option.some.injEq] at e1
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show k < starts.val.length by omega), e1]
  obtain ⟨hpok, hpun⟩ := pairs_fit (m := m) hx ht hdealer hr64 hu hm "point" (by simp) pairs.val (sd.val.map (·.val))
    (by simp [hpl2])
    (fun k hk => by
      rw [hpv k hk]
      simp [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show k < sd.val.length by omega)])
    (fun j hj => by rw [hsdv] at hj; exact ⟨seededOf_lt ok ht b _ _ hj, seeded_ne ok ht b hpl hdealer hj⟩)
  step with deal_add_streams_spec L hm f hx hl hn hd.kept sp true (alloc.vec.Vec.deref pairs)
    (by simpa [alloc.vec.Vec.deref] using hpok) v.slice
    (by intro y hy; have : y ∈ v.val := hy; rw [ev] at this; rw [List.eq_of_mem_replicate this]; exact hz1)
    (alloc.vec.Vec.deref starts) (by simp [alloc.vec.Vec.deref, hpl2, hstl]) count (by rw [hcount]; exact hc21)
    (by
      intro k hk
      have hk2 : k < sd.val.length := by simpa [alloc.vec.Vec.deref, hpl2] using hk
      have eds : (alloc.vec.Vec.deref starts).val = starts.val := by simp [alloc.vec.Vec.deref]
      have evs : (v.slice).val = v.val := rfl
      rw [eds, evs, hsk k hk2, ev, List.length_replicate, hi1]
      have := Nat.mul_le_mul_left count.val (show k + 1 ≤ sd.val.length by omega)
      simp; linarith)
    (fun k hk => by simpa [alloc.vec.Vec.deref, hcount] using hpun k (by simpa [alloc.vec.Vec.deref] using hk))
    as ⟨g1, hg1, hg2, hg3⟩
  have hsentl : ∀ y ∈ sent.val, y.val < (allParties H.l.task).length ∧ y.val ≠ x.place.val := by
    intro y hy
    have : y.val ∈ sentOf H.l.task b x.place.val pl.start.val pl.end.val := by rw [← hsent]; exact List.mem_map_of_mem hy
    simp only [sentOf, List.mem_filter, List.mem_range', decide_eq_true_eq] at this
    have hle := placesOf_le_length H.l.task (dealSide H.l.task b)
    refine ⟨by omega, fun e => this.2.2.2.1 e.symm⟩
  have hsentlen : sent.val.length ≤ (allParties H.l.task).length := by
    have : (sentOf H.l.task b x.place.val pl.start.val pl.end.val).length ≤ pl.end.val - pl.start.val := by
      unfold sentOf; exact (List.length_filter_le _ _).trans (by simp)
    have hle := placesOf_le_length H.l.task (dealSide H.l.task b)
    rw [← hsent, List.length_map] at this; omega
  have edn : (alloc.vec.Vec.deref nodes).val = nodes.val := by simp [alloc.vec.Vec.deref]
  step with points_numbers_spec L (alloc.vec.Vec.deref nodes) as ⟨nd1, hnd1, end1⟩
  step as ⟨i4, hi4⟩
  · have : (allParties H.l.task).length + 1 ≤ Usize.max := by have := hs; unfold Small at this; simp [allParties] at this ⊢; omega
    simp; omega
  step with own_point_spec ok hx hnp pl as ⟨e0, he0⟩
  step as ⟨seats1, hseats1⟩
  · simp [alloc.vec.Vec.with_capacity]; scalar_tac
  step with rows_loop2_spec ok hx.group hnp sent (fun y hy => (hsentl y hy).1) sent.len (by simp) seats1
    (by rw [hseats1]; simp [alloc.vec.Vec.with_capacity]; scalar_tac) as ⟨seats2, hseats2⟩
  step with points_numbers_spec L (alloc.vec.Vec.deref seats2) as ⟨st3, hst3, est3⟩
  have hs2l : seats2.val.length = 1 + sent.val.length := by
    have := congrArg List.length hseats2; simp [hseats1, alloc.vec.Vec.with_capacity] at this; omega
  have hst3l : st3.val.length = 1 + sent.val.length := by
    have := congrArg List.length est3; simp [numL, alloc.vec.Vec.deref] at this; omega
  step with rows_loop3_spec L nd1 hnd1 st3 hst3 st3.len (by simp) (alloc.vec.Vec.with_capacity (alloc.vec.Vec F) st3.len)
    (by simp [alloc.vec.Vec.with_capacity]) as ⟨w1, hw1, hw2⟩
  have hw1l : w1.val.length = 1 + sent.val.length := by
    have := congrArg List.length hw1; simp at this; omega
  step as ⟨i10, hi10⟩
  · have h2 : (w1.len.val : ℕ) = 1 + sent.val.length := by simp [hw1l]
    rw [h2, hcount]
    have := Nat.mul_le_mul_left (ceilDiv (dealCount H.l.task b m) H.l.task.width) (show 1 + sent.val.length ≤ (allParties H.l.task).length + 1 by omega)
    omega
  step with alloc.vec.from_elem_spec _ z i10 (L.clone z) as ⟨v3, ev3, _⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have hg1l : g1.val.length = count.val * sd.val.length := by rw [hg1]; show v.val.length = _; rw [ev]; simp [hi1]
  have hcsd : count.val * sd.val.length / count.val ≤ sd.val.length := Nat.div_le_of_le_mul (by rw [Nat.mul_comm])
  have eg : (alloc.vec.Vec.deref ({ slice := g1 } : alloc.vec.Vec F)).val = g1.val := by simp [alloc.vec.Vec.deref]
  have hsmall : sd.val.length < 2 ^ 32 := by have := allParties_length_le ok ht; omega
  step with points_mix_spec L (alloc.vec.Vec.deref { slice := g1 }) count (alloc.vec.Vec.deref w1) v3.slice
    (Array.make 2#usize [1#usize, count] (by simp)) (by rw [eg]; exact hg2)
    (by simpa [alloc.vec.Vec.deref] using hw2)
    (by intro y hy; have : y ∈ v3.val := hy; rw [ev3] at this; rw [List.eq_of_mem_replicate this]; exact hz1)
    (by rw [eg, hg1l]; omega)
    (by
      rw [eg, hg1l]
      have h1 := allParties_length_le ok ht
      have hU : 2 ^ 16 ≤ Usize.max := by scalar_tac
      have := Nat.mul_le_mul_left 64 (hcsd.trans hsdl)
      omega)
    (by
      intro g hg r hr
      simp [alloc.vec.Vec.deref] at hr
      simp [Array.make]
      have := Nat.mul_le_mul_left count.val (show r + 1 ≤ (allParties H.l.task).length + 1 by omega)
      rw [hcount] at this hg ⊢; nlinarith)
    as ⟨s9, hs9l, hs9g, hs9v⟩
  simp only [core.mem.drop, bind_tc_ok]
  step with rows_loop4_spec x count sent (by
      rw [hcount]; exact (Nat.mul_le_mul_left _ (by omega)).trans hbig) sent.len (by simp)
    (alloc.vec.Vec.with_capacity (Array Usize 2#usize) sent.len) (alloc.vec.Vec.with_capacity Usize sent.len)
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) as ⟨pairs2, starts2, hpa2, hst2⟩
  have hpl2' : pairs2.val.length = sent.val.length := by simpa using congrArg List.length hpa2
  have hstl2 : starts2.val.length = sent.val.length := by simpa using congrArg List.length hst2
  have hsk2 : ∀ k < sent.val.length, (starts2.val[k]!).val = count.val * (1 + k) := by
    intro k hk
    have e1 := congrArg (·[k]?) hst2
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show k < starts2.val.length by omega), List.getElem?_range hk,
      Option.map_some, Option.some.injEq] at e1
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show k < starts2.val.length by omega),
      Option.getD_some]
    rw [e1]; ring
  have hpv2 : ∀ k < pairs2.val.length, (pairs2.val[k]!).val.map (·.val) = [x.place.val, (sent.val[k]!).val] := by
    intro k hk
    have := congrArg (·[k]?) hpa2
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (show k < sent.val.length by omega)] using this
  have sp2 : Spells (Rust.toStr "deal") "deal" := spells_toStr "deal" (by decide +kernel)
  have hs9len : s9.val.length = count.val * (1 + sent.val.length) := by
    have h2 : (w1.len.val : ℕ) = 1 + sent.val.length := by simp [hw1l]
    rw [hs9l]; show v3.val.length = _; rw [ev3, List.length_replicate, hi10, h2]
  obtain ⟨hpok2, hpun2⟩ := pairs_fit (m := m) hx ht hdealer hr64 hu hm "deal" (by simp) pairs2.val (sent.val.map (·.val))
    (by simp [hpl2'])
    (fun k hk => by
      rw [hpv2 k hk]
      simp [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show k < sent.val.length by omega)])
    (fun j hj => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj; exact hsentl y hy)
  step with deal_add_streams_spec L hm f hx hl hn hd.kept sp2 true (alloc.vec.Vec.deref pairs2)
    (by simpa [alloc.vec.Vec.deref] using hpok2)
    s9 hs9g (alloc.vec.Vec.deref starts2) (by simp [alloc.vec.Vec.deref, hpl2', hstl2]) count
    (by rw [hcount]; exact hc21)
    (by
      intro k hk
      have hk2 : k < sent.val.length := by simpa [alloc.vec.Vec.deref, hpl2'] using hk
      have eds : (alloc.vec.Vec.deref starts2).val = starts2.val := by simp [alloc.vec.Vec.deref]
      rw [eds, hsk2 k hk2, hs9len]
      have := Nat.mul_le_mul_left count.val (show 1 + k + 1 ≤ 1 + sent.val.length by omega)
      linarith)
    (fun k hk => by simpa [alloc.vec.Vec.deref, hcount] using hpun2 k (by simpa [alloc.vec.Vec.deref] using hk))
    as ⟨s13, h13l, h13g, h13v⟩
  have hp1' : (placesOf H.l.task (dealSide H.l.task b)).1 = pl.start.val := hp1.symm
  have hp2' : (placesOf H.l.task (dealSide H.l.task b)).2 = pl.end.val := hp2.symm
  rw [hp1', hp2']
  have hsentlen2 : (sentOf H.l.task b x.place.val pl.start.val pl.end.val).length = sent.val.length := by
    rw [← hsent, List.length_map]
  have hc0 : ∀ g < count.val, 0 < count.val := fun g hg => by omega
  have ed1 : (alloc.vec.Vec.deref pairs).val = pairs.val := by simp [alloc.vec.Vec.deref]
  have eds1 : (alloc.vec.Vec.deref starts).val = starts.val := by simp [alloc.vec.Vec.deref]
  have hcol := rows_given H b x count.val (sd.val.map (·.val)) (alloc.vec.Vec.deref pairs).val
    ((alloc.vec.Vec.deref starts).val.map (·.val)) ((v.slice).val.map L.val) (g1.val.map L.val)
    (by show v.val.map L.val = _; rw [ev, hi1]; simp [hz2])
    (by rw [ed1, hpl2]; simp)
    (by
      intro k hk; rw [ed1] at hk ⊢; rw [hpv k hk]
      simp [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show k < sd.val.length by omega)])
    (by
      intro k hk; rw [ed1] at hk
      rw [eds1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
        Option.getD_some, zero_add]
      have := hsk k (by omega); rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
      simpa using this)
    (by rw [List.length_map, hg1l]; simp)
    (fun i hi => by rw [hg3 i (by simpa using hi)])
  rw [hsdv] at hcol
  have hnd : nd1.val.map L.val = (seededOf H.l.task (dealSide H.l.task b) x.place.val).map fun j => (pointAt H.l.task j : ZMod m) := by
    rw [end1, ← hsdv]
    have : (alloc.vec.Vec.deref nodes).val.map (·.val) = sd.val.map (fun j => pointAt H.l.task j.val) := by
      simpa [alloc.vec.Vec.deref] using hno
    simp only [numL]; rw [this]; simp
  have hst3v : st3.val.map L.val = (e0.val :: sent.val.map (fun j => pointAt H.l.task j.val)).map (Nat.cast : ℕ → ZMod m) := by
    rw [est3]; simp only [numL]
    have : (alloc.vec.Vec.deref seats2).val.map (·.val) = e0.val :: sent.val.map (fun j => pointAt H.l.task j.val) := by
      have h := hseats2; simp [hseats1, alloc.vec.Vec.with_capacity] at h; simpa [alloc.vec.Vec.deref] using h
    rw [this]
  have hW : ∀ rr < 1 + (sentOf H.l.task b x.place.val pl.start.val pl.end.val).length,
      ((alloc.vec.Vec.deref w1).val.map fun w => w.val.map L.val).getD rr [] =
        lagrL ((seededOf H.l.task (dealSide H.l.task b) x.place.val).map fun j => (pointAt H.l.task j : ZMod m))
          ((((if pl.start.val ≤ x.place.val ∧ x.place.val < pl.end.val then G.point H.l.party else 0) ::
            (sentOf H.l.task b x.place.val pl.start.val pl.end.val).map (pointAt H.l.task)).getD rr 0 : ℕ) : ZMod m) := by
    have hlist : e0.val :: sent.val.map (fun j => pointAt H.l.task j.val) =
        (if pl.start.val ≤ x.place.val ∧ x.place.val < pl.end.val then G.point H.l.party else 0) ::
          (sentOf H.l.task b x.place.val pl.start.val pl.end.val).map (pointAt H.l.task) := by
      rw [he0, ← hsent, List.map_map]; rfl
    intro rr hrr
    rw [← hlist, ← hnd]
    refine rows_weights L _ st3.val _ _ (by simpa [alloc.vec.Vec.deref] using hw1) hst3v rr ?_
    rw [hsentlen2] at hrr; simp; omega
  have hWl : ((alloc.vec.Vec.deref w1).val.map fun w => w.val.map L.val).length =
      1 + (sentOf H.l.task b x.place.val pl.start.val pl.end.val).length := by
    rw [List.length_map, hsentlen2]; simp [alloc.vec.Vec.deref, hw1l]
  have ed2 : (alloc.vec.Vec.deref pairs2).val = pairs2.val := by simp [alloc.vec.Vec.deref]
  have eds2 : (alloc.vec.Vec.deref starts2).val = starts2.val := by simp [alloc.vec.Vec.deref]
  have hD := rows_deals (m := m) H b x count.val (sent.val.map (·.val)) (alloc.vec.Vec.deref pairs2).val
    ((alloc.vec.Vec.deref starts2).val.map (·.val)) (by rw [ed2, hpl2']; simp)
    (by
      intro k hk; rw [ed2] at hk ⊢; rw [hpv2 k hk]
      simp [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show k < sent.val.length by omega)])
    (by
      intro k hk; rw [ed2] at hk
      rw [eds2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
        Option.getD_some]
      have := hsk2 k (by omega); rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
      simpa using this)
  rw [hsent] at hD
  have hv3 : ((v3.slice).val.map L.val) = List.replicate (count.val * (1 + (sentOf H.l.task b x.place.val pl.start.val
      pl.end.val).length)) 0 := by
    show v3.val.map L.val = _
    have h2 : (w1.len.val : ℕ) = 1 + sent.val.length := by simp [hw1l]
    rw [ev3, hi10, h2, hsentlen2]; simp [hz2]
  refine ⟨h13g, ?_, ?_⟩
  · show s13.val.length = _
    rw [h13l, hs9len, hcount, hsentlen2]
  · rw [← hcount]
    refine rows_assemble H b x.place.val count.val _ _ _ (g1.val.map L.val) (s13.val.map L.val) _ _ hcol hW hWl hD ?_
    intro i hi
    have hi' : i < s9.val.length := by rw [hs9len, ← hsentlen2]; exact hi
    rw [h13v i hi', hs9v, eg, hv3]
    simp [Array.make]

end Refine.MoulinMajorityFull
