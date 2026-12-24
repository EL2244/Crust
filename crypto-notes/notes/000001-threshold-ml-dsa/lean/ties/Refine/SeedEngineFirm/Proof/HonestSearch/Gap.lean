import Refine.SeedEngineFirm.Proof.HonestSearch.GapSums
import Refine.SeedEngineFirm.Proof.HonestSearch.GapLink
import Refine.SeedEngineFirm.Proof.HonestSearch.Stood
/-! # The gap of a true preparer -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open SeedEngineFirm.Proof.Bridge SeedEngineFirm.Proof.Safe
variable {R T : Type} [CommRing R] {C : Dead R T} {v : View R} {o : Own R} {m len : ℕ} {y : Linked} {aes : Cipher} {d : Dying}

/-- The sum that the field gap names. -/
def gapRight (C : Dead R T) (v : View R) (o : Own R) (s : ℕ) : R :=
  (((gaps v.P C.whole).filter (·.2 = s)).map fun a => whole C v o (gap C v a.1 a.2) + (gap C v a.1 a.2).constant).sum -
    if s = 0 ∧ C.whole = .F then ((summed v.P).zipIdx.map fun a => (sumOf C v 5 a.2 0).elim 0 (whole C v o) + ∑ i ∈ Finset.range
      (node v.P a.1.mu.val).count.val, laneWeight C v (a.2, i) * C.lane .Residue (shownAt v.P v.x a.1.place.val) i).sum else 0
theorem summed_mod {P : Plan} {a} (h : SummedOk P a) : modOf P a.tie.val = 0 := by
  obtain ⟨-, -, -, -, -, -, w, e, k, -⟩ := h
  simp [modOf, e, k.2.1]
theorem owners_sum (K : TieRing C m) (G : GapReady v y) (F : Facts v.toSeen len) (B : BatchOk v.P) {s} (hs : s < v.P.terms.slots.val) :
    (((gaps v.P C.whole).filter (·.2 = s)).map fun a => whole C v o (gap C v a.1 a.2) + (gap C v a.1 a.2).constant).sum =
      (if s = 0 then ((dealers v.P).map fun d => ((d.sums.val.filter (·.modulus.val = m)).map (notePart C v m)).sum).sum else 0) -
        ∑ i ∈ range v.P.ties.val.length with Direct v.P i C.whole, tiePart C v i s := by
  have L := G.link.1
  rw [filter_sum, gaps, filter_sum, show (List.range _ ×ˢ List.range _ : List (ℕ × ℕ)) = (List.range _).flatMap fun a => (List.range _).map (a, ·) from rfl,
    flat_total, range_total, sum_congr rfl (g := fun a => whole C v o (gap C v a s) + (gap C v a s).constant) fun a _ => ?_]
  · simp only [gap_owner K G B.dealers.1, sum_sub_distrib]
    congr 1
    · split
      · exact fiber_sum _ (fun d : Dealer => d.owner.val) _ fun d hd => dealer_lt F.plan.1.toFramed (L.dealers d hd)
      · exact sum_const_zero
    · simp only [sum_filter]
      refine sum_comm.trans (sum_congr rfl fun i hi => ?_)
      by_cases D : Direct v.P i C.whole
      · obtain ⟨a, ha, e⟩ := (F.ties i (mem_range.1 hi)).2 _ D
        rw [if_pos D, sum_eq_single a (fun b _ ne => if_neg fun c => ne (Nat.pow_right_injective le_rfl (c.2.symm.trans e)))
          fun n => absurd (mem_range.2 ha) n, if_pos ⟨D, e⟩]
      · simp [D]
  rw [List.map_map, range_total, sum_eq_single s (fun b _ ne => by simp [ne]) fun n => absurd (mem_range.2 hs) n]
  simp only [Function.comp_def, decide_true, if_true]
  split
  · rfl
  next no =>
  simp only [decide_eq_true_eq, not_or] at no
  have zero : ∑ i ∈ range v.P.ties.val.length with Direct v.P i C.whole ∧ owners v.P i = 2 ^ a, tiePart C v i s = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun k hk => absurd ⟨i, mem_range.1 (mem_filter.1 hi).1, (mem_filter.1 hi).2.1,
      (mem_filter.1 hi).2.2, _, bang_mem (mem_range.1 (mem_filter.1 hk).1), (mem_filter.1 hk).2⟩ no.2
  rw [gap_owner K G B.dealers.1, zero, sub_zero]
  split
  swap
  · rfl
  refine (List.sum_eq_zero fun z hz => ?_).symm
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
  obtain ⟨hc, ec⟩ := List.mem_filter.1 hc
  rw [List.filter_eq_nil_iff.2 fun u hu e => no.1 ⟨‹_›, ?_⟩]
  · rfl
  have : u.modulus.val ∈ c.sums.val.map (·.modulus.val) := List.mem_map_of_mem hu
  rw [(L.dealers c hc).moduli] at this
  obtain ⟨l, hl, el⟩ := of_decide_eq_true (List.mem_filter.1 this).2
  obtain ⟨lt, ow⟩ := (B.dealers.2.2 c hc l).1 hl
  exact ⟨_, bang_mem lt, (congrArg (·.val) ow).trans (of_decide_eq_true ec), (congrArg gapRing (el.trans (of_decide_eq_true e))).trans K.whole.1.symm⟩
theorem summed_sum (K : TieRing C m) (G : GapReady v y) (B : BatchOk v.P) (side : C.whole = .F → ∀ a ∈ summed v.P, ∀ w ∈ sides v.P a.tie.val,
    ∀ i < (node v.P w).count.val, point C v.toSeen w i = point C v.toSeen a.mu.val i + C.lane .Residue (shownAt v.P v.x a.place.val) i) (s) :
    ∑ i ∈ range v.P.ties.val.length with modOf v.P i = m ∧ ∃ a ∈ summed v.P, a.tie.val = i, tiePart C v i s =
      if s = 0 ∧ C.whole = .F then ((summed v.P).zipIdx.map fun a => (sumOf C v 5 a.2 0).elim 0 (whole C v o) + ∑ i ∈ Finset.range
        (node v.P a.1.mu.val).count.val, laneWeight C v (a.2, i) * C.lane .Residue (shownAt v.P v.x a.1.place.val) i).sum else 0 := by
  obtain ⟨nd, -, ok, -⟩ := B.search.sums
  obtain ⟨z, hz, -⟩ := G.link.2.2
  by_cases f : C.whole = .F
  swap
  · rw [if_neg fun c => f c.2]
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨e, a, ha, rfl⟩ := (mem_filter.1 hi).2
    exact absurd ((K.ring (k := 0) (by omega)).2 ((summed_mod (ok a ha)).symm.trans e)).symm f
  obtain rfl : 0 = m := (K.ring (by omega)).1 f.symm
  have nd' : ((summed v.P).map (·.tie.val)).Nodup := by
    rw [show (summed v.P).map (·.tie.val) = ((summed v.P).map (·.tie)).map (·.val) by rw [List.map_map]; rfl]
    exact nd.map fun _ _ => UScalar.eq_of_val_eq
  rw [show filter _ _ = ((summed v.P).map (·.tie.val)).toFinset from Finset.ext fun i => by
    simp only [mem_filter, mem_range, List.mem_toFinset, List.mem_map]
    exact ⟨fun h => h.2.2, fun ⟨a, ha, e⟩ => ⟨e ▸ (ok a ha).1, e ▸ summed_mod (ok a ha), a, ha, e⟩⟩, List.sum_toFinset _ nd', List.map_map,
    ← List.zipIdx_map_fst 0 (summed v.P), List.map_map, List.zipIdx_map_fst]
  have one : ∀ a ∈ (summed v.P).zipIdx, tiePart C v a.1.tie.val s = if s = 0 then (sumOf C v 5 a.2 0).elim 0 (whole C v o) + ∑ i ∈ Finset.range
      (node v.P a.1.mu.val).count.val, laneWeight C v (a.2, i) * C.lane .Residue (shownAt v.P v.x a.1.place.val) i else 0 := fun a ha => by
    obtain ⟨lt, ea⟩ := List.mem_zipIdx' (x := a.1) (i := a.2) ha
    have ma : a.1 ∈ summed v.P := ea ▸ List.getElem_mem lt
    have eb : (summed v.P)[a.2]! = a.1 := by rw [getElem!_pos (summed v.P) _ lt, ea]
    obtain ⟨-, -, -, mu, -, -, w, e, k, -, sl, -⟩ := ok _ ma
    simp only [tiePart, e, List.length_singleton, range_one, sum_filter, sum_singleton, List.getElem!_cons_zero, sl, tiedBefore, List.take_zero,
      List.map_nil, List.sum_nil, zero_add, eq_comm (a := 0)]
    refine if_congr Iff.rfl ?_ rfl
    rw [show sumOf C v 5 a.2 0 = some ⟨(List.range (node v.P a.1.mu.val).count.val).map fun k => (.lane a.1.mu.val k, tieWeight C v a.1.tie.val k), 0⟩ by
      simp [sumOf, lt, f, Option.mem_def.1 hz, ← eb], Option.elim_some, whole_of_lanes fun b mb => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 mb; exact ⟨_, _, rfl⟩, List.map_map, range_total, ← sum_add_distrib, mu.2.2, k.2.2]
    refine sum_congr rfl fun i hi => ?_
    rw [side f _ ma w (by simp [e]) i (k.2.2 ▸ mem_range.1 hi), laneWeight, eb, mul_add]; rfl
  refine (congrArg List.sum (List.map_congr_left one)).trans ?_
  simp only [f, and_true]
  split
  exacts [rfl, by simp]
theorem gap_total (K : TieRing C m) (G : GapReady v y) (F : Facts v.toSeen len) (B : BatchOk v.P) (side : C.whole = .F → ∀ a ∈ summed v.P,
    ∀ w ∈ sides v.P a.tie.val, ∀ i < (node v.P w).count.val,
      point C v.toSeen w i = point C v.toSeen a.mu.val i + C.lane .Residue (shownAt v.P v.x a.place.val) i) {s} (hs : s < v.P.terms.slots.val) :
    (C.values (linkGap v.P y v.x m v.P.terms.slots.val)).getD s 0 = gapRight C v o s := by
  rw [K.gap _ _ _ _ _ hs, gap_left K G, gapRight, owners_sum K G F B hs, ← summed_sum K G B side, sub_sub, sum_filter, sum_filter, sum_filter,
    ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have := K.ring (modOf_le v.P i)
  by_cases e : modOf v.P i = m <;> by_cases u : ∃ a ∈ summed v.P, a.tie.val = i <;> simp only [Direct, this, e, u] <;> simp_all
/-- With no ties in this ring the sum is empty. -/
theorem gap_none (F : Facts v.toSeen len) (B : BatchOk v.P) (no : ∀ i, ¬ GapIn v.P C.whole i) (s) : gapRight C v o s = 0 := by
  rw [gapRight, show gaps v.P C.whole = [] from List.filter_eq_nil_iff.2 fun a _ c => ?_]
  · split
    swap
    · simp
    next c =>
    rw [List.eq_nil_iff_forall_not_mem.2 fun a (m : a ∈ summed v.P) => no a.tie.val
      ⟨(B.search.sums.2.2.1 a m).1, by rw [summed_mod (B.search.sums.2.2.1 a m), c.2]; rfl⟩]
    simp
  rcases of_decide_eq_true c with ⟨-, n, hn, -, e⟩ | ⟨i, hi, D, -⟩
  · have k := F.link
    cases e' : v.P.link with
    | none => rw [e'] at k; simp [k.2.2.1] at hn
    | some L =>
      rw [e'] at k
      obtain ⟨i, a, ef⟩ := k.1.link.2.2 n hn
      have := (k.1.link.2.1.numbers n hn).2.2.2.2.2
      rw [ef] at this
      exact no i.val ⟨this.1, this.2.2.2 ▸ e⟩
  · exact no i ⟨hi, D.1⟩
theorem residues_le {n planes k count a x} (h : IsVec n planes (tieRing k) count a x) (t : x.There) : (Batch.residues k x).length ≤ count := by
  unfold tieRing at h
  unfold Batch.residues
  split <;> rename_i e
  · rw [if_pos e] at h; rw [List.length_map, ← h.residuesIn.1, List.length_map, h.residuesIn.2.2 t]
  · rw [if_neg e] at h; rw [List.length_map, ← h.tenIn.1, List.length_map, h.tenIn.2.2 t]

/-- **The gap of a party that can be searched** is the sum of its parts. -/
theorem faithful_gap (K : Known d.b.P C) {r} (h : Acts r d.x) (ok : d.Ok) (s : d.Searched) (H : Held d.x) (Wt : Weighted d.x) {i}
    (hi : i < (ringsOf d.b.P 0).length) (e : (ringsOf d.b.P 0)[i]! = C.whole) {carried}
    (hr : ReadsHold C (viewIn C d.b i) (ownIn C aes d carried i)) : ∀ n < d.b.P.terms.slots.val,
      (ownIn C aes d carried i).gap.getD n 0 = gapRight C (viewIn C d.b i) (ownIn C aes d carried i) n := fun n hn => by
  have F := s.sent.facts ok
  have fo := ok.rules.1.plan.1
  have run := ok.rules.1.plan.2.1
  have B := fo.batch run
  have st := stands h ok
  obtain ⟨e1, e2, e3, -⟩ := ok.seen
  obtain ⟨ns, ph⟩ := now_eq s.2.1 nofun
  have T := IsRing.test (z := (0, i)) ⟨by rw [tally_one ok]; omega, hi⟩ fo
  have er : (testAt d.b.P 0 i).ring = C.whole := by
    have lt : i < (tallies d.b.P)[0]!.tests.val.length := by simpa [ringsOf] using hi
    rw [← e, testAt, ringsOf, getElem!_pos _ i lt, getElem!_pos _ i (by simpa using lt), List.getElem_map]
  simp only [ownIn, Member.gap, ← e1, ← e2]
  split
  · next g =>
    rw [gap_none (v := viewIn C d.b i) F B fun j c => T.blinds.2.1.1.1 g 0 ⟨j, er ▸ c, .inl rfl⟩]
    cases K <;> rfl
  next g =>
  obtain ⟨_, j, gi, -⟩ : ∃ s, GapPart d.b.P (testAt d.b.P 0 i).ring s := by by_contra c; exact g (T.blinds.2.1.1.2 (not_exists.1 c))
  have k := F.link
  cases el : d.b.P.link with
  | none => rw [el] at k; have := gi.1; simp [k.2.1] at this
  | some L =>
  rw [el] at k
  obtain ⟨k1, k2, k3, -⟩ := k
  have R := (H.2 ns (e1 ▸ run)).2.2 (.inr (.inr ph)) s.2.2.2.1
  have late := late_link fo el
  have : rounds d.b.P ≤ d.x.done + 1 := e1 ▸ h.logs.1 ▸ R.views.1
  obtain ⟨y, hy, ey⟩ := Wt ⟨ns, e1 ▸ run, .inr (.inr (.inr ph))⟩ (by simp [ph]) L (e1 ▸ el)
  obtain ⟨z, ez, ew⟩ := Option.map_eq_some_iff.1 (ey (by omega))
  rw [← e1, ← e2, ← e3] at ez
  have N := ok.link y hy
  have LO := k1.link.2.1
  have G : GapReady (viewIn C d.b i) y := ⟨⟨LO, N, by
      obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 k2
      refine ⟨u, eu, ?_⟩
      rw [eu, Trace.drawn, ez, Option.bind_some] at k3
      split at k3 <;> cases k3
      exact ew⟩, fun t ht => by
      obtain ⟨a, -, ez⟩ := Option.bind_eq_some_iff.1 ez
      obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 ez
      have ht : t < d.b.P.ties.val.length := ht
      rw [← ew]
      simp [weightsIn, ht, viewIn], fun t ht w hw => by
      obtain ⟨lt, ring⟩ := (LO.ties t ht).2 w hw
      exact residues_le (ring ▸ st.point lt) (N.2.2 t ht w hw), fun c hc u hu => by
      obtain ⟨lt, -, ring, count⟩ := ((LO.dealers c hc).sums u hu).2.1
      have t := (N.2.1 c hc u hu).2
      unfold replyAt at t ⊢
      cases ep : (step d.b.P u.gaps.val).public with
      | none => simp [ep, Vec.There] at t
      | some p =>
        obtain ⟨p1, p2, p3, p4⟩ := (public_in (fo.steps _ lt) p ep).1
        have := st.publics.at p1 p4
        rw [p2, p3, ring, count] at this
        rw [ep] at t
        simpa [viewIn, ep] using residues_le this t⟩
  rw [Option.mem_def.1 hy, Option.elim_some, er]
  have r : C.whole = .F ∨ C.whole = .P26 := by rw [← er, ← gi.2, gapRing]; split <;> simp
  cases K
  · rcases r with r | r <;> cases r
  · rw [if_neg (show ¬ deadF.whole = .P26 from nofun)]; exact gap_total tieF G F B hr.2.2 hn
  · rw [if_pos (show deadP.whole = .P26 from rfl)]; exact gap_total tieP G F B hr.2.2 hn
  · rcases r with r | r <;> cases r

end Refine.SeedEngineFirm.Dispute
