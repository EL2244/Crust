import Refine.SeedEngineFirm.Proof.Sketch.Signers
import Refine.SeedEngineFirm.Proof.Tally.Entries
/-! # The dispute on a sketch -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.firm.spot (Spot Signed)
open Signers
namespace Sketches

theorem brief_values {l : List Signed} (h : Brief l) {c} (hc : c ∈ l) : c.values.val.length < 2 ^ 60 := by
  have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun s : Signed => 1 + s.values.val.length + s.signature.val.length) hc)
  unfold Brief at h; omega
theorem differ_spec (pair : U32) (claims : Slice Signed) : firm.sketch.differ pair claims ⦃ x => (x = true ↔ let l := claims.val.map entryIn
    l.length = 2 ∧ listed pair.val = l.map (·.by') ∧ l[0]!.values ≠ l[1]!.values) ⦄ := by
  unfold firm.sketch.differ
  step as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun g : Bool => g = true ↔ i.val = 2 ∧ claims.val.length = 2) (by split <;> simp <;> scalar_tac) fun g hg => ?_
  split
  swap
  · rename_i c
    refine (spec_ok _).2 ⟨nofun, fun ⟨a, b, _⟩ => absurd (hg.2 ⟨?_, by simpa using a⟩) c⟩
    rw [hi, ← listed_length, b, List.length_map, a]
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 (hg.1 ‹_›).2
  have l : claims.val.length = 2 := by simp [e]
  step as ⟨v, hv⟩
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  obtain ⟨rfl, rfl⟩ : s = a ∧ s1 = b := by simp [hs, hs1, e]
  have same : alloc.vec.Vec.Insts.CoreCmpPartialEqArray.eq Global core.cmp.PartialEqUsize v (Array.make 2#usize [s.«by», s1.«by»]) =
      ok (decide (v.val = [s.«by», s1.«by»])) := by
    unfold alloc.vec.Vec.Insts.CoreCmpPartialEqArray.eq core.cmp.sameList
    split
    · exact core.cmp.listEq_lawful _ (fun _ _ => rfl) _ _
    · rename_i c; rw [decide_eq_false fun k => c (by simp [k])]
  have iff : v.val = [s.«by», s1.«by»] ↔ listed pair.val = [s.«by».val, s1.«by».val] := by
    rw [← hv]; exact ⟨fun k => by simp [k, nats], fun k => List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) k⟩
  simp only [same, bind_tc_ok, decide_eq_true_eq, iff, e, List.map_cons, List.map_nil, entryIn, List.length_cons, List.length_nil, true_and]
  split
  swap; · rename_i c; exact (spec_ok _).2 ⟨nofun, fun k => absurd k.1 c⟩
  step as ⟨u, hu⟩
  step as ⟨w, hw⟩
  obtain ⟨rfl, rfl⟩ : u = s ∧ w = s1 := by simp [hu, hw, e]
  rw [vec_ne, spec_ok, decide_eq_true_eq]
  exact ⟨fun k => ⟨‹_›, fun c => k (alloc.vec.Vec.ext _ _ (bytes_injective c))⟩, fun k c => k.2 (by simp [c])⟩
theorem tested_spec (W : Words64) {r b} (pair : U32) (on : Array U8 64#usize) (claims : Slice Signed) (hr : IsRoster r b) (h : Brief claims.val) :
    firm.sketch.tested r pair on claims 0#u64 ⦃ x => (x = true ↔ Disputed b pair.val (bytes on.val) (claims.val.map entryIn)) ⦄ := by
  unfold firm.sketch.tested firm.sketch.all_hold firm.sketch.all_hold_loop
  refine spec_bind (Pₘ := fun _ => True) (by unfold firm.rule.TWO_SIGNATURES; step*) fun _ _ => ?_
  simp only [rule.off, bind_tc_ok, Bool.false_eq_true, if_false]
  step with differ_spec pair claims as ⟨d, hd⟩
  refine index_loop _ (fun k (g : Bool) => g = true ↔ d = true ∧ ∀ e ∈ (claims.val.map entryIn).take k, Signs b .Sketch e.by' (bytes on.val) e.values e.sig)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' g hi e hg
    simp only [firm.sketch.all_hold_loop.body, e, bind_tc_ok]
    split
    swap; · rename_i c; exact (spec_ok _).2 ⟨_, rfl, nofun, fun k => absurd (hg.2 ⟨k.1, fun y hy => k.2 y (List.take_subset_take_left _ (by omega) hy)⟩) c⟩
    obtain ⟨k1, k2⟩ := hg.1 ‹_›
    have l : claims.val.length = 2 := by simpa using (hd.1 k1).1
    have hi' : i.val < claims.val.length := by simp at hi; omega
    step as ⟨s, hs⟩
    step as ⟨s1, hs1⟩
    step as ⟨s3, hs3⟩
    subst hs hs1 hs3
    step with Claims.holds_spec W hr .Sketch _ on _ _ (by rw [deref_val]; exact brief_values h (List.getElem_mem hi')) as ⟨x, hx⟩
    exact ⟨_, rfl, by rw [hx, take_snoc (by simpa)]; simpa [or_imp, forall_and, k1, entryIn] using fun _ => by simpa [entryIn] using k2⟩
  · intro it it' g e hg
    simp only [firm.sketch.all_hold_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, hg.trans ⟨fun ⟨a, c⟩ => ?_, fun k => ⟨hd.2 ⟨k.1, k.2.1, k.2.2.1⟩, fun y hy => k.2.2.2 y (List.mem_of_mem_take hy)⟩⟩⟩
    obtain ⟨a1, a2, a3⟩ := hd.1 a
    exact ⟨a1, a2, a3, by rwa [List.take_of_length_le (by simp at a1 ⊢; omega)] at c⟩
theorem whole_iff (ring : Ring) (h : RingOk ring) : program.Ring.whole ring = ok (decide (CheckRing ring)) := by
  rcases h.cases with rfl | rfl | rfl | rfl | ⟨n, rfl, h⟩ | ⟨n, rfl, h⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [program.Ring.whole, CheckRing]
theorem IsVec.whole {m m' p p' ring count d v} (c : CheckRing ring) (h : IsVec m p ring count d v) : IsVec m' p' ring count d v :=
  h.other (by rintro rfl; simp [CheckRing] at c) _ _ (by rintro n rfl; simp [CheckRing] at c)
theorem open_spec (W : Words64) {t ring} (ht : Valid t) (h3 : t.n.val ≤ 3 * t.f.val + 1) (ok' : RingOk ring) (six : ring ≠ .Six) (H : U32)
    (answers : Slice (alloc.vec.Vec U8)) (hH : H.val < 2 ^ t.n.val) : firm.sketch.open t ring H answers ⦃ r =>
      Option.Rel (IsOpened t ring) r (openedBy t ring H.val (answers.val.map (bytes ·.val))) ⦄ := by
  unfold firm.sketch.open openedBy
  set A := answers.val.map (bytes ·.val) with hA
  step as ⟨all, hall⟩
  have la : all.val.length = (members H.val).card := by rw [← nats_length, hall, listed_length]
  have c31 := card_le hH
  have n31 := ht.2.2.1
  refine spec_bind (Pₘ := fun n : Usize => n.val = if A.length = (members H.val).card ∧ CheckRing ring then A.length else 0) (by
    simp only [whole_iff ring ok', bind_tc_ok, hA, List.length_map]
    split
    · by_cases c : CheckRing ring <;> simp [c] <;> scalar_tac
    · rw [if_neg (by scalar_tac)]; simp) fun n hn => ?_
  have ln : n.val ≤ answers.val.length ∧ n.val ≤ all.val.length := by split at hn <;> simp [hA] at * <;> omega
  let good (k : ℕ) := (((listed H.val).zip A).take k).filter fun a => (maskIn ring a.2).isSome
  refine spec_bind (Pₘ := fun y : U32 × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec store.Data => y.1.val = gather ((good n.val).map (·.1)) ∧
    y.2.1.val.map (bytes ·.val) = (good n.val).map (·.2.take 32) ∧
    List.Forall₂ (fun d a => ∃ v, maskIn ring a.2 = some v ∧ IsVec 2 1 ring 1 d v) y.2.2.val (good n.val)) ?_ fun ⟨G, ks, ms⟩ ⟨y1, y2, y3⟩ => ?_
  · unfold firm.sketch.formed firm.sketch.formed_loop
    refine index_loop _ (fun k (y : U32 × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec store.Data) => y.1.val = gather ((good k).map (·.1)) ∧
      y.2.1.val.map (bytes ·.val) = (good k).map (·.2.take 32) ∧
      List.Forall₂ (fun d a => ∃ v, maskIn ring a.2 = some v ∧ IsVec 2 1 ring 1 d v) y.2.2.val (good k)) _ _ _ _ (by simp) (by simp [good, gather]) ?_ ?_
    · rintro i it it' ⟨G, ks, ms⟩ hi e ⟨y1, y2, y3⟩
      dsimp only at y1 y2 y3
      have z : i.val < ((listed H.val).zip A).length := by rw [← hall]; simp [hA]; omega
      have lg : (good i.val).length ≤ 32 := (List.length_filter_le ..).trans (by simp; omega)
      have l2 := congrArg List.length y2
      have l3 := y3.length_eq
      simp only [List.length_map] at l2
      simp only [firm.sketch.formed_loop.body, e, bind_tc_ok]
      step as ⟨v, hv⟩
      have item : ((listed H.val).zip A)[i.val] = ((all.val[i.val]'(by omega)).val, bytes v.val) := by simp [← hall, hA, hv, nats]
      refine spec_bind (Pₘ := fun r => Matches (IsVec 2 1 ring 1) r (orElse .Malformed (maskIn ring (bytes v.val)))) (by
        unfold firm.sketch.mask_in maskIn
        dsimp only
        split
        · rw [if_neg (by simp at *; scalar_tac)]; exact (spec_ok _).2 rfl
        · step as ⟨s, hs, _⟩
          rw [if_pos (by simp at *; scalar_tac), ← bytes_drop, ← deref_val, ← show s.val = _ from hs]
          exact decode_spec W 2 ring 1#usize s ok' (by simp)) fun r hr => ?_
      simp only [good, take_snoc z, item, List.filter_append]
      rcases Take.cases hr with ⟨rfl, k⟩ | ⟨x, y, rfl, k, hx⟩
      · exact (spec_ok _).2 ⟨_, rfl, by simpa [k] using y1, by simpa [k] using y2, by simpa [k] using y3⟩
      have l32 : 32 ≤ v.val.length := by by_contra c; simp [maskIn, c] at k
      have : i.val < all.deref.val.length := by simp; omega
      step as ⟨j, hj⟩
      have j32 : j.val < 32 := (in_listed.1 (show j.val ∈ listed H.val by rw [← hall]; exact List.mem_map_of_mem (by simp [hj]))).1
      step as ⟨w, hw, _⟩
      step as ⟨G1, hG, _⟩
      step as ⟨v1, hv1⟩
      obtain rfl : v1 = v := by rw [hv, hv1]
      step as ⟨s1, hs1, _⟩
      simp only [to_vec_eq, bind_tc_ok]
      have := usize_big
      step as ⟨ks1, hks⟩
      step as ⟨ms1, hms⟩
      refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> simp only [k, List.filter_cons, Option.isSome_some, if_true, List.filter_nil, List.map_append, List.map_cons, List.map_nil]
      · rw [gather_append, hG, UScalar.val_or, one_shl j32 hw, y1]; simp [hj, good]
      · rw [hks, List.map_append, y2]; simp [hs1, List.slice, good, bytes_take]
      · rw [hms]; exact List.rel_append y3 (.cons ⟨y, k, hx⟩ .nil)
    · rintro it it' ⟨G, ks, ms⟩ e h
      simp only [firm.sketch.formed_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h⟩
  dsimp only at y1 y2 y3
  simp only [uncurry_apply_pair]
  have sub : ((good n.val).map (·.1)).Sublist (listed H.val) := (((List.filter_sublist).trans (List.take_sublist ..)).map _).trans (by
    rw [List.zip_eq_zip_take_min, List.map_fst_zip (by simp)]; exact List.take_sublist ..)
  have srt := (listed_sorted H.val).sublist sub
  have lst : listed G.val = (good n.val).map (·.1) := y1 ▸ listed_gather srt fun j hj => (in_listed.1 (sub.subset hj)).1
  have inH : G.val &&& H.val = G.val := Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_and]; cases c : G.val.testBit j
    · rfl
    · simpa using (in_listed.1 (sub.subset ((bit_gather _ j).1 (y1 ▸ c)))).2
  have hG : G.val < 2 ^ t.n.val := (inH ▸ Nat.and_le_right).trans_lt hH
  have cG := card_le hG
  have lk : ks.deref.val.length = (members G.val).card := by rw [← listed_length, lst, deref_val]; simpa using congrArg List.length y2
  step with Spots.key_spec W t G ks.deref ht hG (by omega) lk as ⟨o, o1, o2⟩
  rw [deref_val, y2] at o1
  by_cases c : A.length = (members H.val).card ∧ CheckRing ring
  swap
  · rw [if_neg c] at hn ⊢
    have : G.val = 0 := by simp [y1, good, hn, gather]
    rcases o with _ | ⟨S, key⟩
    · simp
    · obtain ⟨S', e, -⟩ : ∃ S', agreed t .K 1 G.val (keyPoints G.val ((good n.val).map (·.2.take 32))) = some S' ∧ True := by
        unfold openedKey at o1
        split at o1
        · obtain ⟨a, e, -⟩ := Option.map_eq_some_iff.1 o1.symm; exact ⟨a, e, trivial⟩
        · cases o1
      have q := Spots.agreed_quorum e
      have z : S' = 0 := by simpa [this] using q.1.symm
      simpa [z, members] using q.2.1
  rw [if_pos c] at hn ⊢
  have full : good n.val = ((listed H.val).zip A).filter fun a => (maskIn ring a.2).isSome := by simp only [good]; rw [List.take_of_length_le (by simp; omega)]
  have sum : ((good n.val).map (2 ^ ·.1)).sum = G.val := by rw [y1, ← sum_eq srt, List.map_map]; rfl
  simp only [← full, sum, ← o1]
  rcases o with _ | ⟨S, key⟩
  · simp
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  have F : Fitting t ring 1 G.val := ⟨ht, hG, ⟨ok', by rintro rfl; simpa [CheckRing] using c.2, six⟩, by simp [cap]⟩
  have P : ArePoints t ring 1 G.val ms.deref.val fun l => (maskIn ring A[(listed H.val).idxOf l]!).getD .none := by
    rw [ArePoints, deref_val, lst, List.forall₂_map_right_iff]
    refine List.forall₂_iff_get.2 ⟨y3.length_eq, fun i k1 k2 => ?_⟩
    obtain ⟨v, e, hv⟩ := (List.forall₂_iff_get.1 y3).2 i k1 k2
    obtain ⟨j, hj, ej⟩ := List.getElem_of_mem (List.mem_of_mem_take (List.mem_of_mem_filter (List.get_mem (good n.val) ⟨i, k2⟩)))
    have hj := hj
    simp only [List.length_zip, lt_min_iff] at hj
    rw [← ej, List.getElem_zip] at e ⊢
    simp only [(Spots.listed_nodup _).idxOf_getElem, getElem!_pos A j hj.2, e, Option.getD_some]
    refine ⟨IsVec.whole c.2 hv, (has_of_decode (count := 1) ok' (b := A[j].drop 32) ?_).there⟩
    unfold maskIn at e; split at e <;> simp_all
  obtain ⟨-, -, kept, agree⟩ := fitCalls_holds W t ring 1#usize G ms.deref _ F P
  step with agree (by omega) as ⟨g, hg⟩
  rw [show agreed t ring 1 G.val _ = g.map (·.val) from hg.symm]
  rcases g with _ | S2
  · simp
  have Q := Spots.agreed_quorum hg.symm
  simp only [branch_some, bind_tc_ok]
  step with kept S2 Q.1 as ⟨d, hd⟩
  step with (fitCalls_holds W t ring 1#usize S2 d.deref _ (Spots.Quorum.fitting Q F).1 (by rwa [deref_val])).2.1 (.Slot 0#usize) (Spots.Quorum.fitting Q F).2
    (by have := ht.2.2.2.2.1; simp; omega) as ⟨m, hm⟩
  step as ⟨i2, h2, _⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4, _⟩
  refine .some ⟨?_, rfl, IsVec.whole c.2 hm⟩
  rw [and_not (congrArg _ h3) h4, h2, UScalar.val_and]
  rw [h2, UScalar.val_and, ← show S2.val &&& G.val = S2.val from Q.1, Nat.land_assoc, Nat.land_assoc, inH]
theorem signers_spec (W : Words64) {t r b} (ht : Valid t) (hr : IsRoster r b) (on : Array U8 64#usize) (l : Slice Signed) (g : Bool)
    (hl : ∀ c ∈ l.val, c.values.val.length < 2 ^ 60) : firm.sketch.signers t r on l g ⦃ x => let L := l.val.map entryIn
      if Rising t L then ∃ U g', x = .Ok (U, g') ∧ U.val = signerSet L ∧ (g' = true ↔ g = true ∧ ∀ p ∈ L, Signs b .Point p.by' (bytes on.val) p.values p.sig)
      else x = .Err .Malformed ⦄ := by
  unfold firm.sketch.signers firm.sketch.signers_loop
  have n31 := ht.2.2.1
  refine span_loop stepsSize _ (fun k (y : Bool × U32) => let L := (l.val.map entryIn).take k
    Rising t L ∧ y.2.val = signerSet L ∧ (y.1 = true ↔ g = true ∧ ∀ p ∈ L, Signs b .Point p.by' (bytes on.val) p.values p.sig)) _ _ _ _
    (by simp [Rising, signerSet]) ?_ ?_
  · rintro i it it' ⟨x, U⟩ - hi e ⟨h1, h2, h3⟩
    have hi' : i.val < l.val.length := by simpa using hi
    have t' := take_snoc (l := l.val.map entryIn) (i := i.val) (by simpa)
    rw [List.getElem_map] at t'
    have bad : ¬ Rising t ((l.val.map entryIn).take (i.val + 1)) → ¬ Rising t (l.val.map entryIn) := mt fun k => Rising.take k _
    simp only [t', rising_snoc, ← h2] at bad
    simp only [t']
    simp only [firm.sketch.signers_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    subst hs
    split
    · exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [if_neg (bad fun k => by have := k.2.1; simp only [entryIn] at this; scalar_tac)]⟩)
    have lt : (l.val[i.val]).«by».val < t.n.val := by scalar_tac
    step as ⟨s1, hs1⟩
    subst hs1
    step as ⟨y, hy, _⟩
    split
    · exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [if_neg (bad fun k => by have := shr_zero.2 k.2.2; simp only [entryIn] at this; scalar_tac)]⟩)
    have low : U.val < 2 ^ (l.val[i.val]).«by».val := shr_zero.1 (by scalar_tac)
    step as ⟨s2, hs2⟩
    subst hs2
    step as ⟨w, hw, _⟩
    step as ⟨U1, hU, _⟩
    have e1 : U1.val = signerSet ((l.val.map entryIn).take i.val ++ [entryIn l.val[i.val]]) := by
      rw [Spots.signerSet_append, hU, UScalar.val_or, one_shl (by omega) hw, h2]; rfl
    split
    swap; · rename_i c; exact (spec_ok _).2 (.inl ⟨_, rfl, (rising_snoc ..).2 ⟨h1, lt, h2 ▸ low⟩, e1, nofun, fun k => absurd (h3.2 ⟨k.1, fun p hp => k.2 p (by simp [hp])⟩) c⟩)
    obtain ⟨k1, k2⟩ := h3.1 ‹_›
    step as ⟨s3, hs3⟩
    step as ⟨s4, hs4⟩
    step as ⟨s6, hs6⟩
    subst hs3 hs4 hs6
    step with Claims.holds_spec W hr .Point _ on _ _ (by rw [deref_val]; exact hl _ (List.getElem_mem hi')) as ⟨z, hz⟩
    exact .inl ⟨_, rfl, (rising_snoc ..).2 ⟨h1, lt, h2 ▸ low⟩, e1, by rw [hz]; simpa [or_imp, forall_and, k1, entryIn] using fun _ => by simpa [entryIn] using k2⟩
  · rintro it it' ⟨x, U⟩ e h
    simp only [firm.sketch.signers_loop.body, e, bind_tc_ok, spec_ok]
    rw [List.take_of_length_le (by simp)] at h
    exact ⟨_, rfl, by rw [if_pos h.1]; exact ⟨_, _, rfl, h.2⟩⟩
theorem sketched_spec (W : Words64) {t r b} (ht : Valid t) (hr : IsRoster r b) (pair : U32) (on : Array U8 64#usize) (c : Signed) (hc : c.values.val.length < 2 ^ 60) :
    firm.sketch.sketched t r pair on c ⦃ x => (x = true ↔ (members pair.val).card = 2 ∧ c.«by».val < t.n.val ∧ pair.val.testBit c.«by».val ∧
      Signs b .Sketch c.«by».val (bytes on.val) (bytes c.values.val) (bytes c.signature.val)) ⦄ := by
  unfold firm.sketch.sketched
  have n31 := ht.2.2.1
  step as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun y : Signed × Bool => y.1 = c ∧ (y.2 = true ↔ (members pair.val).card = 2 ∧ c.«by».val < t.n.val ∧ pair.val.testBit c.«by».val))
    ?_ fun ⟨c1, g⟩ ⟨e, hg⟩ => ?_
  · split
    swap; · exact (spec_ok _).2 ⟨rfl, nofun, fun k => by scalar_tac⟩
    split
    swap; · simp; scalar_tac
    have : c.«by».val < 32 := by scalar_tac
    step as ⟨i1, h1, _⟩
    step as ⟨i2, h2, _⟩
    exact ⟨fun k => ⟨by scalar_tac, by scalar_tac, (has_bit h1 h2).1 (by simpa using k)⟩, fun k => by simpa using (has_bit h1 h2).2 k.2.2⟩
  dsimp only at e hg
  subst e
  simp only [uncurry_apply_pair]
  split
  · exact spec_mono (Claims.holds_spec W hr _ _ on _ _ (by rwa [deref_val])) fun x hx => by rw [hx, deref_val, deref_val]; have := hg.1 ‹_›; tauto
  · rename_i k; exact (spec_ok _).2 ⟨nofun, fun k' => absurd (hg.2 (by tauto)) k⟩
theorem four_bytes (x : Slice U8) (a : ℕ) (h : a + 4 ≤ x.val.length) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [x.val[a], x.val[a + 1], x.val[a + 2], x.val[a + 3]])).val = number (((bytes x.val).drop a).take 4) := by
  rw [u32_from_le, ← bytes_drop, ← bytes_take, Array.make_val]
  exact congrArg (number ∘ bytes) (List.ext_getElem (by simp; omega) fun j h1 _ => by simp at h1; interval_cases j <;> simp)
theorem bind_some {α β : Type} (e : Abort) (a : α) (f : α → Except Abort β) : (orElse e (some a) >>= f) = f a := rfl
theorem judge_spec (W : Words64) {t ring} (ht : Valid t) (h3 : t.n.val ≤ 3 * t.f.val + 1) (ok' : RingOk ring) (six : ring ≠ .Six) (r b) (x : Slice U8)
    (hr : IsRoster r b) : firm.sketch.judge t r ring x ⦃ z => Matches (fun a y => a.1.val = y.1 ∧ bytes a.2.1.val = y.2.1 ∧
      entryIn a.2.2.1 = y.2.2.1 ∧ IsOpened t ring a.2.2.2 y.2.2.2) z (sketchJudged t b ring (bytes x.val)) ⦄ := by
  unfold firm.sketch.judge sketchJudged
  have M := Reader.usize_max W
  have s : firm.claims.SIGNATURE_BYTES.val = 4627 := by simp [firm.claims.SIGNATURE_BYTES]
  step with ringBytes_spec W ring 1#usize ok' (by simp) as ⟨len, hl⟩
  replace hl : len.val = ringBytes ring 1 := hl
  have small : len.val ≤ 2 ^ 11 := by
    rw [hl]; rcases ok'.cases with rfl | rfl | rfl | rfl | ⟨n, rfl, h⟩ | ⟨n, rfl, h⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ringBytes] <;> omega
  step as ⟨i, hi⟩
  step as ⟨z, hz⟩
  have none : ∀ {o : Option (List Entry)} {p : List Entry → Bool}, (∀ l, p l = false) → o.filter p = none := fun h => by simp [Option.filter_eq_none_iff, h]
  simp only [← hl, bytes_length, show 70 + len.val + 4627 = z.val by omega]
  split
  · rw [none fun _ => by simp; scalar_tac]; exact (spec_ok _).2 rfl
  have lx : z.val ≤ x.val.length := by scalar_tac
  step as ⟨c, hc⟩
  have e0 : (bytes x.val).getD 0 0 = 2 ↔ c = 2#u8 := by rw [Fin.ext_iff, bytes_getD (by omega), ← hc]; constructor <;> intro <;> scalar_tac
  split
  · rw [none fun _ => by simp only [e0]; simp; scalar_tac]; exact (spec_ok _).2 rfl
  have c2 : c = 2#u8 := by scalar_tac
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨s1, h1, l1⟩
  step as ⟨s2, h2⟩
  step as ⟨b1, e1⟩
  step as ⟨b2, e2⟩
  step as ⟨b3, e3⟩
  step as ⟨b4, e4⟩
  step as ⟨s3, h3', _⟩
  step with Spots.list_spec W s3 len (by omega) as ⟨o, ho⟩
  rw [slice_bytes h3', show z.val - 69 = 1 + len.val + 4627 by omega, entries_one _ _ _ (by simp; omega)] at ho
  rcases Take.cases ho with ⟨-, k⟩ | ⟨v, _, rfl, k, ev⟩
  · cases k
  obtain rfl := Option.some.inj k
  obtain ⟨cl, ecl, ee⟩ := List.map_eq_singleton_iff.1 ev
  simp only [branch_ok, bind_tc_ok, alloc.vec.Vec.remove, ecl, show (0#usize : Usize).val = 0 from rfl, List.getElem?_cons_zero, uncurry_apply_pair]
  step as ⟨s4, h4, _⟩
  step as ⟨n, hn⟩
  step with Spots.list_spec W s4 n (by omega) as ⟨o, ho⟩
  rw [h4, bytes_drop, hn] at ho
  rcases Take.cases ho with ⟨rfl, k⟩ | ⟨l, _, rfl, k, rfl⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, k]
  · exact (spec_ok _).2 rfl
  have on : bytes (Array.from_slice (Array.repeat 64#usize 0#u8) s2).val = ((bytes x.val).drop 5).take 64 := by
    rw [Array.from_slice_val _ _ (by simp [h2] at l1 ⊢; omega), h2, slice_bytes h1]
  have pair : (core.num.U32.from_le_bytes (Array.make 4#usize [b1, b2, b3, b4])).val = number (((bytes x.val).drop 1).take 4) := by
    rw [e1, e2, e3, e4]; exact four_bytes x 1 (by omega)
  generalize core.num.U32.from_le_bytes _ = p at pair ⊢
  generalize Array.from_slice _ s2 = d at on ⊢
  rw [← pair, ← on]
  have lc : cl.values.val.length < 2 ^ 60 := by have := congrArg (·.values.length) ee; simp [entryIn] at this; omega
  step with sketched_spec W ht hr _ _ cl lc as ⟨g, hg⟩
  step with signers_spec W ht hr _ l.deref g (fun c hc => by
    have := (entries_length k _ (List.mem_map_of_mem (by simpa using hc))).1; simp [entryIn] at this; omega) as ⟨o, ho⟩
  rw [deref_val] at ho
  by_cases R : Rising t (l.val.map entryIn)
  swap; · rw [if_neg R] at ho; subst ho; rw [Option.filter_some, if_neg (by simp [R])]; simp only [branch_err, passed_on, bind_tc_ok]; exact (spec_ok _).2 rfl
  rw [if_pos R] at ho
  obtain ⟨U, g', rfl, hU, hg'⟩ := ho
  rw [Option.filter_some, if_pos (by simp only [e0, c2, lx, R]; simp), bind_some]
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  step with Spots.values_spec l.deref as ⟨vs, hvs⟩
  step with open_spec W ht h3 ok' six U vs.deref (hU ▸ (Rising.set ht R).1) as ⟨o, ho⟩
  rw [deref_val, hvs, deref_val, List.map_map, hU] at ho
  have ee' : entryIn cl = ⟨((bytes x.val).getD 69 0).val, ((bytes x.val).drop 70).take len.val, ((bytes x.val).drop (70 + len.val)).take 4627⟩ := ee
  rw [List.map_map, ← ee', show (fun e : Entry => e.values) ∘ entryIn = (fun v : alloc.vec.Vec U8 => bytes v.val) ∘ fun c : Signed => c.values from rfl]
  simp only [entryIn, Entry.mk.injEq] at ee'
  simp only [← ee'.1, ← ee'.2.1, ← ee'.2.2]
  generalize openedBy t ring _ _ = y at ho ⊢
  cases ho with
  | none => exact (spec_ok _).2 rfl
  | some ho =>
    rw [bind_some]
    dsimp only
    split
    · rw [if_pos (by have := hg'.1 ‹_›; have := hg.1 this.1; tauto)]
      exact (spec_ok _).2 ⟨rfl, rfl, rfl, ho⟩
    · rename_i k; rw [if_neg fun k' => k (hg'.2 ⟨hg.2 (by tauto), by tauto⟩)]; exact (spec_ok _).2 rfl
end Sketches
open Sketches

theorem showsKey_holds : ShowsKey := by
  refine fun W r b pair on claims hr h => ⟨tested_spec W pair on claims hr h, fun k hk => ?_⟩
  unfold firm.sketch.point firm.sketch.shown
  have := hk.1.valid.2.2.1
  simp only [uncurry_apply_pair]
  step as ⟨i, hi, _⟩
  split
  · rw [if_neg fun c => by have := shr_zero.2 c.1; scalar_tac]; exact (spec_ok _).2 rfl
  step with tested_spec W pair on claims hr h as ⟨x, hx⟩
  split
  swap; · rename_i c; rw [if_neg fun k => c (hx.2 k.2)]; exact (spec_ok _).2 rfl
  rw [if_pos ⟨shr_zero.1 (by scalar_tac), hx.1 ‹_›⟩]
  simp only [firm.claims.Roster.impl.kid, bind_tc_ok]
  step with ((keyCalls_holds W).2.2 k r.kid hk).1 pair as ⟨p, hp⟩
  step as ⟨p1, hp1⟩
  refine spec_bind (encodeK_spec p1 _ (by have := usize_big; simp; omega)) fun o ho => (spec_ok _).2 ?_
  simp only [Matches, ho, hp1, hp, hr.1]; rfl

theorem sketches_holds : Sketches := by
  refine fun W t ring ht h3 ok' six => ⟨open_spec W ht h3 ok' six, fun pair on c points h => ?_, judge_spec W ht h3 ok' six⟩
  unfold firm.sketch.certificate
  have M := Reader.usize_max W
  simp only [Brief, List.map_cons, List.sum_cons] at h
  simp only [Std.lift, bind_tc_ok, alloc.slice.Slice.into_vec]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 h1 => spec_bind (extend_spec _ _ (by simp [h1]; omega)) fun o2 h2 => ?_
  have l2 : o2.val.length = 69 := by simp [h2, h1]
  step with Spots.put_spec W c o2 (by omega) as ⟨o3, h3⟩
  have := congrArg List.length h3
  simp only [Entry.bytes, entryIn, bytes_length, List.length_append, le_length] at this
  exact spec_mono (Spots.put_all_spec W points o3 (by omega) (by unfold Brief; omega)) fun r hr => by
    rw [hr, h3, h2, h1]; simp [u32_to_le]; rfl

end Refine.SeedEngineFirm.Proof
