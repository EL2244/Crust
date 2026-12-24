import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.PackedGiven
import Refine.MoulinMajorityFull.Proof.PackedGivenNat
import Refine.MoulinMajorityFull.Proof.PackedShapeReader
import MoulinMajority.Proof.Packed.AlgSeats
open Moulin MoulinMajority.Packed
open MoulinMajority moulin_majority_full.field.Fp.Insts moulin_majority_full.packed.given
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset MoulinMajority Refine.MoulinMajorityFull
variable {G : Setup} {t : _root_.MoulinMajority.Task G}

def slotsOf (t : _root_.MoulinMajority.Task G) : List (ZMod P) := (List.range t.slots).map fun s => ((slotAt s : ℕ) : ZMod P)

structure GivesIs (gv : packed.given.Gives) (t : _root_.MoulinMajority.Task G) : Prop where
  (shape : ShapeIs gv.shape t)
  (readerGood : ∀ w ∈ gv.reader.weights.val, Goods fpLaws w.val)
  (reader : gv.reader.weights.val.map (fun (w : alloc.vec.Vec field.Fp) => w.val.map fpLaws.val) =
    (slotsOf t).map (lagrL (numL (sPts t))))
  (partiesCount : gv.to_parties.count.val = #t.parties)
  (partiesWidth : gv.to_parties.width.val = t.slots)
  (partiesF : gv.to_parties.f.val = t.f)
  (partiesGood : Goods fpLaws gv.to_parties.weights.val)
  (partiesTable : gv.to_parties.weights.val.map fpLaws.val = tableL (sPts t) (slotsOf t) t.f)
  (keepCount : gv.to_signers.count.val = #t.signers)
  (keepWidth : gv.to_signers.width.val = 1)
  (keepF : gv.to_signers.f.val = t.f)
  (keepGood : Goods fpLaws gv.to_signers.weights.val)
  (keepTable : gv.to_signers.weights.val.map fpLaws.val = tableL (wPts t) [0] t.f)

theorem parties_map_nodup (ht : Ok t) (b : Bool) : ((holders t b).map G.point).Nodup := by
  have hsub := seats_sub (t := t) b
  exact (Packed.seats_nodup b).map_on fun a ha c hc e =>
    point_injOn_old ht (hsub (List.mem_toFinset.2 ha)) (hsub (List.mem_toFinset.2 hc)) e

theorem mem_map_point (ht : Ok t) (b : Bool) {j : Party G} (hj : j ∈ t.parties) :
    G.point j ∈ (holders t b).map G.point ↔ j ∈ holders t b := by
  constructor
  · intro h; obtain ⟨a, ha, e⟩ := List.mem_map.1 h
    have := point_injOn_old ht (seats_sub (t := t) b (List.mem_toFinset.2 ha)) hj e
    exact this ▸ ha
  · exact List.mem_map_of_mem

theorem idxOf_map_point (ht : Ok t) (b : Bool) {j : Party G} (hj : j ∈ holders t b) :
    ((holders t b).map G.point).idxOf (G.point j) = (holders t b).idxOf j := by
  have hp := List.idxOf_lt_length_of_mem hj
  have e : ((holders t b).map G.point)[(holders t b).idxOf j]'(by simpa using hp) = G.point j := by
    simp [List.getElem_idxOf]
  rw [← e, List.Nodup.idxOf_getElem (parties_map_nodup ht b)]

theorem parties_length_le (ht : Ok t) (b : Bool) : (holders t b).length ≤ 128 := by
  have h := seat_counts ht
  rw [seats_length]; split <;> omega

theorem gotAt_len_count {b : Bool} {j : Party G} (hj : j ∈ holders t b) {n : ℕ} (hn : n ≠ 2) (x : Bool × Bool × ℕ)
    (hx : x.1 = b) : (gotAt t j n x).length = (List.range x.2.2).countP
      (fun g => decide (t.f ≤ turnPlace (holders t b).length ((holders t b).idxOf j) g)) := by
  have hp := List.idxOf_lt_length_of_mem hj
  have e : (holders t b)[(holders t b).idxOf j] = j := List.getElem_idxOf hp
  subst hx
  rw [List.countP_eq_length_filter]; congr 1
  unfold gotAt; simp only [if_neg hn]
  apply List.filter_congr; intro g _
  rw [decide_eq_decide]; conv_lhs => rw [← e]
  rw [mem_rotate_drop (Packed.seats_nodup x.1) hp, not_lt]

theorem signer_place (t : _root_.MoulinMajority.Task G) {j : Party G} (hj : j ∈ holders t false) :
    (j ∈ holders t true ↔ (holders t false).idxOf j < #t.signers) ∧
      (j ∈ holders t true → (holders t true).idxOf j = (holders t false).idxOf j) := by
  have hk : holders t true = (holders t false).take #t.signers := by
    rw [signersSort]; simp [holders, Task.partyList]
  have hp := List.idxOf_lt_length_of_mem hj
  have e : (holders t false)[(holders t false).idxOf j] = j := List.getElem_idxOf hp
  have hnd := Packed.seats_nodup (t := t) false
  have hnt : ((holders t false).take #t.signers).Nodup := hnd.sublist (List.take_sublist _ _)
  rw [hk]
  constructor
  · constructor
    · intro h
      obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.1 h
      rw [List.getElem_take] at ei
      have := (hnd.getElem_inj_iff (hi := by simp at hi; omega) (hj := hp)).1 (ei.trans e.symm)
      simp at hi; omega
    · intro h; rw [← e]; exact List.mem_iff_getElem.2 ⟨(holders t false).idxOf j, by simp; omega, by rw [List.getElem_take]⟩
  · intro h
    have hlt : (holders t false).idxOf j < ((holders t false).take #t.signers).length := by
      obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.1 h
      rw [List.getElem_take] at ei
      have := (hnd.getElem_inj_iff (hi := by simp at hi; omega) (hj := hp)).1 (ei.trans e.symm)
      omega
    have e2 : ((holders t false).take #t.signers)[(holders t false).idxOf j] = j := by rw [List.getElem_take, e]
    conv_lhs => rw [← e2]
    exact List.Nodup.idxOf_getElem hnt _ hlt

variable [X : Rust.Ext]

omit [X : Rust.Ext] in
@[step] theorem gives_new_spec (ht : Ok t) {s : packed.shape.Shape} (h : ShapeIs s t) :
    packed.given.Gives.new s ⦃ gv => GivesIs gv t ⦄ := by
  have hsc := seat_counts ht
  have hU : 256 ≤ Usize.max := by scalar_tac
  have hf : t.f ≤ #t.parties := by omega
  have hkf : t.f ≤ #t.signers := by omega
  unfold packed.given.Gives.new
  step with reader_new_spec fpLaws h (by omega) (by omega) as ⟨R, hR⟩
  obtain ⟨hR1, hR2, hR3⟩ := hR
  have hcl : packed.shape.Shape.Insts.CoreCloneClone.clone s = ok s := by
    unfold packed.shape.Shape.Insts.CoreCloneClone.clone
    simp [Code.vec_clone, core.clone.impls.CloneUsize.clone, Std.lift]
  simp only [hcl, bind_tc_ok]
  have hts : GivenTable.to_parties Moulin_majority_fullFieldScalar s ⦃ T =>
      T.count.val = #t.parties ∧ T.width.val = t.slots ∧ T.f.val = t.f ∧ Goods fpLaws T.weights.val ∧
      T.weights.val.map fpLaws.val = tableL (sPts t) (slotsOf t) t.f ⦄ := by
    unfold GivenTable.to_parties
    step with shape_parties_spec h as ⟨sv, hsv⟩
    step with shape_slot_points_spec fpLaws h (by omega) (by omega) as ⟨v, gv, hv⟩
    step with shape_f_spec h as ⟨fv, hfv⟩
    have hsvl : sv.val.length = #t.parties := by have := congrArg List.length hsv; simpa [sPts_length] using this
    have hvl : v.val.length = t.slots := by have := congrArg List.length hv; simpa [slotPtsM] using this
    step with table_new_code_spec fpLaws sv (alloc.vec.Vec.deref v) fv (by simpa [Code.deref_val] using gv)
      (by rw [hfv, hsvl]; exact hf) (by rw [hsvl]; omega) (by simp [Code.deref_val, hvl]; omega) as ⟨T, h1, h2, h3, h4, h5⟩
    refine ⟨by rw [h1, hsvl], by rw [h2]; simp [Code.deref_val, hvl], by rw [h3, hfv], h4, ?_⟩
    rw [h5, hsv, hfv, Code.deref_val, hv]; rfl
  have htk : GivenTable.to_signers Moulin_majority_fullFieldScalar s ⦃ T =>
      T.count.val = #t.signers ∧ T.width.val = 1 ∧ T.f.val = t.f ∧ Goods fpLaws T.weights.val ∧
      T.weights.val.map fpLaws.val = tableL (wPts t) [0] t.f ⦄ := by
    unfold GivenTable.to_signers
    dsimp only
    refine spec_bind fpLaws.zero ?_
    rintro z ⟨gz, ez⟩
    have h0max : 0 < Usize.max := by omega
    have hwc : (alloc.vec.Vec.with_capacity field.Fp 1#usize).val.length < Usize.max := by
      simp [alloc.vec.Vec.with_capacity, h0max]
    step as ⟨a1, ha1⟩
    step with shape_signers_spec h hsc.2.2.2.2.2.2.1 as ⟨kv, hkv⟩
    step with shape_f_spec h as ⟨fv, hfv⟩
    have hkvl : kv.val.length = #t.signers := by
      have := congrArg List.length hkv; simpa [wPts, seats_length] using this
    have ha1v : (alloc.vec.Vec.deref a1).val = [z] := by rw [Code.deref_val, ha1]; simp [alloc.vec.Vec.with_capacity]
    step with table_new_code_spec fpLaws kv (alloc.vec.Vec.deref a1) fv
      (by rw [ha1v]; intro x hx; simp at hx; exact hx ▸ gz) (by rw [hfv, hkvl]; exact hkf) (by rw [hkvl]; omega)
      (by rw [ha1v]; simp) as ⟨T, h1, h2, h3, h4, h5⟩
    refine ⟨by rw [h1, hkvl], by rw [h2, ha1v]; simp, by rw [h3, hfv], h4, ?_⟩
    rw [h5, hkv, hfv, ha1v, List.map_cons, List.map_nil, ez]
  step with hts as ⟨T1, a1, a2, a3, a4, a5⟩
  step with htk as ⟨T2, b1, b2, b3, b4, b5⟩
  exact ⟨h, hR2, by rw [hR3]; rfl, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5⟩

omit [X : Rust.Ext] in
@[step] theorem given_form_spec (ht : Ok t) {s : packed.shape.Shape} (h : ShapeIs s t) {j : Party G} (hj : j ∈ t.parties)
    (seat : U8) (hseat : seat.val = G.point j) {n : ℕ} (hn : n ≠ 2) (counts : Array Usize 2#usize) :
    packed.given.given_form s seat counts ⦃ r => r.val.map (·.val) =
      [(gotAt t j n (false, false, counts.val[0]!.val)).length, (gotAt t j n (true, false, counts.val[1]!.val)).length] ⦄ := by
  have hU : 256 ≤ Usize.max := by scalar_tac
  have hsc := seat_counts ht
  have hjS : j ∈ holders t false := by simp [holders]; exact hj
  have hpj := List.idxOf_lt_length_of_mem hjS
  have hSl : (holders t false).length = #t.parties := by rw [seats_length]; simp
  have hsp : sPts t = (holders t false).map G.point := rfl
  unfold packed.given.given_form
  step with shape_parties_spec h as ⟨sv, hsv⟩
  step with shape_signers_spec h hsc.2.2.2.2.2.2.1 as ⟨kv, hkv⟩
  step with shape_f_spec h as ⟨fv, hfv⟩
  have hsvl : sv.val.length = #t.parties := by have := congrArg List.length hsv; simp [sPts_length] at this; exact this
  have hkvl : kv.val.length = #t.signers := by
    have := congrArg List.length hkv; simp [wPts, seats_length] at this; exact this
  set pj := (holders t false).idxOf j with hpjdef
  set X := (List.range counts.val[0]!.val).countP (fun g => decide (t.f ≤ turnPlace #t.parties pj g)) with hX
  set Y := (if pj < #t.signers then (List.range counts.val[1]!.val).countP
    (fun g => decide (t.f ≤ turnPlace #t.signers pj g)) else 0) with hY
  have hfin : [X, Y] = [(gotAt t j n (false, false, counts.val[0]!.val)).length,
      (gotAt t j n (true, false, counts.val[1]!.val)).length] := by
    rw [gotAt_len_count hjS hn _ rfl, hSl]
    congr 2
    by_cases hw : pj < #t.signers
    · have hjW := (signer_place t hjS).1.2 hw
      rw [hY, if_pos hw, gotAt_len_count hjW hn _ rfl, (signer_place t hjS).2 hjW, seats_length]; simp [hpjdef]
    · rw [hY, if_neg hw, gotAt_off t hn _ (fun h => hw ((signer_place t hjS).1.1 h))]; rfl
  rw [← hfin]
  have hseatm : ∀ (j' : ℕ) (hj' : j' < sv.val.length), (sv.val[j'] = seat ↔ j' = pj) := by
    intro j' hj'
    have hj'' : j' < (holders t false).length := by rw [hSl]; omega
    have e1 : sv.val[j'].val = G.point ((holders t false)[j']) := by
      have := congrArg (fun l => l[j']?) hsv
      simp [hsp, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj''] at this
      exact this
    constructor
    · intro e
      have e2 : G.point ((holders t false)[j']) = G.point j := by rw [← e1, e, hseat]
      have e3 := point_injOn_old ht (seats_sub (t := t) false (List.mem_toFinset.2 (List.getElem_mem hj''))) hj e2
      rw [hpjdef, ← e3, List.Nodup.idxOf_getElem (Packed.seats_nodup false)]
    · intro e
      subst e
      apply UScalar.eq_of_val_eq
      rw [e1, hseat]
      exact congrArg G.point (List.getElem_idxOf hpj)
  refine Turns.span_loop _ (fun p (o : Std.Array Usize 2#usize) => o.val.map (·.val) = if pj < p then [X, Y] else [0, 0])
    _ _ _ _ (by simp) (by simp [Array.repeat_val]) ?_ ?_
  · intro j' it it' o hj' en I
    have hj'l : j'.val < sv.val.length := by simpa using hj'
    have hol : o.val.length = 2 := o.property
    simp only [packed.given.given_form_loop.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    split
    · rename_i e
      have ej : j'.val = pj := (hseatm j'.val hj'l).1 (hx ▸ e)
      have I0 : o.val.map (·.val) = [0, 0] := by rw [I, if_neg (by omega)]
      have hjm1 : j'.val + (Slice.len sv).val ≤ Usize.max := by
        have h1 : (Slice.len sv).val = sv.val.length := Slice.len_val sv
        rw [h1]; omega
      have hjm2 : j'.val + (Slice.len kv).val ≤ Usize.max := by
        have h1 : (Slice.len kv).val = kv.val.length := Slice.len_val kv
        rw [h1]; omega
      step as ⟨c0, hc0⟩
      step with given_count_spec (Slice.len sv) fv j' c0 (by simp; omega) (by simp; omega) (by simp; omega)
        hjm1 as ⟨i3, hi3⟩
      step as ⟨y0, back, hy0, hback⟩
      step with shape_keeps_spec h j' as ⟨b, hb⟩
      split
      · rename_i hbt
        have hjw : j'.val < #t.signers := by simpa [hb] using hbt
        step as ⟨c1, hc1⟩
        step with given_count_spec (Slice.len kv) fv j' c1 (by simp; omega) (by simp; omega) (by simp; omega)
          hjm2 as ⟨i6, hi6⟩
        step as ⟨a, ha⟩
        refine ⟨_, rfl, ?_⟩
        rw [if_pos (by omega), ha, hback]
        have hcl : counts.val.length = 2 := counts.property
        have hc0' : c0.val = counts.val[0]!.val := by rw [hc0, getElem!_pos counts.val 0 (by omega)]
        have hc1' : c1.val = counts.val[1]!.val := by rw [hc1, getElem!_pos counts.val 1 (by omega)]
        simp only [Array.set_val_eq, List.map_set, I0]
        rw [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl]
        simp only [List.set_cons_zero, List.set_cons_succ]
        rw [hi3, hi6, hX, hY, if_pos (show pj < #t.signers by omega), Slice.len_val, Slice.len_val, hfv, hc0', hc1', ej]
        simp only [Slice.length, hsvl, hkvl]
      · rename_i hbt
        have hjw : ¬ j'.val < #t.signers := by simpa [hb] using hbt
        refine ⟨_, rfl, ?_⟩
        rw [if_pos (by omega), hback]
        have hcl : counts.val.length = 2 := counts.property
        have hc0' : c0.val = counts.val[0]!.val := by rw [hc0, getElem!_pos counts.val 0 (by omega)]
        simp only [Array.set_val_eq, List.map_set, I0]
        rw [show (0#usize).val = 0 from rfl]
        simp only [List.set_cons_zero]
        rw [hi3, hX, hY, if_neg (show ¬ pj < #t.signers by omega), Slice.len_val, hfv, hc0', ej]
        simp only [Slice.length, hsvl]
    · rename_i e
      have ej : j'.val ≠ pj := fun h' => e (hx ▸ (hseatm j'.val hj'l).2 h')
      refine ⟨_, rfl, ?_⟩
      rw [I]
      by_cases h1 : pj < j'.val
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  · intro it it' o en I
    simp only [packed.given.given_form_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [I, if_pos (by simp; rw [hsvl, ← hSl]; exact hpj)]

omit [X : Rust.Ext] in
@[step] theorem given_at_game (ht : Ok t) (b : Bool) (seats : Slice U8)
    (hs : seats.val.map (·.val) = (holders t b).map G.point) (f : Usize) (hf : f.val = t.f) {j : Party G}
    (hj : j ∈ t.parties) (seat : U8) (hseat : seat.val = G.point j) {n : ℕ} (hn : n ≠ 2) (count : Usize) :
    packed.given.given_at seats f seat count ⦃ r => r.val.map (·.val) = gotAt t j n (b, false, count.val) ⦄ := by
  have hn' : (seats.val.map (·.val)).Nodup := by rw [hs]; exact parties_map_nodup ht b
  have hm : seats.val.length ≤ 256 := by
    have := congrArg List.length hs; simp at this; have := parties_length_le ht b; omega
  step with given_at_spec seats f seat count hn' hm as ⟨r, er⟩
  rw [er, hs, hseat, hf]
  have hsl : seats.val.length = (holders t b).length := by simpa using congrArg List.length hs
  by_cases hjb : j ∈ holders t b
  · rw [if_pos ((mem_map_point ht b hj).2 hjb), idxOf_map_point ht b hjb, hsl]
    have hp := List.idxOf_lt_length_of_mem hjb
    have e : (holders t b)[(holders t b).idxOf j] = j := List.getElem_idxOf hp
    unfold gotAt
    simp only [if_neg hn]
    apply List.filter_congr
    intro g _
    rw [← e, decide_eq_decide, mem_rotate_drop (Packed.seats_nodup b) hp, e, not_lt]
  · rw [if_neg (fun h => hjb ((mem_map_point ht b hj).1 h))]
    exact (gotAt_off t hn _ hjb).symm
end Refine.MoulinMajorityFull.Packed
