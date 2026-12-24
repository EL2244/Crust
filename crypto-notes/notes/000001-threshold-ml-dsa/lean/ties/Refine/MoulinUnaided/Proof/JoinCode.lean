import Refine.MoulinUnaided.Proof.DealCode
import Refine.MoulinUnaided.Proof.SignSteps
import Refine.MoulinUnaided.Proof.Dealing
import Refine.MoulinUnaided.Proof.KeySteps
/-! # src/reshare/join.rs, with the parts of src/reshare.rs that both sides use -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] (w : Wide) {ch : Chan} {L : channel.Landed} {l : Landed} {fs : List Field}
omit X in
theorem Ends.cases {α β} {R : α → β → Prop} {r x} (h : Ends R r x) :
    (∃ a b, r = .Ok a ∧ x = .ok b ∧ R a b) ∨ ∃ e, r = .Err e ∧ x = .error e := by
  cases r <;> cases x <;> simp_all [Ends]
omit X in
theorem key_macs : placement.KEY_WITH_MACS ⦃ n => n.val = 5895 ⦄ := by
  unfold placement.KEY_WITH_MACS
  have : placement.KEY_VECTOR.val = 2946 := by simp [placement.KEY_VECTOR]
  step*
omit X in
theorem count_fields (h : LandedIs L l) : channel.Landed.count L ⦃ n => n.val = l.fields.length ⦄ :=
  (spec_ok _).2 (by rw [← h.fields.eq]; simp)
omit X in
theorem places_new {ps : Parties} {j} (h : ps.IsNew j) : j ∉ ps.places .signers := by simpa [Parties.places, Parties.IsNew] using h
omit X in
theorem quorum_le {C : Com} (hC : C.Valid) {S} (h : C.Quorum S) : 2 ≤ S.length ∧ S.length ≤ 128 := by
  have nodup : S.Nodup := (List.isChain_iff_pairwise.1 h.2.1).imp ne_of_lt
  have := List.toFinset_card_of_nodup nodup ▸ Finset.card_le_card (show S.toFinset ⊆ Finset.Icc 1 C.N from fun i hi =>
    Finset.mem_Icc.2 (h.2.2 i (List.mem_toFinset.1 hi)))
  have := hC.2.1; have := hC.2.2.2.1; have := h.1
  simp at *; omega
omit X in
/-- The summed values of the first field, which goes to all. -/
theorem to_all_length {n more} (hl : Heard ch (toAll n :: more) L l) :
    (l.values P 0).length = n ∧ (l.common.getD 0 []).length = (Form.mod P n).len := by
  have := (hl.2.1.2 0 (toAll n) (by simp [hl.2.2])).1 fun _ => .inr (by simp [toAll, plain])
  have e : (toAll n).common ch.parties = [.mod P n] := by simp [Field.common, toAll, plain, Form.summed, Form.mod]
  rw [e] at this
  exact ⟨(pack_read count_P this).1, by simpa using this.1⟩
omit X in
theorem sums_parts {v : List U64} {u} (h : SumsAre v u) : v.length = 7196 ∧ Below P (v.take 5895) (authValues u.D) ∧
    Below P (v.take (5 * 256)) u.D.1.s1 ∧ Below P (v.drop 5895) (wideValues (u.a, u.db)) := by
  have len := h.length
  simp only [List.length_append, List.length_ofFn] at len
  have a : Below P (v.take 5895) (authValues u.D) := by
    show nats _ = _
    rw [nats, List.map_take, ← nats, h, List.map_append, List.take_left' (by rw [List.length_map, List.length_ofFn]), List.map_ofFn]; rfl
  refine ⟨len, a, Upto.below ⟨by simp; omega, fun j _ => ?_⟩, ?_⟩
  · have := j.isLt
    have e := a.upto.2 ⟨j, by omega⟩ (by simp; omega)
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_take] at e ⊢
    refine e.congr ?_
    rw [authValues, append_left' _ _ (by omega), append_left' _ _ (by omega)]
    rfl
  · show nats _ = _
    rw [nats, List.map_drop, ← nats, h, List.map_append, List.drop_left' (by rw [List.length_map, List.length_ofFn]), List.map_ofFn]; rfl
omit X in
theorem vec1 {T} (a : T) : (alloc.slice.Slice.into_vec (Array.make 1#usize [a]).to_slice).val = [a] := rfl
omit X in
theorem vec2 {T} (a b : T) : (alloc.slice.Slice.into_vec (Array.make 2#usize [a, b]).to_slice).val = [a, b] := rfl
omit X in
theorem sums_of {v : List U64} {x : List Fp} (h : Holding v x) (len : v.length = 7196) : SumsAre v (sumsOf false x) := by
  have lx : x.length = 7196 := h.length.symm.trans len
  have part (n) (y : List Fp) (hy : y.length = n) : List.ofFn (chunk n y 0) = y :=
    List.ext_getElem (by simp [hy]) fun i h1 h2 => by simp [chunk, h2]
  have head : chunk 5895 x 0 = chunk 5895 (x.take 5895) 0 := funext fun i => by
    simp [chunk, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt]
  show Holding v (List.ofFn (authValues (authOf x)) ++ List.ofFn (wideValues (wideOf (chunk 1301 (x.drop 5895) 0))))
  rw [auth_of, wide_of, head, part 5895 _ (by simp; omega), part 1301 _ (by simp; omega), List.take_append_drop]
  exact h
include w
theorem ciphertexts_spec (hl : Heard ch fs L l) (hp : ch.party) {a} (hf : fs = a ++ [ciphertexts .signers .new, ciphertexts .new .all])
    (hr : ch.parties.reshare) (here : ch.place ∈ ch.parties.places .all) : reshare.ciphertexts L ⦃ y =>
      bytes y.val = l.tail 2 ∧ y.val.length = 1568 * (ch.parties.keyed ch.place).length ⦄ := by
  have := usize_big
  have count : l.fields.length = a.length + 2 := by rw [hl.2.2, hf]; simp
  have own (k f) (e : l.fields[k]? = some f) := (hl.2.1.2 k f e).2 hp
  have o1 := (own a.length (ciphertexts .signers .new) (by simp [hl.2.2, hf])).1
  have o2 := (own (a.length + 1) (ciphertexts .new .all) (by simp [hl.2.2, hf])).1
  have tail : l.tail 2 = l.own.getD a.length [] ++ l.own.getD (a.length + 1) [] := by
    have c := hl.1.counts.2
    rw [Landed.tail, count, Nat.add_sub_cancel, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_of_length_le (by omega), List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp
  have sum : (l.tail 2).length = 1568 * (ch.parties.keyed ch.place).length := by
    have inside := (hl.2.1.1 ▸ hl.1.fine : ch.parties.Fine)
    have rep (n) : len (List.replicate n [Form.bytes 1568]).flatten = 1568 * n := by
      simp [len, Form.len, Form.bytes, mul_comm]
    have split : ch.parties.places .all = ch.parties.places .signers ++ ch.parties.places .new := by
      simp only [Parties.places, List.range_eq_range']; rw [← List.range'_append_1, zero_add]
    rw [tail, List.length_append, o1, o2]
    have own' (src dst) : len ((ciphertexts src dst).own ch.parties ch.place) =
        if ch.place ∈ ch.parties.places dst then 1568 * ((ch.parties.places src).erase ch.place).length else 0 := by
      unfold Field.own; split_ifs with h h' <;> first | exact rep _ | rfl | contradiction
    rw [own', own', if_pos here]
    simp only [Parties.keyed, Parties.others, hr, not_true, false_or]
    by_cases new : ch.parties.IsNew ch.place
    · have m : ch.place ∈ ch.parties.places .new := by simpa [split, places_new new] using here
      rw [if_pos m, List.filter_eq_self.2 (by simp [new]), split, List.erase_append_right _ (places_new new),
        List.erase_of_not_mem (places_new new), List.length_append, mul_add]
    · have m : ch.place ∉ ch.parties.places .new := by simp [Parties.places, Parties.IsNew] at new ⊢; omega
      have old : ch.place ∈ ch.parties.places .signers := by simpa [Parties.places, Parties.IsNew] using new
      rw [if_neg m, split, List.erase_append_left _ old, List.filter_append, List.filter_eq_nil_iff.2 fun k hk => by
        have : ¬ ch.parties.IsNew k := fun h => places_new h (List.mem_of_mem_erase hk); simp [new, this],
        List.filter_eq_self.2 fun k hk => by
          have : ch.parties.IsNew k := (List.mem_range'_1.1 hk).1
          simp [this], List.erase_of_not_mem m]
      simp
  unfold reshare.ciphertexts
  refine spec_bind (count_fields hl.1) fun i hi => ?_
  step as ⟨i1, h1, _⟩
  refine spec_bind (private_spec w hl.1 (by omega)) fun s hs => spec_bind (to_vec_spec' _ (fun _ => rfl) s) fun g hg => ?_
  refine spec_bind (count_fields hl.1) fun i2 h2 => ?_
  step as ⟨i3, h3, _⟩
  refine spec_bind (private_spec w hl.1 (by omega)) fun s' hs' => ?_
  rw [show i1.val = a.length by omega] at hs
  rw [show i3.val = a.length + 1 by omega] at hs'
  have few := (hl.2.1.1 ▸ hl.1.fine : ch.parties.Fine)
  have both : bytes (g.val ++ s'.val) = l.tail 2 := by rw [tail, ← hs, ← hs', hg, bytes, List.map_append]; rfl
  have small : (ch.parties.keyed ch.place).length ≤ 256 :=
    (List.length_filter_le ..).trans ((List.length_erase_le ..).trans (few.places _))
  have total := congrArg List.length both
  simp only [bytes, List.length_map, List.length_append] at total
  exact spec_mono (extend_spec' _ (fun _ => rfl) g s' (by omega)) fun r hr => ⟨hr ▸ both, by rw [hr, List.length_append]; omega⟩
theorem test_mod_q_spec {x y : Slice U64} {u ws g Xi C} (hx : SumsAre x.val u) (hw : WeightsAre ws g) (hy : Below P y.val Xi)
    (hl : Heard ch fs L l) (hf : fs[1]? = some (listedQ .new)) (hC : Com.Valid C) (hn : ch.parties.new = C.N) {t : Usize} (ht : t.val = C.T) :
    reshare.test_mod_q x ws y L t ⦃ r => Ends (fun _ _ => True) r
      (check .DegreeModQ (Conforms C.model g Xi (dqOf u.D u.a) (listsOf (l.listed q 1)))) ⦄ := by
  obtain ⟨len, -, base, wide⟩ := sums_parts hx
  have sorted : C.model.parties.sort (· ≤ ·) = C.indices := by
    simp only [Com.model]
    exact (List.toFinset_sort (· ≤ ·) (by simp [Com.indices, List.nodup_range'])).2 (by simp [Com.indices, List.pairwise_le_range'])
  have card : Finset.card C.model.parties = C.N := by rw [← Finset.length_sort (· ≤ ·), sorted]; simp [Com.indices]
  unfold reshare.test_mod_q
  have hB : convert.BASE.val = 1280 := by simp [convert.BASE]
  refine spec_bind key_macs fun i hi => ?_
  step as ⟨s, hs, _⟩
  step as ⟨s1, hs1, _⟩
  refine spec_bind (converts.2.2.1 s s1 u.D u.a u.db (by rw [hs, hi]; exact wide) (by rw [hs1, hB]; exact base)).1 fun d hd => ?_
  refine spec_bind (listed_q w hl hf) ?_
  rintro v ⟨hv, lv⟩
  refine spec_mono (converts.2.2.2.2 C.model ws g y Xi d.deref v.deref _ (listsOf (l.listed q 1)) t hw hy (by simpa using hd) ?_ ht
    (card ▸ hC.2.2.1) (card ▸ hC.2.2.2.1)) fun r hr => ?_
  · have n128 := hC.2.2.2.1
    have rk (i) (h1 : 1 ≤ i) (h2 : i ≤ C.N) : rank C.model.parties i = i := by
      rw [rank, show C.model.parties.filter (· ≤ i) = Finset.Icc 1 i by ext k; simp [Com.model, Com.indices]; omega]; simp
    have len : (l.listed q 1).length = 21 * C.N := hv.length.symm.trans (by rw [lv]; simp [Parties.places, hn])
    rw [show nats v.deref.val = (l.listed q 1).map ZMod.val by rw [deref_val]; exact hv, listedValues, sorted, Com.indices]
    generalize l.listed q 1 = z at len
    have all : ∀ n ≤ C.N, (List.range' 1 n).flatMap (fun i => List.ofFn fun j =>
        (listsOf z (.ofNat _ (rank C.model.parties i - 1)) j).val) = (z.take (21 * n)).map ZMod.val := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range'_concat, List.flatMap_append, ih (by omega), mul_add, List.take_add, List.map_append, List.flatMap_singleton,
          rk _ (by omega) (by omega)]
        refine congrArg _ (List.ext_getElem (by simp; omega) fun j h1 h2 => ?_)
        simp only [List.length_ofFn] at h1
        simp only [List.getElem_ofFn, listsOf, Fin.val_ofNat, List.getElem_map, List.getElem_take, List.getElem_drop]
        rw [show (1 + 1 * n - 1) % 128 = n by omega, List.getD_eq_getElem _ _ (by omega)]
    rw [all _ le_rfl, List.take_of_length_le len.le]
  · rw [hr, check]; split_ifs <;> simp [Ends]
variable {o c g} {old C : Com} {G} (ho : ComIs o old) (hc : ComIs c C) (hg : GroupIs g G)
include ho hc hg
theorem task_of_spec (S : Slice U8) : reshare.task_of o g S c ⦃ r => Ends (fun t j => jobOf t = j ∧ t.kind = .Reshare ∧
    old.Quorum j.signers ∧ t.design = labels.NAME) r (moving calls old G (nats S.val) C) ⦄ := by
  unfold reshare.task_of moving
  refine spec_bind (com_numbers w ho).2.2.2.2.1 fun a ha => ?_
  rw [array_eq, bind_tc_ok]
  generalize hb : decide (g.committee = a) = b
  refine spec_bind (Pₘ := fun b1 => b1 = true ↔ G.committee = old.hash calls ∧ old.Quorum (nats S.val)) ?_ fun b1 h1 => ?_
  · have e : b = true ↔ G.committee = old.hash calls := by
      rw [← hb, ← hg.1, ← ha, bytes_inj, decide_eq_true_iff]; exact ⟨fun h => h ▸ rfl, fun h => Aeneas.Std.Array.ext _ _ h⟩
    split
    · exact spec_mono (com_quorum w ho S) fun _ h => by simp [h, e.1 ‹_›]
    · exact (spec_ok _).2 (by simp [← e, *])
  rw [check_eq, bind_tc_ok]
  cases b1
  · simp only [asks, if_false, bind_tc_ok]
    rw [check, if_neg fun h => Bool.false_ne_true (h1.2 ⟨h.1, h.2.1⟩)]
    exact (spec_ok _).2 rfl
  simp only [asks, if_true, bind_tc_ok]
  have count : S.len.val = (nats S.val).length := by simp [nats]
  refine spec_bind (params_err ho.shaped _) ?_
  rintro _ (⟨p, rfl, serves⟩ | ⟨rfl, serves⟩) <;> rw [count] at serves <;> simp only [asks, bind_tc_ok]
  swap
  · rw [check, if_neg fun h => serves h.2.2.1]
    exact (spec_ok _).2 rfl
  refine spec_bind (com_numbers w ho).2.2.1 fun i hi => spec_bind (com_numbers w hc).2.2.1 fun j hj => ?_
  refine spec_bind (Pₘ := fun b2 => b2 = true ↔ old.set = C.set ∧ C.Follows old) ?_ fun b2 h2 => ?_
  · have e : i = j ↔ old.set = C.set := by rw [← hi, ← hj]; exact UScalar.eq_equiv ..
    split
    · exact spec_mono (may_follow_spec w ho hc) fun _ h => by simp [h, e.1 ‹_›]
    · exact (spec_ok _).2 ⟨nofun, fun h => absurd (e.2 h.1) ‹_›⟩
  rw [check_eq, bind_tc_ok]
  cases b2
  · simp only [asks, if_false, bind_tc_ok]
    rw [check, if_neg fun h => Bool.false_ne_true (h2.2 h.2.2.2)]
    exact (spec_ok _).2 rfl
  simp only [asks, if_true, bind_tc_ok]
  refine spec_bind (to_vec_spec' _ (fun _ => rfl) S) fun v hv => spec_bind (com_numbers w hc).2.2.2.2.1 fun a1 e1 => ?_
  refine spec_bind (group_facts w hg).2.1 fun a2 e2 => ?_
  rw [check, if_pos ⟨(h1.1 rfl).1, (h1.1 rfl).2, serves, h2.1 rfl⟩]
  exact (spec_ok _).2 ⟨by simp [jobOf, hg.1, hg.2.1, hv, e1, e2], rfl, (h1.1 rfl).2, rfl⟩
theorem admit_move (y : Slice U8) : reshare.admit o g c y ⦃ r => Ends (fun t j => jobOf t = j ∧ t.kind = .Reshare ∧
    old.Quorum j.signers ∧ t.design = labels.NAME) r (admitMove calls old G C (bytes y.val)) ⦄ := by
  unfold reshare.admit admitMove
  refine spec_bind (admit_spec w y) fun r hr => ?_
  rcases hr.cases with ⟨t, j, rfl, e, rfl, -⟩ | ⟨a, rfl, e⟩ <;> simp only [asks, bind_tc_ok, e, ok_bind, err_bind]
  swap; · exact (spec_ok _).2 rfl
  refine spec_bind (task_of_spec w ho hc hg _) fun r hr => ?_
  rw [show nats t.signers.deref.val = (jobOf t).signers by simp [jobOf]] at hr
  rcases hr.cases with ⟨t', j, rfl, e, rfl, kind, quorum, dm⟩ | ⟨a, rfl, e⟩ <;> simp only [asks, bind_tc_ok, e, ok_bind, err_bind]
  swap; · exact (spec_ok _).2 rfl
  have few : t'.signers.val.length < 256 := by have := quorum_le ho.2 quorum; simp [jobOf, nats] at this; omega
  refine spec_bind (task_is w few dm y) fun r hr => ?_
  rcases hr.cases with ⟨_, _, rfl, e, -⟩ | ⟨a, rfl, e⟩ <;> simp only [asks, bind_tc_ok, e, ok_bind, err_bind]
  exacts [(spec_ok _).2 ⟨rfl, kind, quorum, dm⟩, (spec_ok _).2 rfl]
variable {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : placement.Placement}
omit ho hc hg
set_option maxHeartbeats 1000000 in
theorem join_meets (B : Box I pl.layout En σ) {K} (hK : Encapsulates K) : Meets (·.channel) (fun s c => { s with channel := c })
    (JoinIs En σ pl) (joinCode I) calls (joining calls K En) () ShareIs fun _ _ => True := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun s ch st fs c h => ⟨h, h⟩, ?_, ?_, ?_, fun _ _ _ _ _ _ _ => rfl⟩
  · rintro s ch ⟨old, new, G, ctx, kem, coins, pts, ph⟩ fs ⟨-, -, -, -, -, -, -, -, -, -, h⟩ task rfl
    cases ph <;> first | exact task h.1 | simp [nonces] at h
  swap
  · exact fun s ch st g sums h _ _ _ no => absurd h.1 no
  rintro s ch₀ ⟨old, new, G, ctx, kem, coins, pts, ph⟩ L l ⟨party, ps, isNew, quorum, ho, hc, hg, hctx, rfl, hpts, h⟩ hn hL hF
  dsimp only at ps quorum ho hc hg hctx hpts
  obtain ⟨e1, e2, e3, e4⟩ : (ch₀.absorb calls l).parties = ch₀.parties ∧ (ch₀.absorb calls l).place = ch₀.place ∧
      (ch₀.absorb calls l).party = ch₀.party ∧ (ch₀.absorb calls l).task = none := by
    unfold Chan.absorb; split <;> simp [*]
  have hl : Heard (ch₀.absorb calls l) l.fields L l := ⟨hL, by simpa only [Landed.Formed, e1, e2, e3] using hF, rfl⟩
  have tossed {t a k r x} (h : TossesIs ch₀ t a k r x) : TossesIs (ch₀.absorb calls l) t a k r x := by simpa only [TossesIs, e1] using h
  have sealed {e m} (h : SealedIs ch₀ e m) : SealedIs (ch₀.absorb calls l) e m := by simpa only [SealedIs, e1, e2] using h
  rw [← e1] at ps; rw [← e1, ← e2] at isNew; rw [← e3] at party ⊢
  generalize ch₀.absorb calls l = ch at *
  have here := (hn.keys party).1
  have m : (alloc.vec.Vec.len s.channel.parties.signers).val = σ.signers.length ∧
      ch.parties.signers.length = (alloc.vec.Vec.len s.channel.parties.signers).val := by
    have := congrArg (·.signers.length) hn.parties
    simp only [partiesOf, nats, List.length_map] at this
    simp [← this, ps] at *; simp [← this, ps]
  have n : ch.parties.signers.length = σ.signers.length := by rw [ps]
  have kind : s.channel.parties.kind = .Reshare := by simpa [partiesOf, ps] using congrArg (·.reshare) hn.parties
  /- A round in which this party sends nothing but the entries d. -/
  have quiet {ch' : Chan} (same : ch'.parties = ch.parties ∧ ch'.place = ch.place) (f : Field)
      (h : f.src = .signers ∨ (∃ t, f.route = .echo t) ∧ f.newEntry = []) : Sized ch' f [] := fun _ mem => by
    rw [same.1, same.2] at *
    rcases h with h | ⟨⟨t, h⟩, h'⟩
    · exact absurd (h ▸ mem) (places_new isNew)
    · simp [h, Field.entryOf, isNew, h', len]
  have engine (st) (f) (hf : f ∈ En.fields st σ.signers.length) : f.src = .signers := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    exact ((B.shape st).2 i _ (List.getElem?_eq_getElem hi)).1
  have silent {ch' : Chan} (same : ch'.parties = ch.parties ∧ ch'.place = ch.place) {v : alloc.vec.Vec wire.Field} {fs}
      (hv : FieldsAre v.val ch.parties fs) (all : ∀ f ∈ fs, f.src = .signers ∨ (∃ t, f.route = .echo t) ∧ f.newEntry = []) :
      channel.Round.silent v ⦃ R => RoundIs R ch' (withFirst fs []) ⦄ :=
    spec_mono (with_first_spec w v _) fun R ⟨h1, h2⟩ => ⟨same.1 ▸ h1 ▸ hv, by rw [h2, withFirst, ← hv.eq]; simp [owned], by
      rw [withFirst, List.nil_append, List.length_nil, Nat.sub_zero, ← List.map_const', List.forall₂_map_right_iff, List.forall₂_same]
      exact fun f hf => quiet same f (all f hf)⟩
  have follow {s' : reshare.join.Join E} {ph' v fs} {ch' : Chan} {st' β} {k : _ → Result β} {post}
      (same : ch'.parties = ch.parties ∧ ch'.place = ch.place) (hv : FieldsAre v.val ch.parties fs)
      (all : ∀ f ∈ fs, f.src = .signers ∨ (∃ t, f.route = .echo t) ∧ f.newEntry = [])
      (next : JoinIs En σ s.placement { s' with phase := ph' } ch' st' fs)
      (fin : ∀ R, Left (JoinIs En σ s.placement) (joinCode I) (joining calls K En) ShareIs (fun _ _ => True) { s' with phase := ph' } ch' st'
        (.Round R) (.round (withFirst fs [])) → k (R, { s' with phase := ph' }) ⦃ post ⦄) :
      (reshare.join.Join.follow I s' ph' v >>= k) ⦃ post ⦄ :=
    spec_bind (spec_bind (Pₘ := fun R => RoundIs R ch' (withFirst fs [])) (silent same hv all) fun R hR =>
      (spec_ok _).2 (show RoundIs R ch' (withFirst fs []) ∧ _ = _ from ⟨hR, rfl⟩)) (Pₘ := fun x => RoundIs x.1 ch' (withFirst fs []) ∧
        x.2 = { s' with phase := ph' }) fun ⟨R, _⟩ ⟨hR, e⟩ => by cases e; exact fin R ⟨hR, next⟩
  have one {f : wire.Field} {g} (h : FieldsAre [f] ch.parties g) :
      FieldsAre (alloc.slice.Slice.into_vec (Array.make 1#usize [f]).to_slice).val ch.parties g := h
  have base {s' : reshare.join.Join E} (e : s'.old = s.old ∧ s'.new = s.new ∧ s'.public = s.public ∧ s'.task_hash = s.task_hash ∧
      s'.placement = s.placement) {ch' : Chan} (same : ch'.parties = ch.parties ∧ ch'.place = ch.place ∧ ch'.party = ch.party) {p} (hp : PointsIs s'.points p) :
      ch'.party ∧ ch'.parties = ⟨true, σ.signers, new.N⟩ ∧ ch'.parties.IsNew ch'.place ∧ old.Quorum σ.signers ∧ ComIs s'.old old ∧
        ComIs s'.new new ∧ GroupIs s'.public G ∧ bytes s'.task_hash.val = ctx ∧ s'.placement = s.placement ∧ PointsIs s'.points p := by
    obtain ⟨a, b, c, d, e⟩ := e
    rw [same.1, same.2.1, same.2.2, a, b, c, d]; exact ⟨party, ps, isNew, quorum, ho, hc, hg, hctx, e, hp⟩
  show reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.step I s () L ⦃ _ ⦄
  unfold reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.step
  have keeps {s' : reshare.join.Join E} {ch' : Chan} {p fs} (c ph') (e : s'.old = s.old ∧ s'.new = s.new ∧ s'.public = s.public ∧
      s'.task_hash = s.task_hash ∧ s'.placement = s.placement) (same : ch'.parties = ch.parties ∧ ch'.place = ch.place ∧ ch'.party = ch.party)
      (hp : PointsIs s'.points p) (rest : ch'.party ∧ ch'.parties = ⟨true, σ.signers, new.N⟩ ∧ ch'.parties.IsNew ch'.place ∧
        old.Quorum σ.signers ∧ ComIs s'.old old ∧ ComIs s'.new new ∧ GroupIs s'.public G ∧ bytes s'.task_hash.val = ctx ∧
        s'.placement = s.placement ∧ PointsIs s'.points p → JoinIs En σ s.placement s' ch' ⟨old, new, G, ctx, kem, c, p, ph'⟩ fs) :=
    rest (base e same hp)
  have opening {s' : reshare.join.Join E} (e : s'.placement = s.placement ∧ s'.channel.parties = s.channel.parties) (r : Usize) (d) :
      reshare.join.Join.opening I s' r d ⦃ R => FieldsAre R.fields.val ch.parties (keyFields En false σ.signers.length r) ∧
        owned R.data.val = (withFirst (keyFields En false σ.signers.length r) (owned d.val)).data ⦄ := by
    simp only [reshare.join.Join.opening, placement.Placement.impl.layout, bind_tc_ok, e.1, e.2]
    refine spec_bind (reshare_opening_spec w hn.fine B m) fun v hv => spec_mono (with_first_spec w v d) fun R ⟨h1, h2⟩ => ?_
    rw [m.1] at hv
    exact ⟨h1 ▸ hv, by rw [h2, withFirst, ← hv.eq]; simp [owned]⟩
  have sized {ch' : Chan} (same : ch'.parties = ch.parties ∧ ch'.place = ch.place) {fs : List Field}
      (all : ∀ f ∈ fs, f.src = .signers ∨ (∃ t, f.route = .echo t) ∧ f.newEntry = []) :
      List.Forall₂ (Sized ch') fs (List.replicate fs.length []) := by
    rw [← List.map_const', List.forall₂_map_right_iff, List.forall₂_same]; exact fun f hf => quiet same f (all f hf)
  have newPlace : ch.place ∈ ch.parties.places .new := by
    simp only [Parties.places, Parties.IsNew, List.mem_range, List.mem_range'_1] at here isNew ⊢; omega
  have news : (ch.parties.places .new).length = new.N := by simp [Parties.places, ps]
  have values {k more} (hf : l.fields = toAll k :: more) (hk : k ≤ 2 ^ 20) :
      channel.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar L 0#usize ⦃ v =>
        Holding v.val (l.values P 0) ∧ v.val.length = k ⦄ := by
    obtain ⟨a, b⟩ := to_all_length (hf ▸ hl)
    exact spec_mono (values_p w hL (by simp [hf]) (by rw [show (0#usize).val = 0 from rfl, b, Form.len, Form.mod, bitsOf_P]; dsimp only; omega))
      fun v hv => ⟨hv, hv.length.trans a⟩
  have seedCheck : reshare.SEED_CHECK.val = [.SeedCommit, .SeedOpen] := by simp [reshare.SEED_CHECK]
  have sumsCheck : reshare.SUMS_CHECK.val = [.ConvertCommit, .ConvertOpen] := by simp [reshare.SUMS_CHECK]
  have title {A : Array labels.Echo 2#usize} {x y} (h : A.val = [x, y]) : A.index_usize 0#usize = ok x ∧ A.index_usize 1#usize = ok y := by
    simp [Array.index_usize, h]
  have same : ch.parties = ch.parties ∧ ch.place = ch.place ∧ ch.party = ch.party := ⟨rfl, rfl, rfl⟩
  cases ph <;> simp only [joining, n] <;> dsimp only at h
  case nonces =>
    obtain ⟨phase, hco, st, hk, ht, hf⟩ := h
    simp only [phase, reshare.join.Join.upload, LawfulMonad.bind_assoc]
    refine spec_bind (derive_spec hco st _) ?_
    rintro c ⟨C', e, hc', -⟩
    rw [← hn.sid, e, ok_bind]
    refine spec_bind (encapsulate_spec w hK hn party hc' ho hc (by simp [kind]) (by rw [ps]; exact ⟨quorum.2.2, le_rfl⟩)) fun r hr => ?_
    rcases hr.cases with ⟨x, mine, rfl, e, hx⟩ | ⟨a, rfl, e⟩ <;> simp only [asks, bind_tc_ok, e, ok_bind, err_bind, LawfulMonad.bind_assoc, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    refine spec_bind (tosses_draw w hn party hc' (tossed ht) (by norm_num)) ?_
    rintro ⟨r, t⟩ hr
    rcases Ends.cases hr with ⟨y, ⟨_, rnds⟩, e', e, rfl, ylen, rlen, ht'⟩ | ⟨a, e', e⟩ <;> dsimp only at e' <;> subst e' <;>
      simp only [asks, bind_tc_ok, show [4] = List.range' 4 1 from rfl, e, ok_bind, err_bind, LawfulMonad.bind_assoc, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    refine spec_bind (erase_spec hc' _) fun c1 h1 => spec_bind (erase_spec h1 _) fun c2 h2 => spec_bind (erase_spec h2 _) fun c3 _ => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (opening ⟨rfl, rfl⟩ _ _) ?_
    rintro R ⟨hR, data⟩
    replace data : owned R.data.val = (withFirst (keyFields En false σ.signers.length 1) [bytes y.val]).data := data
    obtain ⟨rnd, rfl⟩ := List.length_eq_one_iff.1 rlen
    let mid := commitments 3 .signers .signers :: En.fields .upload σ.signers.length ++ [ciphertexts .signers .new]
    have shape : keyFields En false σ.signers.length 1 = commitments 1 .new .all :: (mid ++ [ciphertexts .new .all]) := by simp [keyFields, mid]
    have data' : owned R.data.val = (bytes y.val :: List.replicate mid.length []) ++ [[]] := by
      rw [data, shape]; simp [withFirst, List.replicate_succ']
    have dlen : R.data.val.length = mid.length + 2 := by simpa [owned] using congrArg List.length data'
    step as ⟨last, hlast, _⟩
    replace hlast : last.val = mid.length + 1 := by rw [hlast]; simp [dlen]
    refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun v hv => spec_bind (alloc.vec.Vec.index_mut_usize_spec R.data last (by simp [dlen, hlast])) ?_
    rintro ⟨_, back⟩ ⟨-, hback'⟩
    have hback (x) : (back x).val = R.data.val.set last.val x := by simp [show back = _ from hback']
    have new' : owned (back v).val = (bytes y.val :: List.replicate mid.length []) ++ [mine.flatMap (·.1)] := by
      rw [hback, owned, List.map_set, ← owned, data', show last.val = (bytes y.val :: List.replicate mid.length []).length by simp [hlast],
        List.set_append_right _ _ le_rfl, Nat.sub_self, hv, ← hx.1]; simp
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, hn, rfl, ⟨hR, ?_, ?_⟩, keeps _ (.upload mine rnd) ⟨rfl, rfl, rfl, rfl, rfl⟩ same hpts fun ⟨a, b, c, d, e, f, g, h, i, j⟩ =>
      ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, hx, hk, ht', rfl⟩⟩
    · rw [new', ← data, data', List.dropLast_concat]
    · show List.Forall₂ _ (keyFields En false σ.signers.length 1) (_ ++ [mine.flatMap (·.1)])
      rw [← data, data', List.dropLast_concat, shape]
      refine .cons (fun _ _ => ?_) (List.rel_append (sized ⟨rfl, rfl⟩ fun f hf => .inl ?_) (.cons (fun _ _ => ?_) .nil))
      · simp [commitments, plain, Field.sent, newPlace, Field.entryOf, len, Form.len, Form.bytes, ylen]
      · simp only [mid, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
        rcases hf with (rfl | hf) | rfl
        exacts [rfl, engine _ _ hf, rfl]
      · have : (mine.flatMap (·.1)).length = 1568 * mine.length := by
          rw [List.length_flatMap, List.map_congr_left (g := fun _ => 1568) fun x hx' => (hx.2.2.2 x hx').1]; simp [mul_comm]
        simp [this, hx.2.2.1, ciphertexts, plain, Field.sent, newPlace, Field.entryOf, len, Form.len, Form.bytes, Parties.keyed, isNew, mul_comm]
  case upload mine rnd =>
    obtain ⟨-, phase, hx, hk, ht, hf⟩ := h
    simp only [phase, reshare.join.Join.set_keys, secret_deref, secret_new, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (ciphertexts_spec w hl party (a := commitments 1 .new .all :: commitments 3 .signers .signers :: En.fields .upload σ.signers.length)
      (by rw [hf]; simp [keyFields]) (by rw [ps]) here) ?_
    rintro y ⟨hy, ylen⟩
    refine spec_bind (set_keys_spec w hK hn party (sealed hx) (by simp [kind]) _ _ (by rw [deref_val, ← hk.2, ← hk.1]; simp) (y := y.deref) (by simp [ylen, (sealed hx).2.2.1])) ?_
    rintro ⟨r, x, c⟩ hr
    rw [deref_val, deref_val, hk.1, hctx, hy] at hr
    rcases Ends.cases hr with ⟨_, ch', e', e, hn', ek, par⟩ | ⟨a, e', e⟩ <;> dsimp only at e' <;> subst e' <;>
      simp only [asks, bind_tc_ok, e, ok_bind, err_bind, LawfulMonad.bind_assoc, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    have same' : ch'.parties = ch.parties ∧ ch'.place = ch.place ∧ ch'.party = ch.party := by rw [ek]; exact same
    refine spec_bind (tosses_keep w (tossed ht) hl (i := 0#usize) (src := .new) (dst := .all) (by simp [hf, keyFields])
      fun _ => .inr (by simp [commitments, plain])) fun t ht' => ?_
    refine spec_bind (opening (s' := { s with channel := c, phase := .Key, kem_seed := alloc.vec.Vec.new U8, encapsulated := x, fourth := t })
      ⟨rfl, par⟩ _ _) ?_
    rintro R ⟨hR, data⟩
    refine (spec_ok _).2 ⟨_, rfl, hn', same'.2.2, ⟨same'.1 ▸ hR, data, ?_⟩, keeps coins (.key l rnd) ⟨rfl, rfl, rfl, rfl, rfl⟩ same' hpts
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, by rw [ek]; exact e4, rfl,
        by unfold TossesIs at ht' ⊢; rw [same'.1]; exact ht', by simp [hf, keyFields], rfl⟩⟩
    refine sized ⟨same'.1, same'.2.1⟩ fun f hf => ?_
    replace hf : f ∈ _ :: En.fields .jointKey σ.signers.length ++ [dealt .new] := hf
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
    rcases hf with (e | hf) | e
    exacts [e ▸ .inr ⟨⟨_, rfl⟩, rfl⟩, .inl (engine _ _ hf), e ▸ .inl rfl]
  case key l₀ rnd =>
    obtain ⟨-, phase, ht, h0, hf⟩ := h
    simp only [phase, reshare.join.Join.take_dealt, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (count_fields hL) fun i hi => ?_
    have pos : l.fields.length = (En.fields .jointKey σ.signers.length).length + 2 := by simp [hf, keyFields]
    step as ⟨j, hj, _⟩
    refine spec_bind (add_dealt_spec w hn party hpts hl (s := .new) (by omega) (by
      rw [hf, show j.val = (En.fields .jointKey σ.signers.length).length + 1 by omega]; simp [keyFields]) newPlace) ?_
    rintro ⟨r, p⟩ hr
    rcases Ends.cases hr with ⟨_, z, e', e, hz⟩ | ⟨a, e', e⟩ <;> dsimp only at e' <;> subst e' <;>
      simp only [asks, bind_tc_ok, e, ok_bind, err_bind, LawfulMonad.bind_assoc, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    refine spec_bind (tosses_opening ht (i := 4#u8) (by simp)) fun y hy => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (opening ⟨rfl, rfl⟩ _ _) ?_
    rintro R ⟨hR, data⟩
    have ey : bytes y.val = rnd := hy
    refine (spec_ok _).2 ⟨_, rfl, hn, rfl, ⟨hR, data.trans (by rw [owned, vec1, ← ey]; rfl), ?_⟩, keeps coins (.products l₀) ⟨rfl, rfl, rfl, rfl, rfl⟩ same hz
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, ⟨_, tossed ht⟩, h0, rfl⟩⟩
    refine .cons (fun _ _ => ?_) (by simpa [keyFields] using sized ⟨rfl, rfl⟩ fun f hf => .inl (engine .multiply f hf))
    simp [tossing', plain, Field.entryOf, len, Form.len, Form.bytes, ht.2.2.2.1 rnd (by simp)]
  case products l₀ =>
    obtain ⟨-, phase, ⟨rs, ht⟩, h0, hf⟩ := h
    simp only [phase, reshare.join.Join.list_mod_p, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (tosses_open w hn (tossed ht) hl (f := tossing' 4 .new .all) (by simp [hf, keyFields]) trivial
      (fun _ => .inr (by simp [tossing', plain])) (fun f₀ e j hj => ?_) (i := 4#u8) (by simp)) fun r hr => ?_
    · obtain rfl : f₀ = _ := Option.some.inj (e.symm.trans h0)
      exact ⟨hj, ite_self _⟩
    rcases hr.cases with ⟨t, _, rfl, e, rfl⟩ | ⟨a, rfl, e⟩ <;> replace e : toss calls ch.sid l₀ 0 0 l 0 4 = _ := e <;>
      simp only [asks, bind_tc_ok, e, ok_bind, err_bind, LawfulMonad.bind_assoc, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    refine spec_bind (dealing_weights_spec w t) fun r hd => ?_
    rcases hd.cases with ⟨vs, g, rfl, e, hg, six⟩ | ⟨a, rfl, e⟩ <;> simp only [asks, bind_tc_ok, e, ok_bind, err_bind, LawfulMonad.bind_assoc, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    refine spec_bind (bind_vectors_spec w hn (by rw [deref_val]; exact hg) six) fun c hc' => ?_
    refine spec_bind (test_values_spec w hpts t) fun r hr => ?_
    rcases hr.cases with ⟨y, _, rfl, e, rfl, ylen⟩ | ⟨a, rfl, e⟩ <;> simp only [asks, bind_tc_ok, e, ok_bind, err_bind, LawfulMonad.bind_assoc, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    refine spec_bind (deal_test_spec w hn.fine .New (k := 0#usize) (by simp)) fun v hv => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (with_first_spec w v _) ?_
    rintro R ⟨h1, h2⟩
    have vlen : v.val.length = 3 := by simpa [dealFields] using congrArg List.length hv.eq
    refine (spec_ok _).2 ⟨_, rfl, hc', rfl, ⟨h1 ▸ hv, by rw [h2, vec2]; simp [withFirst, owned, vlen, dealFields], ?_⟩,
      keeps coins .dealTest ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hpts fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, rfl⟩⟩
    refine .cons (quiet ⟨rfl, rfl⟩ _ (.inl rfl)) (.cons (fun _ _ => ?_) (.cons (quiet ⟨rfl, rfl⟩ _ (.inl rfl)) .nil))
    simp [plain, Field.sent, show (ch.tossed calls g).parties = ch.parties from rfl, show (ch.tossed calls g).place = ch.place from rfl, newPlace, Field.entryOf, len, Form.len, Form.mod, bitsOf_P, ylen]
  case dealTest =>
    obtain ⟨-, phase, hf⟩ := h
    simp only [phase]
    refine spec_bind (com_numbers w hc).1 fun t ht => ?_
    refine spec_bind (test_degree_spec w (hf ▸ hl) (by rw [news, ht]; exact hc.2.2.2.1) (by rw [news]; exact hc.2.2.2.2.1)) fun r hr => ?_
    rw [ht] at hr
    rcases hr.cases with ⟨_, _, rfl, e, -⟩ | ⟨a, rfl, e⟩ <;> simp only [asks, bind_tc_ok, e, ok_bind, err_bind]
    swap; · exact (spec_ok _).2 rfl
    refine spec_bind (values_spec _) fun f hf' => ?_
    simp only [Std.lift, bind_tc_ok]
    exact follow ⟨rfl, rfl⟩ (one (one_field hf' (by simp))) (by simp [Field.values]) (keeps coins .program ⟨rfl, rfl, rfl, rfl, rfl⟩ same hpts
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, rfl⟩) fun R hR => (spec_ok _).2 ⟨_, rfl, hn, rfl, hR⟩
  case program =>
    obtain ⟨-, phase, hf⟩ := h
    simp only [phase, reshare.join.Join.final_check, placement.Placement.impl.layout, bind_tc_ok]
    rw [if_neg (by simp [prep.CHECK_ROUNDS]), LawfulMonad.bind_assoc]
    refine spec_bind (final_check_fields w hn.fine B m) fun v hv => ?_
    rw [m.1] at hv
    exact follow ⟨rfl, rfl⟩ hv (by simp [Prep.checkFields, tossing', plain]) (keeps coins (.final 0) ⟨rfl, rfl, rfl, rfl, rfl⟩ same hpts
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, e4, ⟨_, rfl, rfl⟩, by simp, rfl⟩)
      fun R hR => (spec_ok _).2 ⟨_, rfl, hn, rfl, hR⟩
  case final r =>
    obtain ⟨-, ⟨i, phase, rfl⟩, few, hf⟩ := h
    have := usize_big
    simp only [phase]
    step as ⟨j, hj⟩
    simp only [reshare.join.Join.final_check, placement.Placement.impl.layout, bind_tc_ok]
    have five : j = prep.CHECK_ROUNDS ↔ i.val = 4 := by rw [UScalar.eq_equiv, hj]; simp [prep.CHECK_ROUNDS]
    by_cases last : i.val = 4
    · rw [if_pos (five.2 last), if_pos last, LawfulMonad.bind_assoc]
      refine spec_bind (fixed_fields w hn.fine).1 fun f hf' => ?_
      simp only [Std.lift, bind_tc_ok]
      exact follow ⟨rfl, rfl⟩ (one hf') (by simp [toAll, plain]) (keeps coins .load ⟨rfl, rfl, rfl, rfl, rfl⟩ same hpts
        fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, rfl⟩) fun R hR => (spec_ok _).2 ⟨_, rfl, hn, rfl, hR⟩
    · rw [if_neg (mt five.1 last), if_neg last, LawfulMonad.bind_assoc]
      refine spec_bind (final_check_fields w hn.fine B m) fun v hv => ?_
      rw [m.1, hj] at hv
      refine follow ⟨rfl, rfl⟩ hv (fun f hf => ?_) (keeps coins (.final (i.val + 1)) ⟨rfl, rfl, rfl, rfl, rfl⟩ same hpts
        fun ⟨a, b, c, d, e, f, g, h, k, o⟩ => ⟨a, b, c, d, e, f, g, h, k, o, e4, ⟨_, rfl, hj⟩, by omega, rfl⟩)
        fun R hR => (spec_ok _).2 ⟨_, rfl, hn, rfl, hR⟩
      unfold Prep.checkFields at hf
      split at hf
      exacts [.inl (List.mem_singleton.1 hf ▸ rfl), .inl (engine _ _ hf), .inl (List.mem_singleton.1 hf ▸ rfl), .inl (engine _ _ hf),
        .inr (List.mem_singleton.1 hf ▸ ⟨⟨_, rfl⟩, rfl⟩)]
  case load =>
    obtain ⟨-, phase, hf⟩ := h
    simp only [phase]
    refine spec_bind (values hf (by norm_num)) ?_
    rintro v ⟨hv, vlen⟩
    refine spec_bind (fixed_fields w hn.fine).2.1 fun f hf' => ?_
    simp only [Std.lift, bind_tc_ok]
    exact follow (s' := { s with sums := v }) ⟨rfl, rfl⟩ (one hf') (by simp [toAll, plain]) (keeps coins (.seed _) ⟨rfl, rfl, rfl, rfl, rfl⟩ same hpts
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, sums_of hv vlen, rfl⟩)
      fun R hR => (spec_ok _).2 ⟨_, rfl, hn, rfl, hR⟩
  case seed u =>
    obtain ⟨-, phase, hu, hf⟩ := h
    simp only [phase, reshare.join.Join.take_seed, LawfulMonad.bind_assoc]
    refine spec_bind (values hf (by norm_num)) ?_
    rintro v ⟨hv, vlen⟩
    have sd : Below P v.deref.val (chunk 12 (l.values P 0) 0) := by
      have := first_of hv (n := 12) vlen.ge
      rwa [List.take_of_length_le vlen.le, ← deref_val] at this
    refine spec_bind (weighs _ _ _ sd) fun g hg' => ?_
    rw [hn.sid] at hg'
    refine spec_bind (bind_weights_spec w hn hg') fun c hc' => ?_
    rw [(title seedCheck).1, bind_tc_ok]
    refine spec_bind (check_fields w hn.fine (a := "seed-commit") rfl fun _ h => by cases h).1 fun f hf' => ?_
    simp only [Std.lift, bind_tc_ok]
    exact follow (s' := { s with channel := c, weights := g }) (ch' := ch.bind calls _) ⟨rfl, rfl⟩ (one hf') (by simp [echo]) (keeps coins (.seedCommit u _) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hpts
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, ⟨hu, hg'⟩, rfl⟩)
      fun R hR => (spec_ok _).2 ⟨_, rfl, hc', rfl, hR⟩
  case seedCommit u g =>
    obtain ⟨-, phase, late, hf⟩ := h
    simp only [phase, (title seedCheck).2, bind_tc_ok]
    refine spec_bind (check_fields w hn.fine (a := "seed-open") rfl fun _ h => by cases h).2 fun f hf' => ?_
    simp only [Std.lift, bind_tc_ok]
    exact follow ⟨rfl, rfl⟩ (one hf') (by simp [echo]) (keeps coins (.seedOpen u g) ⟨rfl, rfl, rfl, rfl, rfl⟩ same hpts
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, late, rfl⟩) fun R hR => (spec_ok _).2 ⟨_, rfl, hn, rfl, hR⟩
  case seedOpen u g =>
    obtain ⟨-, phase, late, hf⟩ := h
    simp only [phase]
    refine spec_bind (fixed_fields w hn.fine).2.2.2.1 fun v hv => ?_
    exact follow ⟨rfl, rfl⟩ hv (by simp [echo, toAll, plain]) (keeps coins (.sums u g) ⟨rfl, rfl, rfl, rfl, rfl⟩ same hpts
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, late, rfl⟩) fun R hR => (spec_ok _).2 ⟨_, rfl, hn, rfl, hR⟩
  case sums u g =>
    obtain ⟨-, phase, late, hf⟩ := h
    simp only [phase]
    refine spec_bind (values hf (by norm_num)) ?_
    rintro v ⟨hv, vlen⟩
    have xi : Below P v.val (chunk 21 (l.values P 0) 0) := by
      have := first_of hv (n := 21) vlen.ge
      rwa [List.take_of_length_le vlen.le] at this
    rw [(title sumsCheck).1, bind_tc_ok]
    refine spec_bind (check_fields w hn.fine (a := "convert-commit") rfl fun _ h => by cases h).1 fun f hf' => ?_
    simp only [Std.lift, bind_tc_ok]
    exact follow (s' := { s with tested := v }) ⟨rfl, rfl⟩ (one hf') (by simp [echo]) (keeps coins (.sumsCommit u g _) ⟨rfl, rfl, rfl, rfl, rfl⟩ same hpts
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, late, xi, rfl⟩)
      fun R hR => (spec_ok _).2 ⟨_, rfl, hn, rfl, hR⟩
  case sumsCommit u g Xi =>
    have := usize_big
    obtain ⟨-, phase, late, xi, hf⟩ := h
    simp only [phase, reshare.join.Join.list_mod_q, secret_deref, bind_tc_ok, LawfulMonad.bind_assoc, (title sumsCheck).2]
    refine spec_bind (converts.2.2.2.1 _ g _ (wideOf pts.2) late.2 (by rw [deref_val, wide_of]; exact hpts.2)) fun v hv => ?_
    refine spec_bind (write_values_q (v := List.ofFn (listing g (wideOf pts.2))) (by rw [deref_val]; exact .of hv) (by simp; omega)) fun y hy => ?_
    refine spec_bind (check_fields w hn.fine (a := "convert-open") rfl fun _ h => by cases h).2 fun f hf' => ?_
    refine spec_bind ((fixed_fields w hn.fine).2.2.2.2.1 .New) fun f' hf'' => ?_
    simp only [Std.lift, bind_tc_ok, channel.Round.new]
    refine (spec_ok _).2 ⟨_, rfl, hn, rfl, ⟨⟨?_, by simp [withFirst], ?_, ?_⟩, by rw [vec2]; simp [withFirst, owned, hy], ?_⟩,
      keeps coins (.sumsOpen u g Xi) ⟨rfl, rfl, rfl, rfl, rfl⟩ same hpts fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, late, xi, rfl⟩⟩
    · exact congrArg₂ (· ++ ·) hf'.eq hf''.eq
    · exact List.forall_mem_cons.2 ⟨hf'.fine _ (by simp), hf''.fine⟩
    · exact List.forall_mem_cons.2 ⟨hf'.digit _ (by simp), hf''.digit⟩
    · refine .cons (quiet ⟨rfl, rfl⟩ _ (.inl rfl)) (.cons (fun _ _ => ?_) .nil)
      simp [listedQ, plain, Field.sent, newPlace, Field.entryOf, len, Form.len, Form.mod, packMod, -List.ofFn_succ]
  case sumsOpen u g Xi =>
    obtain ⟨-, phase, late, xi, hf⟩ := h
    simp only [phase]
    refine spec_bind (com_numbers w hc).1 fun t ht => ?_
    refine spec_bind (test_mod_q_spec w (x := s.sums.deref) (y := s.tested.deref) (by rw [deref_val]; exact late.1) late.2
      (by rw [deref_val]; exact xi) hl (by simp [hf]) hc.2 (by rw [ps]) ht) fun r hr => ?_
    rcases hr.cases with ⟨_, _, rfl, e, -⟩ | ⟨a, rfl, e⟩ <;> simp only [asks, bind_tc_ok, e, ok_bind, err_bind]
    swap; · exact (spec_ok _).2 rfl
    refine spec_bind (fixed_fields w hn.fine).2.2.1 fun f hf' => ?_
    simp only [Std.lift, bind_tc_ok]
    exact follow ⟨rfl, rfl⟩ (one hf') (by simp [handed, echo]) (keeps coins (.handed u) ⟨rfl, rfl, rfl, rfl, rfl⟩ same hpts
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, late.1, rfl⟩) fun R hR => (spec_ok _).2 ⟨_, rfl, hn, rfl, hR⟩
  case stored z =>
    obtain ⟨-, phase, ⟨y, hy, hz⟩, hf⟩ := h
    simp only [phase]
    refine (spec_ok _).2 ⟨_, rfl, hn, rfl, ?_⟩
    rw [Left, if_pos party]
    show reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.party_result I s ⦃ _ ⦄
    simp only [reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.party_result, asks, show s.share = some y from hy, Std.lift, bind_tc_ok,
      Std.uncurry_apply_pair]
    exact (spec_ok _).2 hz
  case handed u =>
    have := usize_big
    obtain ⟨-, phase, hu, hf⟩ := h
    obtain ⟨len, whole, base', wide⟩ := sums_parts hu
    have hB : convert.BASE.val = 1280 := by simp [convert.BASE]
    have hP : share.SHARE_P.val = 5895 := by simp [share.SHARE_P]
    have two := (quorum_le ho.2 quorum).1
    have f0 : l.fields[(0#usize).val]? = some handed := by simp [hf]
    have fit := (hl.2.1.2 0 handed f0).1 fun _ => .inr (by simp [handed, echo])
    have entry (j : Usize) (hj : j.val < σ.signers.length) : channel.Landed.entry L 0#usize j ⦃ y => bytes y.val = l.entry 0 j ⦄ :=
      entry_spec w hL f0 trivial (hl.2.1.1 ▸ fit.1) (by simp [hl.2.1.1, handed, echo, Parties.places, n, hj])
    have first : (l.entry 0 0).length = 64 := by
      obtain ⟨k, ek⟩ : ∃ k, ch.parties.signers.length = k + 1 := ⟨ch.parties.signers.length - 1, by omega⟩
      have total := fit.1
      simp only [Landed.entry, show l.fields[0]? = _ from f0, hl.2.1.1, handed, echo, Field.common, Field.entryOf, ite_self, Parties.places, ek,
        List.range_succ_eq_map, List.flatMap_cons, List.map_cons, cut, List.idxOf_cons_self, List.getD_cons_zero, List.length_take] at total ⊢
      simp [Wire.len, Form.len, Form.bytes] at total ⊢; omega
    simp only [phase, reshare.join.Join.store, reshare.join.handed_seed, LawfulMonad.bind_assoc]
    refine spec_bind (Pₘ := fun k : Usize => k.val = σ.signers.length) ?_ fun k hk => ?_
    · obtain ⟨g, hg⟩ : ∃ g, L.fields.val = [g] := List.length_eq_one_iff.1 (by simpa [hf] using congrArg List.length hL.fields.eq)
      have : fieldOf g = handed := by simpa [hg, hf] using hL.fields.eq
      unfold channel.Landed.senders
      step as ⟨g', e'⟩
      refine spec_mono (size_spec ⟨hL.parties, hL.fine⟩ _) fun k hk => ?_
      rw [hk, show sideOf g'.from = (fieldOf g).src by simp [e', hg, fieldOf], this, hl.2.1.1]; simp [handed, echo, Parties.places, n]
    unfold reshare.join.handed_seed_loop
    refine spec_bind (index_loop _ (fun j (b : Bool) => b = true ↔ ∀ i < j, l.entry 0 i = l.entry 0 0)
      (fun b => b = true ↔ ∀ i < σ.signers.length, l.entry 0 i = l.entry 0 0) _ _ _ (by simp) (by simp) ?_ ?_) fun b hb => ?_
    · intro j it it' b lt e hb
      simp only [reshare.join.handed_seed_loop.body, e, bind_tc_ok]
      refine spec_bind (entry j (hk ▸ lt)) fun x hx => spec_bind (entry 0#usize (by simp; omega)) fun y hy => ?_
      refine spec_bind (same_spec x y) fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, hb, hc, Nat.forall_lt_succ_right, ← bytes_inj, hx, hy]; rfl
    · intro it it' b e hb
      simp only [reshare.join.handed_seed_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hk ▸ hb⟩
    rw [check_eq, bind_tc_ok, check]
    cases b
    · rw [if_neg fun h => Bool.false_ne_true (hb.2 h)]
      simp only [asks, if_false, bind_tc_ok, err_bind]
      exact (spec_ok _).2 rfl
    rw [if_pos (hb.1 rfl)]
    simp only [asks, if_true, bind_tc_ok, ok_bind, LawfulMonad.bind_assoc]
    refine spec_bind (entry 0#usize (by simp; omega)) fun y hy => ?_
    have ylen : y.val.length = 64 := by rw [← first, ← show _ = l.entry 0 0 from hy]; simp
    obtain ⟨d, ed, hd⟩ : ∃ d, moulin_core.hash.digest y = ok (some d) ∧ d.val = y.val := by
      refine ⟨Array.from y.val ylen, ?_, Array.from_val ..⟩
      rw [moulin_core.hash.digest, core.array.TryFromArrayCopySlice.try_from, dif_pos (show y.length = (64#usize).val from ylen), bind_tc_ok]
      rfl
    simp only [ed, asks, bind_tc_ok]
    refine spec_bind key_macs fun i hi => ?_
    step as ⟨a, ha, _⟩
    step as ⟨a1, ha1, _⟩
    refine spec_bind (converts.2.2.1 a a1 u.D u.a u.db (by rw [ha, hi]; exact wide) (by rw [ha1, hB]; exact base')).1 fun dq hdq => ?_
    refine spec_bind (com_numbers w hc).2.2.2.2.1 fun nm hname => ?_
    rw [key_clone, bind_tc_ok, (com_numbers w hc).2.2.2.2.2.2, bind_tc_ok]
    have at' : σ.signers.length ≤ ch.place ∧ ch.place < σ.signers.length + new.N := by
      simpa [Parties.places, ps, List.mem_range'_1] using newPlace
    have few := hc.2.2.2.2.1
    refine spec_bind (Pₘ := fun x : U8 => x.val = ch.parties.index ch.place) ?_ fun x hx => ?_
    · unfold channel.Channel.index parties.Parties.index
      refine spec_bind (is_new_spec ⟨hn.parties, hn.fine⟩ _) fun b hb => ?_
      rw [if_pos (hb.2 (hn.place ▸ isNew))]
      have := hn.place; have := m.1
      step as ⟨i1, h1, _⟩
      step as ⟨i2, h2⟩
      rw [Parties.index, if_pos isNew, n, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega)]; omega
    have plen := hpts.1.length; have qlen := hpts.2.length
    simp only [secret_deref, bind_tc_ok]
    step as ⟨p, hp, _⟩
    step as ⟨p1, hp1, _⟩
    have points : Below P p.val (authValues (authOf (List.ofFn pts.1))) := by
      rw [auth_of, hp, hP]; exact first_of (.of hpts.1) (by omega)
    refine spec_bind (sharings.1.1 _ _ p1 _ _ (show Below P (p.val.take 5895) _ by rwa [List.take_of_length_le points.length.le])
      (by rw [hp1, hP]; exact whole)) fun sp hsp => ?_
    rw [show share.SHARE_Q = ok 1280#usize by simp [share.SHARE_Q, len_1280], bind_tc_ok]
    step as ⟨v, hv, _⟩
    have pq : Below q (v.val.take (5 * 256)) (wideOf pts.2).1 := Upto.below ⟨by simp [hv, List.slice]; omega, fun j _ => by
      have := j.isLt
      have e := hpts.2.upto.2 ⟨j, by omega⟩ (by simp; omega)
      rw [getElem!_pos _ _ (by simp [hv, List.slice]; omega)]
      rw [getElem!_pos _ _ (by simp; omega)] at e
      simp only [hv, List.slice, List.getElem_take, List.getElem_drop, zero_add]
      exact e⟩
    refine spec_bind (sharings.2.1 _ _ dq.deref _ _ pq (by rw [deref_val]; exact hdq)) fun sq hsq => ?_
    refine spec_bind (stored_keys_spec w hn party .New newPlace) ?_
    rintro ks ⟨hks, klen⟩
    have made : ShareIs ⟨⟨nm, s.channel.digest, s.public.key, d⟩, s.new, x, sp, sq, ks⟩
        ⟨{ G with committee := new.hash calls, title := ch.dg, seed := l.entry 0 0 }, new, ch.parties.index ch.place,
          authOf (List.ofFn pts.1) + u.D, (wideOf pts.2).1 + modq (dqOf u.D u.a), storedKeys calls ch .new⟩ := by
      refine ⟨⟨hname, hn.dg, hd ▸ hy, hg.2.2.2⟩, hc, hx, authValues_add _ _ ▸ hsp, hsq, hks, ⟨?_, ?_, first⟩, hc.2, rfl, ?_, ?_, ?_⟩
      · rw [← hname]; simp
      · rw [← hn.dg]; simp
      · simp [Parties.index, isNew]
      · simp only [Parties.index, if_pos isNew, n]; omega
      · rw [← show _ = storedKeys calls ch .new from hks, ← news]; exact (List.length_map _).trans klen
    refine spec_bind (share_write w made) fun z hz => spec_bind ((fixed_fields w hn.fine).2.2.2.2.2 .New) fun v hv => ?_
    refine spec_bind (silent ⟨rfl, rfl⟩ hv (by simp [stored, echo])) fun R hR => (spec_ok _).2 ⟨_, rfl, hn, rfl, hz, hR,
      keeps coins (.stored _) ⟨rfl, rfl, rfl, rfl, rfl⟩ same hpts fun ⟨a, b, c, d, e, f, g, h, i, j⟩ =>
        ⟨a, b, c, d, e, f, g, h, i, j, e4, rfl, ⟨_, rfl, made⟩, rfl⟩⟩
theorem join_rounds (B : Box I pl.layout En σ) {K} (hK : Encapsulates K) :
    PartyMeets (·.channel) (JoinIs En σ pl) (joinCode I) calls (joining calls K En) () ShareIs := (join_meets w B hK).party w answers
include ho hc hg in
theorem join_start (B : Box I pl.layout En σ) {K} (hK : Encapsulates K) (hp : placement.Placement.reshare = ok pl) {id d} (hd : IdentityIs id d) (y : Slice U8) (fresh)
    (seat : ∀ j, admitMove calls old G C (bytes y.val) = .ok j → σ.signers = j.signers) :
    reshare.join.Join.party I id o g c y fresh ⦃ x => Ends (fun x z => PartyIs (·.channel) (JoinIs En σ pl) x.1 (some z.1) ∧
      bytes x.2.val = z.2) x (joinParty calls d old G C (bytes y.val) (bytes fresh.val)) ⦄ := by
  have := usize_big
  unfold reshare.join.Join.party
  refine erased ?_ _
  unfold reshare.join.Join.start joinParty
  refine spec_bind (admit_move w ho hc hg y) fun r hr => ?_
  rcases hr.cases with ⟨t, _, rfl, e, rfl, kind, quorum, dm⟩ | ⟨a, rfl, e⟩ <;> simp only [asks, bind_tc_ok, e, ok_bind, err_bind, secret_deref, secret_new]
  swap; · exact (spec_ok _).2 rfl
  have same := seat _ e
  have len : (jobOf t).signers.length = t.signers.val.length := by simp [jobOf, nats]
  have few := quorum_le ho.2 quorum
  have big := hc.2.2.2.2.1
  refine spec_bind (coins_new _ _) fun co hco => spec_bind (com_place w hc hd) fun r hr => ?_
  rw [deref_val, hd.2.1] at hco
  rcases hr.cases with ⟨i, _, rfl, e, rfl, lt⟩ | ⟨a, rfl, e⟩ <;> simp only [asks, bind_tc_ok, e, ok_bind, err_bind]
  swap; · exact (spec_ok _).2 rfl
  step as ⟨place, hplace⟩
  refine spec_bind (task_hash w (by omega) dm) fun th hth => spec_bind (com_numbers w hc).2.1 fun n hn => ?_
  step as ⟨k, hk⟩
  have key : channel.PAIR_KEY.val = 32 := by simp [channel.PAIR_KEY]
  replace hk : k.val = t.signers.val.length + C.N := by simpa [hn] using hk
  replace hplace : place.val = t.signers.val.length + i.val := by simpa using hplace
  step as ⟨k', hk'⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ k' rfl) fun z hz => ?_
  have fine : ((jobOf t).channel C.N place.val noKey true (some G.seed)).parties.Fine := by
    simp [Parties.Fine, Job.channel, len, jobOf, kind, nats]; omega
  refine spec_bind (nonces_spec w fine .All) fun v hv => spec_bind (nonce_spec hco (by simp [Coins.st]) (by omega)) ?_
  rintro u ⟨hu, ulen⟩
  simp only [Std.lift, bind_tc_ok, channel.Round.new]
  refine spec_bind (com_numbers w hc).2.1 fun n' hn' => ?_
  refine spec_bind (channel_party w (by omega) dm (by omega) (m := n') (j := place) ⟨by omega, fun h => absurd kind h⟩ (by omega) (k := z) (key := noKey)
    ⟨by rw [hz.1, List.length_replicate, hk', key, hk, hn'], fun j hj => ?_⟩ _ nofun) fun ch' hch => ?_
  · rw [hz.1, bytes, List.map_replicate, List.drop_replicate, List.take_replicate, min_eq_left (by rw [hk', key, hk, ← hn']; omega)]; rfl
  rw [(com_numbers w ho).2.2.2.2.2.2, bind_tc_ok, (com_numbers w hc).2.2.2.2.2.2, bind_tc_ok, (group_facts w hg).1, bind_tc_ok, hp, bind_tc_ok]
  refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun kem hkem => ?_
  simp only [deal.Encapsulated.none, toss.Tosses.new, secret_new, bind_tc_ok]
  refine spec_bind (points_zero w) fun p hp' => ?_
  rw [hn', Option.map_some, hg.2.2.1] at hch
  rw [← partsOf_eq t dm, hu, ok_bind, partsOf_eq t dm, len, ← hplace, begin]
  refine (join_meets w B hK).begin w answers hch rfl ⟨hv, rfl, .cons (fun _ _ => ?_) .nil⟩
    ⟨rfl, by simp [Job.channel, same, jobOf, kind], by simp [Job.channel, Parties.IsNew, len, hplace], same ▸ quorum, ho, hc, hg, hth, rfl, hp',
      rfl, hco, by simp [Coins.st], ⟨by rw [hkem, deref_val]; exact hd.1.1, hd.1.2⟩, ⟨rfl, rfl, rfl, by simp, by simp⟩, rfl⟩
  simp [plain, Field.sent, Field.entryOf, Wire.len, Form.len, Form.bytes, ulen, Job.channel, Parties.places, len, hplace, lt]
end Refine.MoulinUnaided.Wire
