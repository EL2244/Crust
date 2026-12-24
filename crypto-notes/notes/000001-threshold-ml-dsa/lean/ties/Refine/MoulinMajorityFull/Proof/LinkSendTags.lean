import Refine.MoulinMajorityFull.Proof.LinkSendWait
open Common _root_.Rust MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def tagFrom (H : Here G) (w : String) (j : Party G) (e : Bytes) : Bytes :=
  (X.prfOf (H.keys j) "echo" (H.l.tagged w j H.l.party e)).read 0 32

variable {x : link.Link} {H : Here G} {s : Stage}

theorem link.Link.tags_in_loop_spec (f : LinkFits H.l.task) (hx : LinkIs x H s) (hb : ¬ H.bare) (hn : H.l.n ≠ 0)
    (ld : Received) (i : Usize) (nm : wire.Name) (senders : Slice Usize) (echo : Bool) (E T : ℕ → Slice U8)
    (fl : wire.Field) (hfl : ld.field i = ok fl) (hm : bytes fl.named.val = H.l.picks) (hml : H.l.picks.length ≤ 8192)
    (hs : ∀ k < senders.val.length, senders.val[k]!.val < (allParties H.l.task).length ∧ senders.val[k]!.val ≠ x.place.val ∧
      (H.keys (placeParty H.l.task senders.val[k]!.val H.l.party)).length = 64)
    (hE : ∀ k : Usize, k.val < senders.val.length →
      (if echo then ld.entry i senders.val[k.val]! else ld.direct i k) = ok (E k.val))
    (hT : ∀ k : Usize, k.val < senders.val.length → ld.tag i k = ok (T k.val))
    (tested : alloc.vec.Vec Bool) (k : Usize) (hk : k.val ≤ senders.val.length)
    (ht : tested.val = (List.range k.val).map fun k =>
      decide (tagFrom H (nameOf nm) (placeParty H.l.task senders.val[k]!.val H.l.party) (bytes (E k).val) = bytes (T k).val)) :
    x.tags_in_loop ld i nm senders echo tested k ⦃ r => r.val = (List.range senders.val.length).map fun k =>
      decide (tagFrom H (nameOf nm) (placeParty H.l.task senders.val[k]!.val H.l.party) (bytes (E k).val) = bytes (T k).val) ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  unfold link.Link.tags_in_loop
  refine loop.spec_decr_nat (fun y => senders.val.length - y.2.val)
    (fun y => y.2.val ≤ senders.val.length ∧ y.1.val = (List.range y.2.val).map fun k =>
      decide (tagFrom H (nameOf nm) (placeParty H.l.task senders.val[k]!.val H.l.party) (bytes (E k).val) = bytes (T k).val))
    _ _ _ ?_ ⟨hk, ht⟩
  rintro ⟨t', k'⟩ ⟨a1, a2⟩
  unfold link.Link.tags_in_loop.body
  dsimp only at *
  split
  · rename_i hlt
    have hk' : k'.val < senders.val.length := by scalar_tac
    obtain ⟨h1, h2, h3⟩ := hs k'.val hk'
    have hidx : senders.index_usize k' = ok senders.val[k'.val]! := by
      obtain ⟨v, hv, e⟩ := spec_imp_exists (Slice.index_usize_spec senders k' (by scalar_tac))
      rw [hv, e, getElem!_pos senders.val k'.val hk']
    simp only [hidx, bind_tc_ok]
    rw [hE k' hk', bind_tc_ok, hfl, bind_tc_ok]
    obtain ⟨a, ha, hav⟩ := spec_imp_exists (link.Link.tag_spec f hx hb hn nm (alloc.vec.Vec.deref fl.named)
      (by simpa [alloc.vec.Vec.deref] using hm) hml senders.val[k'.val]! x.place (E k'.val)
      h1 hpl h2 (by rw [if_neg h2]; exact h3))
    rw [ha, bind_tc_ok, hT k' hk']
    step*
    · rw [a2]; simp; scalar_tac
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [tested1_post, a2, k1_post]
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    congr 2
    rw [one_post]
    simp only [Array.to_slice, if_neg h2, placeParty_eq _ hpl, hseat] at *
    rw [s1_post]
    refine decide_eq_decide.mpr ?_
    rw [← bytes_inj, Slice.from_val, hav]
    rfl
  · simp only [spec_ok]
    have : k'.val = senders.val.length := by scalar_tac
    rw [← this]; exact a2

omit X in
theorem link.Link.test_tags_loop0_spec (tested : alloc.vec.Vec Bool) (all : Bool) (k : Usize) (hk : k.val ≤ tested.val.length)
    (ha : all = (tested.val.take k.val).all id) :
    link.Link.test_tags_loop0 tested all k ⦃ r => r = tested.val.all id ⦄ := by
  unfold link.Link.test_tags_loop0
  refine loop.spec_decr_nat (fun y => tested.val.length - y.2.val)
    (fun y => y.2.val ≤ tested.val.length ∧ y.1 = (tested.val.take y.2.val).all id) _ _ _ ?_ ⟨hk, ha⟩
  rintro ⟨a', k'⟩ ⟨a1, a2⟩
  unfold link.Link.test_tags_loop0.body
  dsimp only at *
  split
  · step*
    have hk' : k'.val < tested.val.length := by scalar_tac
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [k1_post, List.take_add_one, List.all_append, ← a2, b_post]
    simp [List.getElem?_eq_getElem hk']
  · simp only [spec_ok]
    have : k'.val = tested.val.length := by scalar_tac
    rw [a2, this, List.take_length]

omit X in
theorem takeWhile_length_of (l : List Bool) (k : ℕ) (hk : k ≤ l.length) (ht : ∀ j < k, l[j]! = true)
    (he : k = l.length ∨ l[k]! = false) : (l.takeWhile id).length = k := by
  induction l generalizing k with
  | nil => simp at hk; simp [hk]
  | cons a l ih =>
    cases k with
    | zero =>
      rcases he with he | he
      · simp at he
      · simp at he; simp [he]
    | succ k =>
      have ha : a = true := by simpa using ht 0 (by omega)
      simp only [List.takeWhile_cons, ha, id, if_true, List.length_cons]
      congr 1
      exact ih k (by simpa using hk) (fun j hj => by simpa using ht (j + 1) (by omega))
        (he.elim (fun e => Or.inl (by simpa using e)) (fun e => Or.inr (by simpa using e)))

omit X in
theorem takeWhile_lt_of_all_false (l : List Bool) (h : l.all id = false) : (l.takeWhile id).length < l.length := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases a
    · simp
    · simp only [List.all_cons, id, Bool.true_and] at h
      simp only [List.takeWhile_cons, id, if_true, List.length_cons]
      have := ih h; omega

omit X in
theorem link.Link.test_tags_loop1_spec (tested : alloc.vec.Vec Bool) (k : Usize) (hk : k.val ≤ tested.val.length)
    (ha : ∀ j < k.val, tested.val[j]! = true) :
    link.Link.test_tags_loop1 tested k ⦃ r => r.val = (tested.val.takeWhile id).length ⦄ := by
  unfold link.Link.test_tags_loop1
  refine loop.spec_decr_nat (fun y => tested.val.length - y.val)
    (fun y => y.val ≤ tested.val.length ∧ ∀ j < y.val, tested.val[j]! = true) _ _ _ ?_ ⟨hk, ha⟩
  intro k' ⟨a1, a2⟩
  unfold link.Link.test_tags_loop1.body
  dsimp only
  split
  · step*
    all_goals have hk' : k'.val < tested.val.length := by scalar_tac
    · refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (k1_post ▸ hj) with hj | hj
      · exact a2 j hj
      · subst hj
        have hb := ‹b = true›
        rw [b_post] at hb; simpa [getElem!_pos tested.val k'.val hk'] using hb
    · have hb : ¬ b = true := by assumption
      rw [b_post] at hb
      exact (takeWhile_length_of _ _ a1 a2 (Or.inr (by simpa [getElem!_pos tested.val k'.val hk'] using hb))).symm
  · simp only [spec_ok]
    exact (takeWhile_length_of _ _ a1 a2 (Or.inl (by scalar_tac))).symm

def tagOks (H : Here G) (nm : wire.Name) (sv : List Usize) (E T : ℕ → Slice U8) : List Bool :=
  (List.range sv.length).map fun k =>
    decide (tagFrom H (nameOf nm) (placeParty H.l.task sv[k]!.val H.l.party) (bytes (E k).val) = bytes (T k).val)

theorem link.Link.tags_in_spec (f : LinkFits H.l.task) (hx : LinkIs x H s) (hb : ¬ H.bare) (hn : H.l.n ≠ 0)
    (ld : Received) (i : Usize) (fl : wire.Field) (hfl : ld.field i = ok fl) (nm : wire.Name)
    (hm : bytes fl.named.val = H.l.picks) (hml : H.l.picks.length ≤ 8192) (senders : Slice Usize) (E T : ℕ → Slice U8)
    (hs : ∀ k < senders.val.length, senders.val[k]!.val < (allParties H.l.task).length ∧ senders.val[k]!.val ≠ x.place.val ∧
      (H.keys (placeParty H.l.task senders.val[k]!.val H.l.party)).length = 64)
    (hE : ∀ k : Usize, k.val < senders.val.length →
      (if (routeOf fl matches .Echo _) then ld.entry i senders.val[k.val]! else ld.direct i k) = ok (E k.val))
    (hT : ∀ k : Usize, k.val < senders.val.length → ld.tag i k = ok (T k.val)) :
    x.tags_in ld i nm senders ⦃ r => r.val = tagOks H nm senders.val E T ⦄ := by
  unfold link.Link.tags_in
  simp only [hfl, bind_tc_ok]
  obtain ⟨rt, hrt, rfl⟩ := spec_imp_exists (field_route_spec fl)
  rw [hrt, bind_tc_ok]
  obtain ⟨e, he, rfl⟩ := spec_imp_exists (link.is_echo_spec (routeOf fl))
  rw [he, bind_tc_ok]
  exact link.Link.tags_in_loop_spec f hx hb hn ld i nm senders _ E T fl hfl hm hml hs hE hT _ 0#usize
    (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])

theorem link.Link.test_tags_spec (f : LinkFits H.l.task) (hx : LinkIs x H s) (hb : ¬ H.bare) (hn : H.l.n ≠ 0)
    (ld : Received) (i : Usize) (fl : wire.Field) (hfl : ld.field i = ok fl)
    (hm : bytes fl.named.val = H.l.picks) (hml : H.l.picks.length ≤ 8192) (rg : core.ops.range.Range Usize) (hrg : x.quorum.val.places fl.from = ok rg)
    (sv : alloc.vec.Vec Usize) (hsv : link.others rg x.place = ok sv) (E T : ℕ → Slice U8) (P : ℕ → U8)
    (hs : ∀ k < sv.val.length, sv.val[k]!.val < (allParties H.l.task).length ∧ sv.val[k]!.val ≠ x.place.val ∧
      (H.keys (placeParty H.l.task sv.val[k]!.val H.l.party)).length = 64)
    (hE : ∀ k : Usize, k.val < sv.val.length →
      (if (routeOf fl matches .Echo _) then ld.entry i sv.val[k.val]! else ld.direct i k) = ok (E k.val))
    (hT : ∀ k : Usize, k.val < sv.val.length → ld.tag i k = ok (T k.val))
    (hP : ∀ k < sv.val.length, x.quorum.val.point sv.val[k]! = ok (P k)) :
    x.test_tags ld i ⦃ y =>
      (∀ nm, tagNameOf (routeOf fl) = some nm → inTarget H.l.task fl.to x.place.val → (tagOks H nm sv.val E T).all id = false →
        y.1 = .Err (.Failed .EchoTag) ∧ y.2 = (if x.quorum.val.kind = .Batch ∨ x.quorum.val.kind = .Packed then
          ({ x with line := (Line.leave x.line (some [Rust.byte (P ((tagOks H nm sv.val E T).takeWhile id).length)]) :
            link.line.Line) } : link.Link) else x)) ∧
      ((∀ nm, tagNameOf (routeOf fl) = some nm → inTarget H.l.task fl.to x.place.val → (tagOks H nm sv.val E T).all id = true) →
        y = (.Ok (), x)) ⦄ := by
  have hc := hx.group
  unfold link.Link.test_tags
  simp only [hfl, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  obtain ⟨rt, hrt, rfl⟩ := spec_imp_exists (field_route_spec fl)
  rw [hrt, bind_tc_ok]
  obtain ⟨o, ho, rfl⟩ := spec_imp_exists (link.tag_name_spec (routeOf fl))
  rw [ho, bind_tc_ok]
  rcases hnm : tagNameOf (routeOf fl) with _ | nm
  · simp [spec_ok]
  · obtain ⟨g, hg, rfl⟩ := spec_imp_exists (field_takes_spec (c := fl) hc f.small x.place)
    rw [Loops.takersOf_other fun e => by rw [e] at hnm; cases hnm] at hg
    replace hg : fl.takes x.quorum.val x.place = ok (decide (inTarget H.l.task fl.to x.place.val)) := by rw [hg]; congr
    simp only [hg, bind_tc_ok]
    by_cases hin : inTarget H.l.task fl.to x.place.val
    · simp only [decide_eq_true hin, if_true, hrg, hsv, bind_tc_ok]
      obtain ⟨td, htd, htv⟩ := spec_imp_exists (link.Link.tags_in_spec f hx hb hn ld i fl hfl nm hm hml (alloc.vec.Vec.deref sv) E T
        (by simpa only [Code.deref_val] using hs) (by simpa only [Code.deref_val] using hE) (by simpa only [Code.deref_val] using hT))
      rw [htd, bind_tc_ok]
      obtain ⟨al, hal, hal'⟩ := spec_imp_exists (link.Link.test_tags_loop0_spec td true 0#usize (by simp) (by simp))
      rw [hal, bind_tc_ok]
      simp only [holds, bind_tc_ok]
      by_cases hall : td.val.all id = true
      · rw [hal', hall]
        simp only [if_true, spec_ok]
        rw [Code.deref_val] at htv
        refine ⟨fun nm' h _ hf => ?_, by simp⟩
        cases h; rw [← htv, hall] at hf; simp at hf
      · have hf : td.val.all id = false := by simpa using hall
        rw [hal', hf]
        simp only [Bool.false_eq_true, if_false]
        rw [Code.deref_val] at htv
        have hkind : task.Kind.is_batch x.quorum.val.kind = ok (decide (x.quorum.val.kind = .Batch ∨ x.quorum.val.kind = .Packed)) := by
          cases x.quorum.val.kind <;> simp [task.Kind.is_batch]
        rw [hkind, bind_tc_ok]
        have hres : ∀ nm', some nm = some nm' → (tagOks H nm' sv.val E T).all id = false := by
          intro nm' h; cases h; rw [← htv]; exact hf
        by_cases hbat : x.quorum.val.kind = .Batch ∨ x.quorum.val.kind = .Packed
        · simp only [decide_eq_true hbat, if_true]
          obtain ⟨k, hk, hkv⟩ := spec_imp_exists (link.Link.test_tags_loop1_spec td 0#usize (by simp) (by simp))
          rw [hk, bind_tc_ok]
          have hlt : k.val < td.val.length := hkv ▸ takeWhile_lt_of_all_false _ hf
          have hsvl : td.val.length = sv.val.length := by rw [htv]; simp [tagOks]
          have hklt : k < td.len := by scalar_tac
          simp only [hklt, if_true]
          have hks : k.val < sv.val.length := hsvl ▸ hlt
          step as ⟨i2, hi2⟩
          have hi2' : i2 = sv.val[k.val]! := by rw [hi2]; exact (getElem!_pos sv.val k.val hks).symm
          rw [hi2', hP k.val hks, bind_tc_ok]
          simp only [alloc.vec.FromVecArray.from, link.line.Line.leave, link.line.sent, bind_tc_ok]
          erw [bind_tc_ok]
          refine (spec_ok _).2 ⟨fun nm' h _ _ => ?_, fun hall' => ?_⟩
          · cases h
            refine ⟨rfl, ?_⟩
            rw [if_pos hbat]
            have hk2 : k.val = (List.takeWhile id (tagOks H nm sv.val E T)).length := by rw [← htv]; exact hkv
            rw [← hk2]
            rfl
          · have := hall' nm rfl hin; rw [← htv] at this; rw [this] at hf; simp at hf
        · simp only [decide_eq_false hbat, Bool.false_eq_true, if_false, if_neg hbat]
          refine ⟨fun nm' h _ _ => ⟨rfl, rfl⟩, fun hall' => ?_⟩
          have := hall' nm rfl hin; rw [← htv] at this; rw [this] at hf; simp at hf
    · simp only [decide_eq_false hin, Bool.false_eq_true, if_false, spec_ok]
      simp [hin]
end Refine.MoulinMajorityFull
