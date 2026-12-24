import Refine.MoulinHelped.Proof.Coordinator.ReplayShow
import Refine.MoulinHelped.Proof.Coordinator.Take
import Refine.MoulinHelped.Proof.Prepare.Follows
import Refine.MoulinHelped.Proof.Rounding.Dither
open Common MoulinHelped MoulinHelped.ByteBlame
/-! # The tests on disclosures -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {i j : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {l : Link G} {w : Words G}
  {s : coordinator.Preparing prepare.Either} {ms : Messages} {p : Usize}

theorem vec_eq (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (bytes a.val = bytes b.val)) :=
  Eq.trans (by simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv])
    ((Code.slice_eq a.deref b.deref).trans (by rw [Audit.deref_val, Audit.deref_val]))
theorem commitment_val : channel.COMMITMENT.val = 192 := by unfold channel.COMMITMENT; rfl
/-- The row at the place of party j. -/
theorem row_at {α β : Type} {v : alloc.vec.Vec α} {f : α → β} {g : Party G → β} (e : v.val.map f = l.task.partyList.map g) (hj : j ∈ l.task.partyList)
    (hp : p.val = placeOf l.task j) : v.index_usize p ⦃ r => f r = g j ⦄ := by
  have ix : p.val = l.task.partyList.idxOf j := by rw [hp, placeOf, partyList, List.idxOf_append_of_mem hj]
  have lt := List.idxOf_lt_length_of_mem hj
  have len : v.val.length = l.task.partyList.length := by simpa using congrArg List.length e
  step as ⟨r, er⟩
  have := congrArg (·[p.val]?) e
  simpa [er, ix, lt, len ▸ lt] using this
theorem row_spec {α β : Type} {v : alloc.vec.Vec α} {f : α → β} {g : Party G → β} (e : v.val.map f = l.task.partyList.map g) (hj : j ∈ l.task.partyList)
    (hp : p.val = placeOf l.task j) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v p ⦃ r => f r = g j ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]; exact row_at e hj hp
theorem olds_at (hp : p.val < l.task.partyList.length) : l.task.partyList[p.val] ∈ l.task.partyList ∧ p.val = placeOf l.task l.task.partyList[p.val] :=
  ⟨List.getElem_mem _, by rw [placeOf, partyList, List.idxOf_append_of_mem (List.getElem_mem _), good_olds.1.idxOf_getElem]⟩
theorem olds_party (hj : j ∈ l.task.partyList) : j ∈ partyList l.task := List.mem_append_left _ hj
theorem cands_le (s : Sound l.task) : many l j ≤ 64 ∧ (l.task.partners j).length ≤ 256 := by
  have := s.attempts_le; have := s.audits_le; have := s.size_le
  exact ⟨by unfold many Task.candidates; split <;> omega, ((s.partners_nodup (i := j)).1.length_le_of_subset partners_sub).trans ‹_›⟩
variable (ht : BatchTaskIs s.task l.task parts)
include ht
theorem batch_of : Road.Batch l.task := by obtain ⟨_, _, _, e⟩ := ht.batch; exact ⟨ht.group.sound.task, by rw [e]⟩
theorem seed_bytes_spec (hj : j ∈ l.task.partyList) (hp : p.val = placeOf l.task j) :
    identify.Preparing.seed_bytes (either X) s p ⦃ r => r.val = 64 * many l j ⦄ := by
  unfold identify.Preparing.seed_bytes rounding.candidates many
  have a := ht.attempts; have b := ht.audits; have c := ht.group.sound.attempts_le; have d := ht.group.sound.audits_le; have k := Audit.key_val
  refine spec_bind (ht.group.rounders_spec (batch_new (batch_of ht))) fun v hv => spec_bind (has_spec _ p) fun r hr => ?_
  rw [Audit.deref_val, hv, hp, placeOf_mem (olds_party hj), mem_sort] at hr
  split
  · step as ⟨n, en⟩
    step as ⟨m, em⟩
    rw [if_pos (hr.1 ‹_›), em, en, k, a, b]; rfl
  · exact (spec_ok _).2 (by rw [if_neg (mt hr.2 ‹_›)]; rfl)
/-- The key that party j disclosed for its partner a. -/
theorem key_spec (hj : j ∈ l.task.partyList) (hp : p.val = placeOf l.task j) {a : Party G} (ha : a ∈ l.task.partners j) {q : Usize} (hq : q.val = placeOf l.task a)
    {d : Slice U8} (hd : bytes d.val = (w j).getD []) (sz : Sized' l w j) :
    identify.Preparing.key (either X) s d p q ⦃ r => bytes r.val = keyOf l w j a ⦄ := by
  unfold identify.Preparing.key
  have S := ht.group.sound; have k := Audit.key_val; obtain ⟨c1, c2⟩ := cands_le (j := j) S
  have lt := List.idxOf_lt_length_of_mem ha
  have ld : d.val.length = 64 * (many l j + (l.task.partners j).length) := by rw [← bytes_length, hd]; exact sz
  refine spec_bind (seed_bytes_spec ht hj hp) fun n en => spec_bind (ht.group.partners_spec (olds_party hj) hp) fun v hv =>
    spec_bind (position_spec _ q (by rw [Audit.deref_val, hv]; exact placesOf_nodup partners_sub S.partners_nodup.1)) fun x ex => ?_
  rw [Audit.deref_val, hv, hq, idxOf_places (partners_sub ha)] at ex
  step as ⟨y, ey⟩
  step as ⟨b, eb⟩
  step as ⟨e, ee⟩
  step as ⟨r, er, _⟩
  rw [keyOf_eq ha, ← hd, er, List.slice, bytes_take, bytes_drop, blockAt, ee, eb, ey, en, k, ex, Nat.mul_add, Nat.add_sub_cancel_left]
variable (c : Told X key z l.task i parts h) (L : Logged X key z l.task parts s h) (two : 2 ≤ h.length)
include c L two
theorem seeds_hold_spec (hj : j ∈ l.task.partyList) (hp : p.val = placeOf l.task j) {d : Slice U8} (hd : bytes d.val = (seedsOf l w j).flatten)
    (sz : Sized' l w j) : identify.Preparing.seeds_hold (X := X.ext) (either X) s p d ⦃ b =>
      b = true ↔ ∀ y ∈ (seedsOf l w j).zipIdx, seedCom X l.task h j y.2 y.1 = (h.octets 0 j).getD y.2 [] ⦄ := by
  unfold identify.Preparing.seeds_hold identify.Preparing.seeds_hold_loop
  have S := ht.group.sound; have k := Audit.key_val; have k' := commitment_val; obtain ⟨c1, -⟩ := cands_le (j := j) S
  obtain ⟨n0, n1, -, n2⟩ := c.columns two
  obtain ⟨-, ⟨o1, o2⟩, -⟩ := n2 j hj
  obtain ⟨-, s1, s2, -⟩ := sz.split S
  have ld : d.val.length = 64 * many l j := by
    rw [← bytes_length, hd, List.length_flatten, List.map_congr_left s2]; simp [s1, Nat.mul_comm]
  refine spec_bind (ht.group.number_spec (olds_party hj) hp) fun no hno => ?_
  step as ⟨n, en⟩
  have en : n.val = many l j := by rw [en, k]; simp only [Slice.len_val, Slice.length, ld]; omega
  refine index_loop _ (fun q (b : Bool) => b = true ↔ ∀ a < q, seedCom X l.task h j a ((seedsOf l w j).getD a []) = (h.octets 0 j).getD a [])
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro q it it' b hq e J
    simp only [identify.Preparing.seeds_hold_loop.body, e, bind_tc_ok]
    refine spec_bind (row_spec (L.seeds.trans n1) hj hp) fun v hv => ?_
    have lv : v.val.length = 192 * many l j := by
      rw [← bytes_length, hv, List.length_flatten, List.map_congr_left o2]; simp [o1, Nat.mul_comm]
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    rw [k'] at e1 e3
    refine spec_bind (vec_range v a1 a3 (by omega) (by omega)) fun due ed => ?_
    have ed : bytes due.val = (h.octets 0 j).getD q.val [] := by
      rw [← block_flatten o2, ← hv, ed, List.slice, bytes_take, bytes_drop, blockAt, e1, e3, e2, Nat.mul_succ, Nat.add_sub_cancel_left]
    split
    · step as ⟨b1, f1⟩
      step as ⟨b2, f2⟩
      step as ⟨b3, f3⟩
      rw [k] at f1; rw [k, f2] at f3
      refine spec_bind (Audit.block_spec d 64 q b1 b3 f1 f3 (by omega)) fun sd ⟨hsd, _⟩ => spec_bind (row_spec (L.nonces.trans n0) hj hp) fun u hu =>
        spec_bind (Audit.seed_commitment_spec X sd u.deref no q (by omega)) fun a ha => ?_
      rw [hsd, hd, block_flatten s2, Audit.deref_val, hu, hno] at ha
      erw [bind_tc_ok]
      rw [Code.slice_eq, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [decide_eq_true_iff, Nat.forall_lt_succ_right, and_iff_right (J.1 ‹_›), ed, seedCom, ← ha]; simp
    · exact (spec_ok _).2 ⟨_, rfl, iff_of_false (by simp) fun a => ‹¬ _› (J.2 fun x hx => a x (by omega))⟩
  · intro it it' b e J
    simp only [identify.Preparing.seeds_hold_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, J.trans ⟨fun a y hy => ?_, fun a x hx => ?_⟩⟩
    · obtain ⟨lt, ey⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hy)
      have := a y.2 (by omega); rwa [List.getD_eq_getElem _ _ lt, ey] at this
    · have lt : x < (seedsOf l w j).length := by omega
      rw [List.getD_eq_getElem _ _ lt]
      exact a (_, x) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt))
theorem bound_spec (sid : bytes s.follower.early.ch.session.val = l.sid) (hj : j ∈ l.task.partyList) (hp : p.val = placeOf l.task j) {d : Slice U8}
    (hd : bytes d.val = (w j).getD []) (sz : Sized' l w j) :
    identify.Preparing.bound (X := X.ext) (either X) s p d ⦃ b => b = true ↔ Bound X l h w j ⦄ := by
  unfold identify.Preparing.bound coordinator.Preparing.channel prepare.Prepare.impl.early
  have S := ht.group.sound
  obtain ⟨-, -, n1, n2⟩ := c.columns two
  obtain ⟨-, -, o1, o2⟩ := n2 j hj
  obtain ⟨s0, -⟩ := sz.split S
  have ld : d.val.length = 64 * (many l j + (l.task.partners j).length) := by rw [← bytes_length, hd]; exact sz
  refine spec_bind (seed_bytes_spec ht hj hp) fun n en => ?_
  step as ⟨a, b, _, lb, ea, eb⟩
  refine spec_bind (key_commitments_spec ht.group _ (olds_party hj) hp (by scalar_tac)) fun v hv =>
    spec_bind (row_at (L.commitments.trans n1) hj hp) fun u hu => ?_
  rw [eb, bytes_drop, hd, en, sid, commitments_eq S] at hv
  have keys : bytes v.val = bytes u.val ↔ ((l.task.partners j).map fun a =>
      (X.gOf "key" (keyOf l w j a :: l.sid :: ({ l with party := j }.ends a).map (le 2 ∘ l.task.number))).read 0 192) = h.octets 1 j := by
    rw [hv, hu]
    exact ⟨flatten_inj (by simp [Stream.read]) o2 (by simp [o1]), congrArg _⟩
  rw [vec_eq, bind_tc_ok]
  split
  · refine spec_mono (seeds_hold_spec ht c L two hj hp (by rw [ea, bytes_take, hd, en, s0]) sz) fun r hr => hr.trans ?_
    exact ⟨fun x => ⟨x, keys.1 (of_decide_eq_true ‹_›)⟩, fun x => x.seeds⟩
  · exact (spec_ok _).2 (iff_of_false (by simp) fun x => ‹¬ _› (decide_eq_true (keys.2 x.keys)))
omit c L two
theorem set_is : SetIs s.task.group.old.deref l.task l.task.partyList :=
  have S := ht.group.sound
  ⟨by rw [Audit.deref_val]; exact ht.group.old, fun _ a => S.task.1 (mem_olds.1 a), good_olds.1,
    fun e => by have := S.olds_pos.1; rw [e] at this; simp at this, batch_new (batch_of ht)⟩
/-- The first pass sorts the parties into silent ones, those with a disclosure of the due length, and those named. -/
theorem sort_spec (hw : Hears l.task ms w) {n : Usize} (hn : n.val = l.task.partyList.length) (f : select.Findings) (h1 : f.cheaters.val = []) (h2 : f.silent.val = []) :
    identify.Preparing.identify_loop0 (either X) ⟨0#usize, n⟩ s.task.group.kind s.task.group.old s.task.group.new s.task.group.f s.task.group.new_f
      s.task.group.k s.task.group.holders s.task.group.joining s.task.attempts s.task.extra s.task.audits s.task.params
      s.task.sealed s.task.parts s.on s.follower s.strings s.nonces s.seeds s.commitments s.digests s.replies s.rounded s.desk s.due s.ended ms
      (alloc.vec.Vec.new _) f ⦃ r => let y := ByteBlame.sortMessages l w fun j d => d.length = 64 * (many l j + (l.task.partners j).length)
        owned r.1.val = (l.task.partyList.filter fun j => (w j).isSome ∧ Sized' l w j).map (fun j => (w j).getD []) ∧
        nats r.2.cheaters.val = y.blamed.map G.point ∧ nats r.2.silent.val = y.silent.map G.point ∧
        r.2.disputes = f.disputes ∧ r.2.misfit = f.misfit ⦄ := by
  unfold identify.Preparing.identify_loop0
  have S := ht.group.sound; have k := Audit.key_val; have ol := S.olds_le
  refine index_loop _ (fun p (r : alloc.vec.Vec (alloc.vec.Vec U8) × select.Findings) =>
    owned r.1.val = ((l.task.partyList.take p).filter fun j => (w j).isSome ∧ Sized' l w j).map (fun j => (w j).getD []) ∧
    nats r.2.cheaters.val = ((l.task.partyList.take p).filter fun j => ∃ d ∈ w j, complainedOf l j d l.task.partyList = none ∧
      ¬ d.length = 64 * (many l j + (l.task.partners j).length)).map G.point ∧
    nats r.2.silent.val = ((l.task.partyList.take p).filter (w · = none)).map G.point ∧ r.2.disputes = f.disputes ∧ r.2.misfit = f.misfit)
    _ _ _ _ (by simp) (by simp [owned, nats, h1, h2]) ?_ ?_
  · rintro p it it' ⟨sh, fd⟩ hp e ⟨J1, J2, J3, J4, J5⟩
    rw [hn] at hp
    dsimp only at J1 J2 J3 J4 J5
    obtain ⟨hj, ep⟩ := olds_at hp
    have short {α β : Type} {v : List α} {f : α → β} {q} {g : Party G → β} (e : v.map f = ((l.task.partyList.take p.val).filter q).map g) : v.length ≤ 128 := by
      have := congrArg List.length e
      rw [List.length_map, List.length_map] at this
      exact this ▸ (List.length_filter_le ..).trans (by simp; omega)
    have l1 := short J1; have l2 := short J2; have l3 := short J3
    simp only [List.take_succ_eq_append_getElem hp, List.filter_append, List.map_append, ← J1, ← J2, ← J3]
    generalize l.task.partyList[p.val] = j at hj ep
    obtain ⟨c1, c2⟩ := cands_le (j := j) S
    simp only [identify.Preparing.identify_loop0.body, e, bind_tc_ok]
    step with heard_spec hw (olds_party hj) ep as ⟨d, came, hd, hc⟩
    split
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hc ▸ ‹came = true›)
      rw [hx, Option.getD_some] at hd
      refine spec_bind (seed_bytes_spec ht hj ep) fun a ea => spec_bind (ht.group.partners_spec (olds_party hj) ep) fun v hv => ?_
      have lv : v.val.length = (l.task.partners j).length := by simpa [nats, placesOf] using congrArg List.length hv
      step as ⟨b, eb⟩
      step as ⟨u, eu⟩
      have iff : d.len = u ↔ x.length = 64 * (many l j + (l.task.partners j).length) := by
        rw [← hd, bytes_length, UScalar.eq_equiv, eu, eb, ea, k]; simp [lv, Nat.mul_add]
      split
      · have sz := iff.1 ‹_›
        step as ⟨sh', es⟩
        exact ⟨_, rfl, by simp [es, owned, hx, Sized', sz, hd], by simp [hx, sz], by simp [hx], J4, J5⟩
      · have sz := mt iff.2 ‹_›
        refine spec_bind (ht.group.point_party (olds_party hj) ep) fun o ho => spec_bind (blames_spec S (set_is ht) hj ho d.deref) fun b hb => ?_
        rw [Audit.deref_val, hd] at hb
        split
        · refine (spec_ok _).2 ⟨_, rfl, by simp [hx, Sized', sz], ?_, by simp [hx], J4, J5⟩
          have : complainedOf l j x l.task.partyList ≠ none := Option.isSome_iff_ne_none.1 (hb ▸ ‹b = true›)
          simp [hx, this]
        · have : complainedOf l j x l.task.partyList = none := Option.not_isSome_iff_eq_none.1 (hb ▸ ‹¬ b = true›)
          refine spec_bind (ht.group.point_party (olds_party hj) ep) fun o' ho' => ?_
          step as ⟨ch, ec⟩
          exact ⟨_, rfl, by simp [hx, Sized', sz], by simp [hx, this, sz, ec, nats, ho'], by simp [hx], J4, J5⟩
    · have hx : w j = none := Option.not_isSome_iff_eq_none.1 (hc ▸ ‹¬ came = true›)
      refine spec_bind (ht.group.point_party (olds_party hj) ep) fun o ho => ?_
      step as ⟨si, es⟩
      exact ⟨_, rfl, by simp [hx], by simp [hx], by simp [hx, es, nats, ho], J4, J5⟩
  · rintro it it' ⟨sh, fd⟩ e J
    simp only [identify.Preparing.identify_loop0.body, e, bind_tc_ok]
    rw [hn, List.take_length] at J
    exact (spec_ok _).2 ⟨_, rfl, by unfold ByteBlame.sortMessages; convert J⟩
/-- The later partners of party a whose key with a differs, and all such pairs. -/
def unequalTo (l : Link G) (w : Words G) (a : Party G) (L : List (Party G)) : List (Party G × Party G) :=
  (L.filter fun b => a < b ∧ b ∈ l.task.partners a ∧ keyOf l w a b ≠ keyOf l w b a).map (a, ·)
def pointsOf (G : Setup) (L : List (Party G × Party G)) : List (ℕ × ℕ) := L.map fun y => (G.point y.1, G.point y.2)
def numsOf (L : List (U8 × U8)) : List (ℕ × ℕ) := L.map fun y => (y.1.val, y.2.val)
variable {sh : alloc.vec.Vec (alloc.vec.Vec U8)} (hs : owned sh.val = l.task.partyList.map fun j => (w j).getD []) (sz : ∀ j ∈ l.task.partyList, Sized' l w j)
include hs sz
theorem pairs_spec (hp : p.val < l.task.partyList.length) {a n : Usize} (ha : a.val = p.val + 1) (hn : n.val = l.task.partyList.length) (f : select.Findings)
    (few : f.disputes.val.length ≤ 2 ^ 20) :
    identify.Preparing.identify_loop1_loop0 (either X) ⟨a, n⟩ s.task.group.kind s.task.group.old s.task.group.new s.task.group.f s.task.group.new_f
      s.task.group.k s.task.group.holders s.task.group.joining s.task.attempts s.task.extra s.task.audits s.task.params
      s.task.sealed s.task.parts s.on s.follower s.strings s.nonces s.seeds s.commitments s.digests s.replies s.rounded s.desk s.due s.ended sh f p ⦃ r =>
        numsOf r.disputes.val = numsOf f.disputes.val ++ pointsOf G (unequalTo l w l.task.partyList[p.val] l.task.partyList) ∧
        r.cheaters = f.cheaters ∧ r.silent = f.silent ∧ r.misfit = f.misfit ⦄ := by
  unfold identify.Preparing.identify_loop1_loop0
  have S := ht.group.sound; have ol := S.olds_le
  obtain ⟨hi, ep⟩ := olds_at hp
  have lt {q} (hq : q < l.task.partyList.length) : l.task.partyList[p.val] < l.task.partyList[q] ↔ p.val < q := (l.task.parties.sortedLT_sort).getElem_lt_getElem_iff
  generalize l.task.partyList[p.val] = i at hi ep lt
  refine index_loop _ (fun q (r : select.Findings) => numsOf r.disputes.val = numsOf f.disputes.val ++ pointsOf G (unequalTo l w i (l.task.partyList.take q)) ∧
    r.cheaters = f.cheaters ∧ r.silent = f.silent ∧ r.misfit = f.misfit ∧ p.val < q) _ _ _ _ (by omega) ⟨?_, rfl, rfl, rfl, by omega⟩ ?_ ?_
  · rw [unequalTo, List.filter_eq_nil_iff.2 fun b hb c => ?_]
    · simp [pointsOf]
    · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
      rw [List.getElem_take] at c
      have := (lt _).1 (of_decide_eq_true c).1
      simp at hq; omega
  · rintro q it it' r hq e ⟨J1, J2, J3, J4, J5⟩
    rw [hn] at hq
    obtain ⟨hj, eq⟩ := olds_at hq
    have ij := (lt hq).2 J5
    have len : r.disputes.val.length ≤ 2 ^ 20 + 128 := by
      have := congrArg List.length J1
      simp only [numsOf, pointsOf, unequalTo, List.length_map, List.length_append] at this
      have := (List.length_filter_le (fun b => i < b ∧ b ∈ l.task.partners i ∧ keyOf l w i b ≠ keyOf l w b i) (l.task.partyList.take q.val)).trans
        (List.length_take_le' ..)
      omega
    simp only [List.take_succ_eq_append_getElem hq, unequalTo, pointsOf, List.filter_append, List.map_append, ← List.append_assoc] at J1 ⊢
    rw [← J1]
    generalize l.task.partyList[q.val] = j at hj eq ij
    simp only [identify.Preparing.identify_loop1_loop0.body, e, bind_tc_ok]
    refine spec_bind (ht.group.partners_spec (olds_party hi) ep) fun v hv => spec_bind (has_spec _ q) fun b hb => ?_
    rw [Audit.deref_val, hv, eq, placeOf_mem (olds_party hj)] at hb
    split
    · have m := hb.1 ‹_›
      refine spec_bind (row_spec hs hi ep) fun x hx => spec_bind (key_spec ht hi ep m eq (d := x.deref) (by rwa [Audit.deref_val]) (sz i hi)) fun k hk =>
        spec_bind (row_spec hs hj eq) fun y hy => spec_bind (key_spec ht hj eq (partners_symm (batch_of ht) S hi m) ep (d := y.deref)
          (by rwa [Audit.deref_val]) (sz j hj)) fun k' hk' => ?_
      rw [Code.shared_ne, bind_tc_ok, hk, hk']
      split
      · have ne := of_decide_eq_true ‹decide (_ ≠ _) = true›
        refine spec_bind (ht.group.point_party (olds_party hi) ep) fun o ho => spec_bind (ht.group.point_party (olds_party hj) eq) fun o' ho' => ?_
        step as ⟨d, ed⟩
        exact ⟨_, rfl, by simp [ed, numsOf, ij, m, ne, ho, ho'], J2, J3, J4, by omega⟩
      · have ne := mt decide_eq_true ‹¬ decide (_ ≠ _) = true›
        exact (spec_ok _).2 ⟨_, rfl, by simp [not_not.1 ne], J2, J3, J4, by omega⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [mt hb.2 ‹_›], J2, J3, J4, by omega⟩
  · rintro it it' r e ⟨J1, J2, J3, J4, -⟩
    simp only [identify.Preparing.identify_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn, List.take_length] at J1, J2, J3, J4⟩
include c L two
/-- The second pass names the parties whose disclosure fails its commitments, and pairs those whose keys differ. -/
theorem test_spec (sid : bytes s.follower.early.ch.session.val = l.sid) {n : Usize} (hn : n.val = l.task.partyList.length) (f : select.Findings)
    (h1 : f.cheaters.val = []) (few : f.disputes.val.length ≤ 128) :
    identify.Preparing.identify_loop1 (X := X.ext) (either X) ⟨0#usize, n⟩ s.task.group.kind s.task.group.old s.task.group.new s.task.group.f
      s.task.group.new_f s.task.group.k s.task.group.holders s.task.group.joining s.task.attempts s.task.extra s.task.audits
      s.task.params s.task.sealed s.task.parts s.on s.follower s.strings s.nonces s.seeds s.commitments s.digests s.replies s.rounded s.desk
      s.due s.ended sh f ⦃ r => nats r.cheaters.val = (l.task.partyList.filter fun j => ¬ Bound X l h w j).map G.point ∧
        numsOf r.disputes.val = numsOf f.disputes.val ++ pointsOf G (l.task.partyList.flatMap fun a => unequalTo l w a l.task.partyList) ∧
        r.silent = f.silent ∧ r.misfit = f.misfit ⦄ := by
  unfold identify.Preparing.identify_loop1
  have S := ht.group.sound; have ol := S.olds_le
  refine index_loop _ (fun p (r : select.Findings) => nats r.cheaters.val = ((l.task.partyList.take p).filter fun j => ¬ Bound X l h w j).map G.point ∧
    numsOf r.disputes.val = numsOf f.disputes.val ++ pointsOf G ((l.task.partyList.take p).flatMap fun a => unequalTo l w a l.task.partyList) ∧
    r.silent = f.silent ∧ r.misfit = f.misfit ∧ r.disputes.val.length ≤ 128 * (p + 1)) _ _ _ _ (by simp)
    ⟨by simp [h1, nats], by simp [pointsOf], rfl, rfl, by simpa using few⟩ ?_ ?_
  · rintro p it it' r hp e ⟨J1, J2, J3, J4, J5⟩
    rw [hn] at hp
    obtain ⟨hj, ep⟩ := olds_at hp
    have l1 : r.cheaters.val.length ≤ 128 := by
      have := congrArg List.length J1
      rw [nats, List.length_map, List.length_map] at this
      exact this ▸ (List.length_filter_le ..).trans (by simp; omega)
    simp only [identify.Preparing.identify_loop1.body, e, bind_tc_ok]
    refine spec_bind (row_spec hs hj ep) fun x hx => spec_bind (bound_spec ht c L two sid hj ep (d := x.deref) (by rwa [Audit.deref_val]) (sz _ hj)) fun b hb => ?_
    refine spec_bind (Pₘ := fun r' : select.Findings => nats r'.cheaters.val = ((l.task.partyList.take (p.val + 1)).filter fun j => ¬ Bound X l h w j).map G.point ∧
      r'.disputes = r.disputes ∧ r'.silent = r.silent ∧ r'.misfit = r.misfit) ?_ fun r' ⟨K1, K2, K3, K4⟩ => ?_
    · rw [List.take_succ_eq_append_getElem hp, List.filter_append, List.map_append, ← J1]
      split
      · exact (spec_ok _).2 ⟨by simp [hb.1 ‹_›], rfl, rfl, rfl⟩
      · refine spec_bind (ht.group.point_party (olds_party hj) ep) fun o ho => ?_
        step as ⟨v, ev⟩
        simp [ev, nats, ho, mt hb.2 ‹_›]
    step as ⟨a, ea⟩
    refine spec_bind ht.group.size_spec fun m em => spec_bind (pairs_spec ht hs sz hp ea (by rw [em, batch_parties (batch_of ht)]) r'
      (by rw [K2]; omega)) fun u ⟨M1, M2, M3, M4⟩ => (spec_ok _).2 ⟨_, rfl, M2 ▸ K1, ?_, by rw [M3, K3, J3], by rw [M4, K4, J4], ?_⟩
    · rw [M1, K2, J2, List.take_succ_eq_append_getElem hp, List.flatMap_append, List.flatMap_singleton, List.append_assoc]; simp [pointsOf]
    · have := congrArg List.length M1
      simp only [numsOf, pointsOf, unequalTo, List.length_map, List.length_append, K2] at this
      have := List.length_filter_le (fun b => l.task.partyList[p.val] < b ∧ b ∈ l.task.partners l.task.partyList[p.val] ∧
        keyOf l w l.task.partyList[p.val] b ≠ keyOf l w b l.task.partyList[p.val]) l.task.partyList
      omega
  · rintro it it' r e ⟨J1, J2, J3, J4, -⟩
    simp only [identify.Preparing.identify_loop1.body, e, bind_tc_ok]
    rw [hn, List.take_length] at J1 J2
    exact (spec_ok _).2 ⟨_, rfl, J1, J2, J3, J4⟩
end Refine.Helped.Coordinator
