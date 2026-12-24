import Refine.SeedEngineFirm.Proof.Trace.Walk
import Refine.SeedEngineFirm.Proof.Trace.Claims
import Refine.SeedEngine.Proof.Link.Weigh
/-! # The last row, and the lanes of given wires -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Trace
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Finset Classical
open Rust hiding parts
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Link
open Refine.SeedEngine.Proof hiding cell
open Refine.SeedEngine.Proof.Follow Refine.SeedEngineFirm.Trace
open Refine.SeedEngine.Batch.Check (upto)
open seed_engine.program hiding Ring Unit
open _root_.SeedEngine (Stage parts)
open Common (Bytes)
variable {P : Plan} {s : store.Store} {x : Mem} {y : Linked} {g : Bytes} {χ : ℕ → Expo} {d : Dealer}

/-- Wires with their factors. -/
abbrev spread (l : List (Wire × alloc.vec.Vec k.K)) : List (ℕ × List K) := l.map fun a => (a.1.val, elsK a.2.val)
/-- The two tables of eq for the point u. -/
structure Tables (u : List K) (depth : ℕ) (low high : List k.K) : Prop where
  low : 64 ≤ low.length ∧ ∀ a < 64, elK low[a]! = eqAt (u.take 6) a
  high : high.length = 2 ^ (depth - 6) ∧ ∀ w < 2 ^ (depth - 6), elK high[w]! = eqAt (u.drop 6) w
theorem from_spec {T : Type} (v : alloc.vec.Vec T) (a : Usize) (h : a.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨a⟩ ⦃ r => r.val = v.val.drop a.val ⦄ := by
  step as ⟨r, hr⟩
  exact hr
theorem Tables.from {u depth low high} (h : Tables u depth low high) {a n : ℕ} (le : a + n ≤ 2 ^ (depth - 6)) :
    n ≤ (high.drop a).length ∧ ∀ w < n, elK (high.drop a)[w]! = eqAt (u.drop 6) (a + w) := by
  refine ⟨by rw [List.length_drop, h.high.1]; omega, fun w hw => ?_⟩
  rw [← h.high.2 _ (by omega), List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
theorem swap_spec {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.swap_remove Global v i ⦃ a _ => a = v.val[i.val] ⦄ := by
  simp [alloc.vec.Vec.swap_remove, h]

theorem numbers_loop (h : Showing P s x) (hd : DealerOk P d) (c : link.trace.Trace) (hk : ∀ n < P.numbers.val.length, KnownAt P c.state y n)
    (hw : Expanded P y g χ c.powers) (slot : Usize) (at' : alloc.vec.Vec Usize) (low high : alloc.vec.Vec k.K) {u}
    (ht : Tables u d.depth.val low.val high.val) (h1 : d.numbers.val.length ≤ at'.val.length)
    (h2 : ∀ l ≤ d.numbers.val.length, (at'.val[l]!).val = startAt P d l) :
    link.trace.Trace.last_loop0 ⟨0#usize, alloc.vec.Vec.len d.numbers⟩ c P d.numbers slot at' low high (alloc.vec.Vec.new _) ⦃ P' out =>
      P' = P ∧ out.val.length ≤ endN P d ∧
        spread out.val = walk (gives P u slot.val) (sizeOf P) 0 ((nats d.numbers.val).flatMap (numTags P y χ)) ⦄ := by
  have M := umax h.words
  obtain ⟨-, -, -, -, b1, b2⟩ := depth_facts h.link hd
  have b3 := eleven_le h.link hd
  unfold link.trace.Trace.last_loop0
  refine index_loop _ (fun l (o : alloc.vec.Vec (Wire × alloc.vec.Vec k.K)) => o.val.length ≤ startAt P d l ∧
    spread o.val = walk (gives P u slot.val) (sizeOf P) 0 (((nats d.numbers.val).take l).flatMap (numTags P y χ))) _ _ _ _ (by simp)
    ⟨by simp, rfl⟩ ?_ ?_
  · rintro l it it' o hl en ⟨g1, g2⟩
    have hl : l.val < d.numbers.val.length := by simpa using hl
    have hn := numAt_lt hd hl
    have up := startAt_succ (P := P) hl
    have le : startAt P d (l.val + 1) ≤ endN P d := startAt_mono hl
    simp only [link.trace.Trace.last_loop0.body, en, bind_tc_ok]
    step with numAt_at l hl as ⟨i, ei⟩
    step with numbers_at (P := P) i (by omega) as ⟨N, hN⟩
    rw [ei] at hN
    subst hN
    step with cell_spec at' l (by omega) as ⟨a, ea⟩
    have ea : a.val = startAt P d l.val := ea ▸ h2 _ hl.le
    step with from_spec high a (by rw [ht.high.1]; omega) as ⟨s1, e1⟩
    step with numbers_spec h.words h.link c (hk _ hn) hw hn slot low.deref s1 (by rw [deref_val]; exact ht.low)
      (by rw [e1, ea]; exact ht.from (by omega)) as ⟨v1, e2⟩
    have lv : v1.val.length ≤ wordsN P (numAt d l.val) * bitsN P (numAt d l.val) := by
      have := congrArg List.length e2
      rw [List.length_map, List.length_map] at this
      have b : v1.val.length ≤ bitsN P (numAt d l.val) := this ▸ (List.length_filter_le ..).trans (by simp)
      rcases Nat.eq_zero_or_pos (bitsN P (numAt d l.val)) with z | z
      · omega
      · have w := wireN_is h.link hn z
        have p := (h.framed.nodes _ w.1).2.1
        rw [w.2.2] at p
        exact b.trans (Nat.le_mul_of_pos_left _ (by unfold wordsN; omega))
    simp only [alloc.vec.Vec.append]
    rw [dif_pos (by rw [List.length_append]; omega)]
    simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simp; omega, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hl), nats_at hl, List.flatMap_append, walk_append, ← g2,
      nums_size h.link hd, Nat.zero_add, Option.toList_some, List.flatMap_singleton, num_walk h.link hn, ← e2]
    simp [spread]
  · rintro it it' o en ⟨g1, g2⟩
    simp only [link.trace.Trace.last_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simpa using g1, ?_⟩
    rwa [List.take_of_length_le (by simp)] at g2

theorem more_loop (h : Showing P s x) (hd : DealerOk P d) (c : link.trace.Trace) (hw : Expanded P y g χ c.powers)
    (at' : alloc.vec.Vec Usize) (more : alloc.vec.Vec (Wire × Usize × Usize)) (low high : alloc.vec.Vec k.K) {u}
    (ht : Tables u d.depth.val low.val high.val) (h1 : at'.val.length = d.numbers.val.length + 2 * d.sums.val.length + 1)
    (h2 : ∀ j ≤ 2 * d.sums.val.length, (at'.val[d.numbers.val.length + j]!).val = moreAt P d j) (lm : more.val.length = 2 * d.sums.val.length)
    (hm : ∀ j < 2 * d.sums.val.length, (more.val[j]!).1.val = moreWire d j ∧ (more.val[j]!).2.1 = (sumsAt d (j / 2)).modulus ∧
      (more.val[j]!).2.2.val = j % 2) (out : alloc.vec.Vec (Wire × alloc.vec.Vec k.K)) (lo : out.val.length ≤ endN P d) :
    link.trace.Trace.last_loop1 ⟨0#usize, alloc.vec.Vec.len more⟩ c P d.numbers at' more low high out ⦃ o => o.val.length ≤ endN P d + 4 ∧
      spread o.val = spread out.val ++ walk (gives P u 0) (sizeOf P) (64 * endN P d) ((List.range (2 * d.sums.val.length)).map (moreTag χ d)) ⦄ := by
  have M := umax h.words
  obtain ⟨-, -, -, -, b1, b2⟩ := depth_facts h.link hd
  have b3 := eleven_le h.link hd
  have ls := sums_length hd
  have := at'.property
  rw [leafWords_eq h.link hd] at b1 b2 b3
  unfold link.trace.Trace.last_loop1
  refine index_loop _ (fun j (o : alloc.vec.Vec (Wire × alloc.vec.Vec k.K)) => o.val.length ≤ endN P d + j ∧ spread o.val =
    spread out.val ++ walk (gives P u 0) (sizeOf P) (64 * endN P d) ((List.range j).map (moreTag χ d))) _ _ _ _ (by simp)
    ⟨lo, by simp [walk]⟩ ?_ ?_
  · rintro j it it' o hj en ⟨g1, g2⟩
    have hj : j.val < 2 * d.sums.val.length := by simpa [lm] using hj
    obtain ⟨m1, m2, m3⟩ := hm _ hj
    obtain ⟨w1, w2⟩ := more_is hd hj
    have up := moreAt_succ (P := P) (d := d) j.val
    have le := moreAt_mono (P := P) (d := d) (show j.val + 1 ≤ _ from hj)
    have cap' := (h.framed.nodes _ w1.1).2.2.1
    rw [w1.2.2, cap_eq] at cap'
    obtain ⟨⟨w, m, b⟩, e⟩ : ∃ z, more.val[j.val]! = z := ⟨_, rfl⟩
    have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Wire × Usize × Usize)) more j = ok (w, m, b) := by
      obtain ⟨z, ez, hz⟩ := spec_imp_exists (cell_spec more j (by omega))
      exact ez.trans (by rw [hz, e])
    rw [e] at m1 m2 m3
    simp only [link.trace.Trace.last_loop1.body, en, bind_tc_ok, get, uncurry_apply_pair]
    refine spec_bind (fixed_at h.link hd hw hj m2 m3) fun a ha => spec_bind ha fun rows hr => ?_
    step as ⟨i3, e3⟩
    have e3 : i3.val = d.numbers.val.length + j.val := by simpa using e3
    step with cell_spec at' i3 (by omega) as ⟨first, ef⟩
    have ef : first.val = moreAt P d j.val := by rw [ef, e3]; exact h2 _ hj.le
    step with count_spec P w (m1 ▸ w1.1) as ⟨n, en'⟩
    have en' : n.val = moreCount d j.val := by rw [en', show w.val = _ from m1, w1.2.2]
    step with from_spec high first (by rw [ht.high.1]; omega) as ⟨s2, e2⟩
    step with fixed_spec h.words rows.deref n low.deref s2 (by rw [deref_val, en']; exact hr) (by omega) (by rw [deref_val]; exact ht.low)
      (by rw [e2, ef, en']; exact ht.from (by omega)) as ⟨v1, e1⟩
    step as ⟨o1, eo⟩
    refine ⟨_, rfl, by simp [eo]; omega, ?_⟩
    rw [List.range_succ, List.map_append, walk_append, more_size hd hj.le, ← List.append_assoc, ← g2, eo, spread, List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil, walk, List.append_nil, gives, moreTag]
    rw [if_pos ⟨w2, one_ne_zero⟩, w1.2.2, e1, en', show w.val = _ from m1]
    exact congrArg (fun z => [(moreWire d j.val, z)]) (List.map_congr_left fun t _ => eq_word ..)
  · rintro it it' o en ⟨g1, g2⟩
    simp only [link.trace.Trace.last_loop1.body, en, bind_tc_ok]
    have e : (alloc.vec.Vec.len more).val = 2 * d.sums.val.length := by simpa using lm
    exact (spec_ok _).2 ⟨_, rfl, by omega, e ▸ g2⟩

theorem last_spec (h : Showing P s x) (hd : DealerOk P d) (c : link.trace.Trace) (hk : ∀ n < P.numbers.val.length, KnownAt P c.state y n)
    (hw : Expanded P y g χ c.powers) (t1 : (replyAt P x d.list.val).There) (t2 : ∀ u ∈ d.sums.val, (replyAt P x u.gaps.val).There)
    (slot : Usize) : link.trace.Trace.last c P d s slot ⦃ r => IsSpread r (last P y g χ x d slot.val) ⦄ := by
  have W := h.words
  have M := umax W
  obtain ⟨a1, a2, -, -, -, b2⟩ := depth_facts h.link hd
  have b3 := eleven_le h.link hd
  unfold link.trace.Trace.last
  refine spec_bind (claims_spec h hd c hw t1 t2) ?_
  rintro ⟨claims, u⟩ ⟨c1, c2, c3⟩
  step with starts_spec W h.link hd as ⟨at', s1, s2, s3⟩
  step with added_spec d (sums_length hd) as ⟨more, lm, hm⟩
  step as ⟨lo, e1, l1⟩
  step with eq_spec W lo (by rw [e1]; simp) as ⟨low, e2⟩
  step with from_spec u 6#usize (by simp; omega) as ⟨hi, e3⟩
  step with eq_spec W hi (by rw [e3]; simp; omega) as ⟨high, e4⟩
  have ht : Tables (elsK u.val) d.depth.val low.val high.val := by
    have p := Groups.eqs_get e2
    have q := Groups.eqs_get e4
    have k1 : elsK lo.val = (elsK u.val).take 6 := by rw [e1]; simp [elsK, List.map_take]
    have k2 : elsK hi.val = (elsK u.val).drop 6 := by rw [e3]; simp [elsK, List.map_drop]
    rw [k1, List.length_take, elsK_length, min_eq_left (by omega)] at p
    rw [k2, List.length_drop, elsK_length, c3] at q
    exact ⟨⟨p.1.ge, p.2⟩, q⟩
  step with numbers_loop h hd c hk hw slot at' low high ht (by omega) s2 as ⟨P', out, eP, lo', ho⟩
  subst eP
  rw [last_eq, walk_append, ← c2, ← ho]
  split <;> rename_i z
  · refine (spec_ok _).2 ?_
    rw [if_neg (by scalar_tac), walk_nil _ _ fun r hr a => ?_, List.append_nil]
    · exact ⟨rfl, elK_zero⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
      exact if_neg fun e => by have := (more_is hd (List.mem_range.1 hj)).2 ▸ e.1; scalar_tac
  · have z : slot.val = 0 := by scalar_tac
    have lc : claims.val.length = d.depth.val + 1 := by simpa using congrArg List.length c1
    step with more_loop h hd c hw at' more low high ht s1 s3 lm hm out lo' as ⟨o1, g1, g2⟩
    refine spec_bind (swap_spec claims d.depth (by omega)) ?_
    rintro ⟨⟨v, k1⟩, _⟩ ec
    step with wires_spec h.framed hd as ⟨_, w, _, ew⟩
    step as ⟨o2, eo⟩
    step as ⟨k2, ek⟩
    have e : sumOf (v, k1) = claimAt P' g χ x d (parts d.depth.val) := by
      have := congrArg (·[d.depth.val]?) c1
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show d.depth.val < claims.val.length by omega)] at this
      rw [List.getElem?_append_right (by simp)] at this
      simpa [← show (v, k1) = _ from ec] using this
    have sz := nums_size (y := y) (χ := χ) h.link hd d.numbers.val.length
    rw [List.take_of_length_le (by simp)] at sz
    rw [if_pos z, z, sz, Nat.zero_add, ← g2, ← e]
    exact ⟨by rw [eo, List.map_append, ← ew]; rfl, by rw [ek, elK_one]; rfl⟩

theorem lane_spec (h : Showing P s x) (c : link.trace.Trace) (hk : ∀ n < P.numbers.val.length, KnownAt P c.state y n)
    (hw : Expanded P y g χ c.powers) (t : ∀ d ∈ dealers P, (replyAt P x d.list.val).There ∧ ∀ u ∈ d.sums.val, (replyAt P x u.gaps.val).There)
    (w : Wire) (i : Usize) (hi : i.val < (node P w.val).count.val) :
    link.trace.Trace.lane c P s w i ⦃ r => Option.Rel (IsSpread · ·) r (Trace.lane P y g χ x w.val i.val) ⦄ := by
  unfold link.trace.Trace.lane link.trace.Trace.lane_loop
  step with link_spec h.link as ⟨l, hl, _⟩
  refine span_scan stepsSize _ (fun k => ∀ d ∈ (dealers P).take k, ¬ w.val ∈ nats [d.left, d.right, d.claims, d.last]) _ _ _ (by simp) ?_ ?_
  · intro p it it' _ hp en I
    have hp : p.val < (dealers P).length := by simpa [hl] using hp
    have D := dealerOk h.link hp
    obtain ⟨t1, t2⟩ := t _ (dealerAt_mem hp)
    obtain ⟨-, w2, -⟩ := list_wires h.framed D
    have tk : (dealers P).take (p.val + 1) = (dealers P).take p.val ++ [dealerAt P p.val] := by
      rw [List.take_succ_eq_append_getElem hp, dealerAt, getElem!_pos (dealers P) _ hp]
    have found : w.val ∈ nats [(dealerAt P p.val).left, (dealerAt P p.val).right, (dealerAt P p.val).claims, (dealerAt P p.val).last] →
        (dealers P).find? (fun d => w.val ∈ nats [d.left, d.right, d.claims, d.last]) = some (dealerAt P p.val) := fun m => by
      rw [← List.take_append_drop (p.val + 1) (dealers P), tk, List.append_assoc, List.find?_append,
        List.find?_eq_none.2 fun d hd => by simpa using I d hd]
      simp only [Option.none_or, List.singleton_append]
      exact List.find?_cons_of_pos (decide_eq_true m)
    simp only [link.trace.Trace.lane_loop.body, en, bind_tc_ok]
    step with dealer_at hl p hp as ⟨d, ed⟩
    step with dealer_at hl p hp as ⟨d1, ed1⟩
    subst ed1
    rw [← ed] at D t1 t2 w2 tk found ⊢
    step with wires_spec h.framed D as ⟨_, list, _, el⟩
    obtain ⟨r1, r2, r3, -⟩ := D.rows
    have eq : ∀ a b : Wire, Wire.Insts.CoreCmpPartialEqWire.eq a b = ok (decide (a.val = b.val)) := fun a b => by
      simp [Wire.Insts.CoreCmpPartialEqWire.eq, UScalar.eq_equiv]
    simp only [eq, bind_tc_ok]
    rw [← ite_or]
    split <;> rename_i c1
    · have m : w.val = d.left.val ∨ w.val = d.right.val := by simpa using c1
      have lt : i.val < d.depth.val := by rcases m with m | m; exacts [by rw [← r1.1.2.2, ← m]; exact hi, by rw [← r2.1.2.2, ← m]; exact hi]
      have M := umax h.words
      have hd' := D.depth.2
      have sq : i.val * (i.val + 1) + 2 * i.val + 2 ≤ d.depth.val * (d.depth.val + 1) ∧ d.depth.val * (d.depth.val + 1) ≤ 48 * 49 := by
        constructor <;> nlinarith
      step with count_spec P list (el ▸ w2.1) as ⟨n, en⟩
      have en : n.val = d.depth.val * (d.depth.val + 1) := by rw [en, show list.val = _ from el, w2.2.2]
      step with fromElem_spec k.K.Insts.CoreCloneClone k.K.ZERO rfl as ⟨v, ev⟩
      step as ⟨i1, e1⟩
      step with Usize.mul_spec (x := i) (y := i1) (by rw [e1]; omega) as ⟨i2, e2⟩
      rw [e1] at e2
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      have e5 : i5.val = if w.val = d.right.val then 1 else 0 := by
        rw [e5]; by_cases c : w.val = d.right.val <;> simp [c]
      have b5 : i5.val ≤ 1 := by rw [e5]; split <;> omega
      step as ⟨i6, e6⟩
      have lv : v.val.length = n.val := by simp [ev]
      step as ⟨_, back, _, eb⟩
      simp only [lift, bind_tc_ok]
      have e : i6.val = 2 * ending i.val + if w.val = d.right.val then 1 else 0 := by
        have := two_parts i.val
        rw [← e5, ending]; omega
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [Trace.lane, found (by rcases m with m | m <;> simp [nats, m]), Option.map_some, if_pos m, ← el, ← e, ← en]
      exact .some ⟨by simp [alloc.slice.Slice.into_vec, Array.make, eb, elsK_set, ev, elsK_zeros], elK_zero⟩
    have no : ¬ (w.val = d.left.val ∨ w.val = d.right.val) := by simpa using c1
    split <;> rename_i c3
    · have c3 := of_decide_eq_true c3
      have lt : i.val < d.depth.val := by rw [← r3.1.2.2, ← c3]; exact hi
      step with claims_spec h D c hw t1 t2 as ⟨v, u, g1, _, _⟩
      have lc : v.val.length = d.depth.val + 1 := by simpa using congrArg List.length g1
      refine spec_bind (swap_spec v i (by omega)) ?_
      rintro ⟨⟨v1, k1⟩, _⟩ ec
      have e : sumOf (v1, k1) = claimAt P g χ x d (ending i.val) := by
        have := congrArg (·[i.val]?) g1
        simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.val < v.val.length by omega)] at this
        rw [List.getElem?_append_left (by simpa using lt)] at this
        simpa [← show (v1, k1) = _ from ec, lt] using this
      simp only [lift, bind_tc_ok]
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [Trace.lane, found (by simp [nats, c3]), Option.map_some, if_neg no, if_pos c3, ← e, ← el]
      exact .some ⟨by simp [alloc.slice.Slice.into_vec, Array.make, sumOf], rfl⟩
    split <;> rename_i c4
    · step with last_spec h D c hk hw t1 t2 i as ⟨a, e⟩
      refine .inr ⟨_, rfl, ?_⟩
      rw [Trace.lane, found (by simp [nats, of_decide_eq_true c4]), Option.map_some, if_neg no, if_neg (by simpa using c3)]
      exact .some e
    · refine (spec_ok _).2 (.inl ⟨rfl, fun d' hd' => ?_⟩)
      rcases List.mem_append.1 (tk ▸ hd') with m | m
      · exact I _ m
      · rw [List.mem_singleton.1 m]
        simp only [decide_eq_true_eq, not_or] at no c3 c4
        simp [nats, no, c3, c4]
  · intro it it' en I
    simp only [link.trace.Trace.lane_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp [hl])] at I
    rw [Trace.lane, List.find?_eq_none.2 fun d hd => by simpa using I d hd]
    exact .none

theorem _root_.Refine.SeedEngineFirm.traces : Traces := by
  intro X aes A W P s x R S
  have h : Showing P s x := ⟨W, R.link.1, R.link.2.1, S⟩
  refine ⟨fun rid g without y χ e => ?_, fun c y g χ ⟨h1, _, h3, h4⟩ => ⟨fun i hi => ?_, lane_spec h c (fun n hn => ?_) h4 R.there.2⟩⟩
  · obtain ⟨y', e1, e2⟩ := Option.bind_eq_some_iff.1 e
    split at e2
    · rename_i c
      obtain ⟨n, hn⟩ := c
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
      unfold link.trace.Trace.new
      step with weigh_spec A rid h (st := ⟨.new _, .new _, without, none⟩) (y := ⟨[], [], none⟩) ⟨rfl, rfl, ⟨nofun, nofun⟩, trivial⟩
        ⟨rfl, rfl, R.there.1 0 (by omega)⟩ e1 as ⟨st, hs⟩
      step with expand_spec h y' rid g (R.there.1 1 (by omega)) hn as ⟨p, hp⟩
      exact ⟨hs, (weigh_length e1).2.2, (weigh_length e1).1, hp⟩
    · cases e2
  · have l : i.val < c.state.weights.val.length := by simpa [nats3, ← h1.1, ← h3] using hi
    unfold link.trace.Trace.weights
    step as ⟨v, hv⟩
    rw [deref_val, ← h1.1, nats3_get _ l, hv]
  · refine ⟨h1.1, h1.2.1, h1.2.2.1, h3, fun j e => ?_⟩
    obtain ⟨a, b, c⟩ := R.link.2.2 (numbersAt P n) (by rw [numbersAt, getElem!_pos _ n hn]; exact List.getElem_mem hn)
    rw [c] at e
    cases e

end Refine.SeedEngineFirm.Proof.Trace
