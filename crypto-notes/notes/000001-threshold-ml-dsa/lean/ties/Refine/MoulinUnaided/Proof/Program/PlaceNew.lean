import Refine.MoulinUnaided.Proof.Program.PlacePairs
/-! # src/placement.rs: the placement for the needs of a kind -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Pl
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Proof.Placing
open _root_.MoulinUnaided.Box (Trit Tn)
variable {k : Kind}

structure NeedsAre (k : Kind) (x : placement.Needs) : Prop where
  masks : x.masks.val = k.c
  sets : SetsAre k x.sets.val
  twins : ∃ n st, Regions x.twins.val n st (twinKind k) ∧ st n = twinCount k ∧ (List.range n).map st = twinStarts k
  free : ∃ n st, Regions x.free.val n st (freeKind k) ∧ st n = k.needs ∧ (List.range n).map st = freeStarts k
  plain : x.plain.val = k.plains
  tosses : x.tosses.val = if k = .keygen then 4 else 3
  attempts : x.attempts.val = 4 * k.blocks
theorem busy_lt (hk : k.Valid) {a : ℕ} (h : ¬ k.Empty a) : a < 16384 * k.plainAt := by
  obtain ⟨s, hs, rfl⟩ := (busy_iff hk a).1 h
  have := at_below hk hs.ok; omega
theorem empty_infinite (hk : k.Valid) : {a | k.Empty a}.Infinite :=
  Set.infinite_of_forall_exists_gt fun a => ⟨16384 * k.plainAt + a + 1,
    Classical.byContradiction fun c => by have := busy_lt hk c; omega, by omega⟩
theorem forall₂_sites {l : List mac.Placed} (hk : k.Valid) (h : Sites k (nsets k) l) :
    List.Forall₂ (fun S x => Sited k S x.1 x.2.1 x.2.2 ∧ ∀ a ∈ S.carried.val, a.val = U32.max) l (setsOf k) := by
  rw [setsOf_eq hk, List.forall₂_iff_get]
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  have := h.2 i (h.1 ▸ h1)
  rw [getElem!_pos l i h1] at this
  simpa using this

theorem new_spec [moulin_unaided.Ext] (hk : k.Valid) {x : placement.Needs} (h : NeedsAre k x) :
    placement.Placement.new x ⦃ pl => PlacementIs k pl ⦄ := by
  have z := sizes hk; have y := twin_sizes hk
  obtain ⟨nt, stt, t1, t2, t3⟩ := h.twins
  obtain ⟨nf, stf, f1, f2, f3⟩ := h.free
  obtain ⟨c1, c2, -⟩ := counts hk
  obtain ⟨n1, n2⟩ := needs_lt hk
  have inf := empty_infinite hk
  have pa : k.plainAt = k.twinsAt + 2 * k.twins := rfl
  unfold placement.Placement.new
  refine spec_bind (place_sets hk h.masks h.sets) ?_
  rintro ⟨sets, S, places⟩ ⟨a1, a2, a3⟩
  refine spec_bind (stacks_ciphertexts hk a2) fun copies hc => spec_bind (take_sets hk a1) fun s0 h0 => ?_
  refine spec_bind (met_spec hk (l := sets.deref) (by simpa using a1) h.attempts) fun met hm => ?_
  refine spec_bind (take_copies_spec hk h0 (m := met.deref) (by simpa using hm) hc) ?_
  rintro ⟨numbers, s1⟩ ⟨b1, b2⟩
  refine spec_bind (div_is slots_val (by decide)) fun q hq => ?_
  refine spec_bind (add_is (n := k.twinsAt) (by
    have := nats_len hm
    rw [hc, hq, alloc.vec.Vec.len_val, alloc.vec.Vec.length, this, copySlots, Kind.twinsAt]; split_ifs <;> rfl) (by omega)) fun ft hft => ?_
  refine spec_bind (twin_slots_spec hk (l := x.twins.deref) (by simpa using t1) t2 a2 a3 hft) ?_
  rintro ⟨twins, tc⟩ ⟨d1, d2⟩
  refine spec_bind (mul_is (n := 2 * twinCount k) (by have := d1.len; simp; exact this) (by omega)) fun w hw => ?_
  refine spec_bind (take_twins hk b2 d1 hw) fun s2 h2 => ?_
  refine spec_bind (add_is (n := k.plainAt) (by rw [hft, show tc.val = _ from d2]; rfl) (by omega)) fun fixed hf => ?_
  have plain_lt (i : ℕ) (hi : i < k.plains) : Nat.nth k.Empty i < 16384 * k.plainAt := (nth_facts (hi.trans_le c1)).2.1
  refine spec_bind (first_spec h2 (g := Nat.nth k.Empty) (Nat.nth_strictMono inf) (fun a => ?_)
    fun i hi => by have := plain_lt i (h.plain ▸ hi); omega) ?_
  · rw [not_not]
    exact ⟨fun e => ⟨Nat.count k.Empty a, Nat.nth_count e.2⟩, fun ⟨i, e⟩ => ⟨Nat.zero_le _, e ▸ Nat.nth_mem_of_infinite inf i⟩⟩
  rintro ⟨plain, s3⟩ ⟨e1, e2⟩
  rw [h.plain] at e1 e2
  have left : Tk s3 fun a => ¬ Left k a := e2.congr fun a => by
    rw [Left, not_and_or, not_le]
    refine ⟨fun c => c.imp id ?_, fun c => ?_⟩
    · rintro ⟨i, hi, rfl⟩; rwa [Nat.count_nth_of_infinite inf]
    · by_cases e : k.Empty a
      exacts [.inr ⟨Nat.count k.Empty a, c.resolve_left (not_not.2 e), Nat.nth_count e⟩, .inl e]
  refine spec_bind (mul_is (n := 16384 * k.plainAt) (by rw [hf, slots_val]) (by omega)) fun lim hlim => ?_
  refine spec_bind (assert_ok ?_) fun _ _ => ?_
  · have := e2.tight (16384 * k.plainAt) (by rintro a (c | ⟨i, hi, rfl⟩); exacts [busy_lt hk c, plain_lt i hi])
    scalar_tac
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun asked ha => ?_
  refine spec_bind (total_spec (l := x.free.deref) (by simpa using f1)) fun need hn => ?_
  rw [f2] at hn
  refine spec_bind (of_eq (a := alloc.vec.Vec.deref_mut asked) rfl) ?_
  rintro _ rfl
  refine spec_bind (twin_squares_spec hk (l := x.twins.deref) (by simpa using t1) t2 (tw := twins.deref) (by simpa using d1)
    (a := asked.slice) ⟨?_, fun j => ?_, Tk.none.congr (by simp)⟩) ?_
  · show asked.val.length = _
    rw [ha.1, List.length_replicate, hf]
  · show asked.val[j]! = true ↔ _
    rw [ha.1, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> simp
  rintro ⟨asked', o1⟩ ⟨g1, g2, g3⟩
  refine spec_bind (squared_spec hk left (by simpa using g1) (fun j => by rw [← asks_iff hk]; simpa using g2 j) hn) fun sq hs => ?_
  have hs' : nats sq.deref.val = (List.range k.squared.length).map (sqAt k) := by rw [← squared_eq]; simpa using hs
  have small (i : ℕ) (hi : i < k.squared.length) : sqAt k i < 176 := by have := sq_lt hk (sq_mem.2 ⟨i, hi, rfl⟩); omega
  have enough : k.needs ≤ Nat.count k.Free (16384 * 176) := (n2 ▸ c2).trans (Nat.count_monotone _ (by omega))
  refine spec_bind (free_slots_spec hs' small left (sq_mono hk) (F := k.Free) (fun a => by rw [← sq_mem, not_not]; rfl)
    (hn ▸ enough) (by omega)) fun free hfree => ?_
  rw [hn] at hfree
  refine spec_bind (free_squares_spec g3 (l := x.free.deref) (by simpa using f1) (v := free.deref) (f := Nat.nth k.Free)
    (by simpa [f2] using hfree) (fun i hi => ?_) fun i hi j hj e => ?_) fun o2 ho => ?_
  · obtain ⟨p1, p2, -⟩ := nth_facts ((f2 ▸ hi).trans_le enough)
    refine ⟨?_, by omega⟩
    rintro ⟨v, hv, -, e⟩
    exact has_twin hk hv (by decide) (e ▸ p1.2.1)
  · rw [f2] at hi hj
    rw [← (nth_facts (hi.trans_le enough)).2.2, e, (nth_facts (hj.trans_le enough)).2.2]
  rw [f2] at ho
  refine spec_bind (pairs_spec hk a2 hc hft hf) fun pairs hp => ?_
  have pl : pairs.len.val = (plainPairs k).length := by rw [← hp, twos_len]; simp
  have len : k.pairs.length = (plainPairs k).length + k.squared.length := by rw [pairs_eq, List.length_append, List.length_map]
  refine spec_bind (opened_spec hs' small (ho.congr (opens_iff hk)) k.cts (by omega)) ?_
  rintro runs ⟨r1, r2, r3⟩
  rw [pl] at r1 r3
  refine spec_bind (square_pairs hk hs hp hf) ?_
  rintro ⟨pairs', cts⟩ ⟨p1, p2⟩
  have shown : placesOf k.cts runs.val = shownOf k := shown_eq hk r2 fun y => (r3 y).trans (and_iff_left_of_imp fun ⟨i, _, c, _, _, e⟩ => by omega)
  refine spec_bind (layout_new (ps := pairs'.deref) (runs := runs.deref) p2 ⟨z.2.2.2.2.1.trans (by norm_num), z.2.2.2.2.2.2.2.2.trans (by norm_num)⟩ (by rw [deref_val]; exact p1)
    (listed hk).2.1 (listed hk).2.2.1 (fun r hr => ?_) (by simpa using r2)) ?_
  · obtain ⟨⟨i, hi, e⟩, q⟩ := r1 r (by simpa using hr)
    exact ⟨⟨_, e ▸ square_at i hi⟩, q⟩
  rintro L ⟨l1, l2, l3⟩
  rw [deref_val, shown] at l1
  refine spec_bind (starts_spec (l := x.twins.deref) (by simpa using t1)) fun ts hts => ?_
  refine spec_bind (starts_spec (l := x.free.deref) (by simpa using f1)) fun fs hfs => (spec_ok _).2 ?_
  exact ⟨l1, ⟨l1.cts_eq, l1.pairs_eq, l1.ranges, l2 ▸ h.tosses, l3 ▸ h.attempts⟩, forall₂_sites hk a1, hc, hm,
    ⟨b1.1.trans (nats_len hm).symm, fun a ha => b1.2 a (nats_len hm ▸ ha)⟩, d1, e1, hfree, hts.trans t3, hfs.trans f3⟩
end Refine.MoulinUnaided.Prog.Pl
