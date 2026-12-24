import Refine.MoulinBlock.Proof.Program.PlacePairs
/-! # src/placement.rs: the placement is the model's -/
noncomputable section
namespace Refine.MoulinBlock.Prog.Pl
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout _root_.Block.Joined.Placing
open _root_.MoulinUnaided.Proof.Placing (nth_facts)
variable {k : Kind}

theorem busy_lt {a : ℕ} (h : ¬ k.Empty a) : a < 16384 * k.plainAt := by
  obtain ⟨s, hs, rfl⟩ := (busy_iff a).1 h
  have := at_below hs.ok; omega
theorem empty_infinite (k : Kind) : {a | k.Empty a}.Infinite :=
  Set.infinite_of_forall_exists_gt fun a => ⟨16384 * k.plainAt + a + 1,
    Classical.byContradiction fun c => by have := busy_lt c; omega, by omega⟩
theorem forall₂_sites {l : List mac.Placed} (h : Sites k 954 l) :
    List.Forall₂ (fun S x => Sited k S x.1 x.2.1 x.2.2 ∧ ∀ a ∈ S.carried.val, a.val = U32.max) l setsOf := by
  rw [setsOf_eq, List.forall₂_iff_get]
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  have := h.2 i (h.1 ▸ h1)
  rw [getElem!_pos l i h1] at this
  simpa using this

theorem _root_.Refine.MoulinBlock.Prog.placement_new [moulin_unaided.Ext] (hk : k = .block) {g : Usize} (hg : g.val = 6) :
    placement.Placement.new moulin_lines.profile.D18 g ⦃ pl => PlacementIs k pl ⦄ := by
  have z := sizes hk; have y := twin_sizes hk; have na := attempts_val
  obtain ⟨c1, c2, -⟩ := counts (k := k)
  obtain ⟨-, -, -, y1, y2, y3, -⟩ := square_facts hk
  have inf := empty_infinite k
  unfold placement.Placement.new
  refine spec_bind lines_val fun lines hlines => spec_bind (rows_spec hk na) ?_
  rintro ⟨sets, S, full, places⟩ ⟨a1, a2, a4, a3⟩
  refine spec_bind (stacks_ciphertexts hk a2) fun copies hc => spec_bind (take_sets hk a1) fun s0 h0 => ?_
  refine spec_bind (ceil_is hg (by decide)) fun tr htr => ?_
  refine spec_bind (mul_is (n := 12) (by rw [htr, show full.val = 21 from a4, masks_val]) (by decide)) fun cp hcp => ?_
  refine spec_bind (met_spec hk (l := sets.deref) (by simpa using a1) na hg hcp) fun met hm => ?_
  refine spec_bind (take_copies_spec hk h0 (m := met.deref) (by simpa using hm) hc) ?_
  rintro ⟨numbers, s1⟩ ⟨b1, b2⟩
  refine spec_bind (div_is slots_val (by decide)) fun q hq => ?_
  refine spec_bind (add_is (n := k.twinsAt) (by
    have := nats_len hm
    rw [hc, hq, alloc.vec.Vec.len_val, alloc.vec.Vec.length, this]; omega) (by omega)) fun ft hft => ?_
  refine spec_bind (twin_slots_spec hk a2 a3 hft) ?_
  rintro ⟨twins, tc⟩ ⟨d1, d2⟩
  refine spec_bind (mul_is (n := 2 * twinCount k) (by have := d1.len; simp; exact this) (by omega)) fun w hw => ?_
  refine spec_bind (take_twins hk b2 d1 hw) fun s2 h2 => ?_
  refine spec_bind (add_is (n := k.plainAt) (by rw [hft, show tc.val = _ from d2]; rfl) (by omega)) fun fixed hf => ?_
  have plain_lt (i : ℕ) (hi : i < k.plains) : Nat.nth k.Empty i < 16384 * k.plainAt := (nth_facts (hi.trans_le c1)).2.1
  refine spec_bind (first_spec h2 (g := Nat.nth k.Empty) (Nat.nth_strictMono inf) (fun a => ?_)
    fun i hi => by have := plain_lt i (by rw [key_vector] at hi; omega); omega) ?_
  · rw [not_not]
    exact ⟨fun e => ⟨Nat.count k.Empty a, Nat.nth_count e.2⟩, fun ⟨i, e⟩ => ⟨Nat.zero_le _, e ▸ Nat.nth_mem_of_infinite inf i⟩⟩
  rintro ⟨plain, s3⟩ ⟨e1, e2⟩
  rw [show moulin_unaided.placement.KEY_VECTOR.val = k.plains by rw [key_vector]; omega] at e1 e2
  have left : Tk s3 fun a => ¬ Left k a := e2.congr fun a => by
    rw [Left, not_and_or, not_le]
    refine ⟨fun c => c.imp id ?_, fun c => ?_⟩
    · rintro ⟨i, hi, rfl⟩; rwa [Nat.count_nth_of_infinite inf]
    · by_cases e : k.Empty a
      exacts [.inr ⟨Nat.count k.Empty a, c.resolve_left (not_not.2 e), Nat.nth_count e⟩, .inl e]
  refine spec_bind (mul_is (n := 16384 * k.plainAt) (by rw [hf, slots_val]) (by omega)) fun lim hlim => ?_
  refine spec_bind (assert_ok ?_) fun _ _ => ?_
  · have := e2.tight (16384 * k.plainAt) (by rintro a (c | ⟨i, hi, rfl⟩); exacts [busy_lt c, plain_lt i hi])
    scalar_tac
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun asked ha => ?_
  refine spec_bind (sources_spec hk d1 (hlines.trans (by omega)) ⟨?_, fun j => ?_, Tk.none.congr fun x => ?_⟩) ?_
  · rw [ha.1, List.length_replicate, hf]
  · rw [ha.1, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    exact iff_of_false (by split_ifs <;> simp) fun ⟨v, _, _, _⟩ => by omega
  · exact iff_of_false id fun ⟨v, _, _, _⟩ => by omega
  rintro ⟨asked', o1⟩ ⟨g1, g2, g3⟩
  refine spec_bind outer_val fun signs hsigns => spec_bind attempt_signs fun i10 h10 => ?_
  refine spec_bind (add_is (n := 1929) (by rw [h10, noise_masks_val]) (by decide)) fun each heach => ?_
  refine spec_bind (mul_is (n := 1929 * 238) (by rw [heach, na]) (by decide)) fun i11 h11 => ?_
  refine spec_bind (add_is (n := k.needs) (by omega) (by omega)) fun need hn => ?_
  refine spec_bind (squared_spec hk left (by simpa using g1) (fun j => by rw [← asks_iff hk]; simpa using g2 j) hn) fun sq hs => ?_
  have hs' : nats sq.deref.val = (List.range k.squared.length).map (sqAt k) := by rw [← squared_eq]; simpa using hs
  have small (i : ℕ) (hi : i < k.squared.length) : sqAt k i < 656 := by have := sq_lt hk (sq_mem.2 ⟨i, hi, rfl⟩); omega
  have enough : k.needs ≤ Nat.count k.Free (16384 * 656) := c2.trans (Nat.count_monotone _ (by omega))
  refine spec_bind (mul_is (n := 1929 * 238) (by rw [heach, na]) (by decide)) fun i13 h13 => ?_
  refine spec_bind (add_is (n := k.needs) (by omega) (by omega)) fun need' hn' => ?_
  refine spec_bind (free_slots_spec hs' small left (sq_mono hk) (F := k.Free) (fun a => by rw [← sq_mem, not_not]; rfl)
    (hn' ▸ enough) (by omega)) fun free hfree => ?_
  rw [hn'] at hfree
  refine spec_bind (free_squares_spec g3 hfree (fun i hi => ?_) (fun i hi j hj e => ?_) hsigns heach) fun o2 ho => ?_
  · obtain ⟨p1, p2, -⟩ := nth_facts (hi.trans_le enough)
    refine ⟨?_, by omega⟩
    rintro ⟨v, hv, -, e⟩
    exact has_twin hv (by decide) (e ▸ p1.2.1)
  · rw [← (nth_facts (hi.trans_le enough)).2.2, e, (nth_facts (hj.trans_le enough)).2.2]
  refine spec_bind (pairs_spec hk a2 a4 hg hft hf) fun pairs hp => ?_
  have pl : pairs.len.val = (plainPairs k).length := by rw [← hp, twos_len]; simp
  refine spec_bind (opened_spec hs' small (ho.congr (opens_iff hk)) k.cts (by omega)) ?_
  rintro runs ⟨r1, r2, r3⟩
  rw [pl] at r1 r3
  refine spec_bind (square_pairs hk hs hp) fun pairs' p1 => ?_
  have sl : sq.len.val = 373 := by have := congrArg List.length hs; simpa [nats, y1] using this
  refine spec_bind (sub_is (n := 372) sl) fun i19 h19 => ?_
  refine spec_bind (nats_vec_at (hs.trans (squared_eq k)) (by omega)) fun i20 h20 => ?_
  refine spec_bind (add_is (n := 652) (by rw [h20, h19, sqAt, y2]; rfl) (by decide)) fun i21 h21 => ?_
  refine spec_bind (Pₘ := fun c => c.val = k.cts) ?_ fun cts p2 => ?_
  · step as ⟨c, hc⟩
    scalar_tac
  refine spec_bind (mul_is (n := 5 * 670400) (by rw [hlines]; rfl) (by decide)) fun i22 h22 => ?_
  refine spec_bind (add_is (n := 8305953) (by omega) (by decide)) fun i23 h23 => spec_bind coordinates_spec fun i24 h24 => ?_
  refine spec_bind (mul_is (n := 3 * 670208) (by rw [h24]; rfl) (by decide)) fun i25 h25 => ?_
  refine spec_bind (add_is (n := 10316577) (by omega) (by decide)) fun i26 h26 => ?_
  refine spec_bind (mul_is (n := 30000 * 238) (by rw [na]; unfold placement.MADE; rfl) (by decide)) fun i27 h27 => ?_
  refine spec_bind (add_is (n := 17456577) (by omega) (by decide)) fun made hmade => ?_
  refine spec_bind (div_is (d := 50000) (by unfold placement.ROOM; rfl) (by decide)) fun units hunits => ?_
  have shown : placesOf k.cts runs.val = shownOf k := shown_eq hk r2 fun y => (r3 y).trans (and_iff_left_of_imp fun ⟨i, _, c, _, _, e⟩ => by omega)
  refine spec_bind (layout_new (ps := pairs'.deref) (runs := runs.deref) p2 ⟨by omega, by omega⟩ (by rw [deref_val]; exact p1)
    (pairs_nodup k) listed.1 (fun r hr => ?_) (by simpa using r2)) ?_
  · obtain ⟨⟨i, hi, e⟩, q⟩ := r1 r (by simpa using hr)
    exact ⟨⟨_, e ▸ square_at hk i hi⟩, q⟩
  rintro L ⟨l1, l2, l3⟩
  rw [deref_val, shown] at l1
  exact (spec_ok _).2 ⟨l1, ⟨l1.cts_eq, l1.pairs_eq, l1.ranges, by rw [l2]; rfl, by rw [l3, hunits, hmade]⟩, rfl, hg, forall₂_sites a1, hc, hm,
    ⟨b1.1.trans (nats_len hm).symm, fun a ha => b1.2 a (nats_len hm ▸ ha)⟩, d1, e1, hfree⟩
end Refine.MoulinBlock.Prog.Pl
