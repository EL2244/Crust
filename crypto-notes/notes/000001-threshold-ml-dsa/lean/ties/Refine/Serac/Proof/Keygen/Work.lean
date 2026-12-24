import Refine.Serac.Proof.Keygen.Parts
import Refine.Serac.Proof.Keygen.Climb
/-! # The other turns, and the work between two rounds -/
noncomputable section
namespace Refine.Serac.Proof.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Wire Public)
open Refine.Serac.Keygen Turn
open Refine.NunatakCores.Keygen (polys image)
open Refine.Mldsa (vq AllRed used IsMatrix)
open Fips204 (Rq ml65 real expandA ntt)
variable {r r' : run.Run} {g : keygen.Keygen} {y : State} {β : Type}

theorem reads_gamma (L) : Reads (gamma L) := (reads_point _).then fun _ => (reads_primes _).then fun _ => (reads_need _).then fun _ => reads_pure _
theorem gamma_bind {L : keygen.program.Layout} {k : List Fp → Turn β} {z} (e : (gamma L >>= k) r = some z) :
    ∃ s x, run.Run.wide r L.gamma = ok s ∧ HoldsP s.val x ∧ x.length = 128 ∧ k x r = some z := by
  obtain ⟨x, e1, e⟩ := (reads_gamma L).bind e
  obtain ⟨s, x, a, b, -, -, e1⟩ := wide_bind e1
  obtain ⟨n, e1⟩ := need_bind e1
  cases pure_some e1
  exact ⟨s, _, a, b, n, e⟩
theorem sums_bind {L : keygen.program.Layout} {k : List Fp → Turn β} {z} (e : (Keygen.sums L >>= k) r = some z) :
    ∃ s x, run.Run.public_wide r L.sums.2 = ok s ∧ HoldsP s.val x ∧ x.length = 2 ∧ k x r = some z := by
  obtain ⟨x, e1, e⟩ := ((reads_told _).then fun _ => (reads_primes _).then fun _ => (reads_need _).then fun _ => reads_pure _).bind e
  obtain ⟨s, x, a, b, -, -, e1⟩ := told_bind e1
  obtain ⟨n, e1⟩ := need_bind e1
  cases pure_some e1
  exact ⟨s, _, a, b, n, e⟩
theorem vec_of {T : Type} {n : Usize} (a : Array T n) : (alloc.slice.Slice.into_vec a.to_slice).val = a.val := by
  simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val]

theorem other_spec {z} (H : Holds g y) (e : otherForms g.layout y r = some z) :
    keygen.Keygen.other_forms g r ⦃ g' r' => Gave r z (.Ok ()) r' (Now g g') ⦄ := by
  have := Keys.gamma_val
  obtain ⟨a, e1, e⟩ := (reads_moved _).bind e
  obtain ⟨x, e2, e⟩ := read_point e
  obtain ⟨u, e3, e⟩ := (reads_residues _).bind e
  obtain ⟨lu, e⟩ := need_bind e
  obtain ⟨s4, G, e4, hG, lG, e⟩ := gamma_bind e
  obtain ⟨r1, -, m, gv, e⟩ := primes_bind e
  cases pure_some e
  obtain ⟨la, sp⟩ := moved_some e1
  obtain ⟨v, d, -, -, rv, rfl⟩ := residues_some e3
  have := hG.length
  unfold keygen.Keygen.other_forms
  refine spec_bind (zeros_spec _) fun rest hr => spec_bind sp fun ev he => ?_
  refine spec_bind (other_loop _ _ ev H.s₁.1 he la (residues_eq e2 d) (by simpa using lu) (by simpa using rv)) fun ⟨t, w⟩ ⟨ht, a1, a2, a3⟩ => ?_
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (Mldsa.vector_ntt_spec _ 5#usize a2) fun s2 ⟨d1, d2, d3⟩ => ?_
  have lr : rest.val.length = 256 := by rw [hr, List.length_replicate]; rfl
  step as ⟨i, hi⟩
  step as ⟨s3, back, h3, l3, hb⟩
  simp only [e4, bind_tc_ok]
  step as ⟨s5, h5, l5⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s3 s5 (by scalar_tac) as ⟨s6, h6⟩
  simp only [Std.uncurry]
  rw [gv (back s6) ?_, bind_tc_ok]
  · subst ht
    exact (spec_ok _).2 ⟨rfl, rfl, m, ⟨H.fixed, H.bits, H.nodes, ⟨d3.1.trans a1, d1, by rw [← deref_val v, ← a3]; exact d2⟩, H.s₂⟩, _, _, _, _, rfl⟩
  · have : (back s6).val = s4.val.tail ++ List.replicate 129 0#u64 := by
      have l4 : (s4.val.drop 1).length = 127 := by rw [List.length_drop]; omega
      have h5 : s5.val = s4.val.drop 1 := h5
      rw [hb, h6, h5, List.setSlice!, l4, lr, List.take_zero, List.nil_append, List.take_of_length_le (l4.trans_le (by norm_num)), hr,
        List.drop_replicate, List.drop_one]
      rfl
    rw [this, ← hG.2]
    exact ⟨fun x hx => (List.mem_append.1 hx).elim (fun c => hG.1 x (List.mem_of_mem_tail c)) ((holdsP_zeros 129).1 x),
      by rw [List.map_append, (holdsP_zeros 129).2, List.map_tail]⟩

theorem masks_spec {z} (H : Holds g y) (e : masks g.layout y r = some z) : keygen.Keygen.masks g r ⦃ a g' r' => Gave r z a r' (Now g g') ⦄ := by
  have cs := consts; have := @usize_big
  obtain ⟨s, u, e1, hu, -, -, e⟩ := told_bind e
  obtain ⟨lu, e⟩ := need_bind e
  unfold keygen.Keygen.masks
  simp only [Std.uncurry, e1, bind_tc_ok]
  refine spec_bind (picked_spec s hu lu) fun tops ht => ?_
  dsimp only at e
  rw [← ht, nats_length] at e
  split
  · rw [if_pos (by scalar_tac)] at e
    cases e
    exact (spec_ok _).2 rfl
  have l2 : 2 ≤ tops.val.length := by scalar_tac
  rw [if_neg (by omega)] at e
  obtain ⟨s3, G, e3, hG, lG, e⟩ := gamma_bind e
  obtain ⟨s7, Y, e7, hY, lY, -, e⟩ := wide_bind e
  obtain ⟨lb, e⟩ := need_bind e
  obtain ⟨r1, -, m, gv, e⟩ := primes_bind e
  cases pure_some e
  have top (i : ℕ) (hi : i < tops.val.length) : (nats tops.val)[i]! = tops.val[i]!.val ∧ tops.val[i]!.val < 12 := by
    have : tops.val[i].val ∈ nats tops.val := List.mem_map_of_mem (List.getElem_mem hi)
    rw [ht] at this
    exact ⟨by rw [nats, map_get _ hi], by rw [getElem!_pos tops.val i hi]; simpa using (List.mem_filter.1 this).1⟩
  have := hG.length; have := hY.length
  step as ⟨i1, h1⟩
  refine spec_bind (zeros_spec _) fun v hv => ?_
  simp only [znew, zread, zmut, bind_tc_ok, vec_at' tops 0#usize (k := 0) rfl (by omega), vec_at' tops 1#usize (k := 1) rfl (by omega), lift,
    alloc.vec.Vec.deref_mut, Std.uncurry,
    e3, e7, slice_at s3 0#usize (by simp; omega), slice_at s7 0#usize (by simp; omega)]
  refine spec_bind (masked_spec _ _ 0#usize _ _ (by rw [deref_val]; exact H.bits) lb (by decide) (top 0 (by omega)).2 
    (by show v.val.length = _; rw [hv, List.length_replicate, h1, cs.1])
    (hG.at _)) fun ⟨a, d⟩ ⟨a1, a2, a3⟩ => ?_
  refine spec_bind (masked_spec _ d 1#usize _ _ (by rw [deref_val]; exact H.bits) lb (by decide) (top 1 (by omega)).2 a2 (hY.at _)) fun ⟨b, d'⟩ ⟨b1, b2, b3⟩ => ?_
  erw [← (top 0 (by omega)).1] at a1 a3
  erw [← (top 1 (by omega)).1] at b1 b3
  have two (v : alloc.vec.Vec U64) (h : v.val = [a, b]) := gv v (by
    rw [h]; exact ⟨by simpa [RedP] using ⟨a1.1, b1.1⟩, by rw [List.map_cons, List.map_cons, a1.2, b1.2]; rfl⟩)
  simp only [Std.uncurry]
  erw [two _ (vec_of _), bind_tc_ok]
  obtain ⟨m0, -⟩ := maskOf_facts lb (show 0 < 2 by norm_num) ((top 0 (by omega)).1 ▸ (top 0 (by omega)).2)
  obtain ⟨m1, -⟩ := maskOf_facts lb (show 1 < 2 by norm_num) ((top 1 (by omega)).1 ▸ (top 1 (by omega)).2)
  refine (spec_ok _).2 ⟨rfl, rfl, m, ⟨H.fixed, ?_, H.nodes, H.s₁, H.s₂⟩, _, _, _, _, rfl⟩
  show HoldsP d'.val (maskOf y.bits 0 _ ++ maskOf y.bits 0 _ ++ maskOf y.bits 1 _ ++ maskOf y.bits 1 _)
  refine holdsP_of (by simp only [List.length_append, b2, m0, m1]) fun j hj => ?_
  simp only [List.length_append, m0, m1] at hj
  have A := a3 j
  have B := b3 j
  simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl] at A B
  rw [two_get (m := 147) (by simp only [List.length_append, m0, m1]), two_get (m := 98) (by simp only [List.length_append, m0]), two_get m0]
  by_cases c : j < 98
  · rw [if_neg (by omega)] at B; rw [if_pos (by omega)] at A
    rw [B, if_pos (by omega), if_pos c]
    split
    · rwa [Nat.mod_eq_of_lt ‹_›] at A
    · rwa [show j - 49 = j % 49 by omega]
  · rw [if_pos (by omega)] at B
    split
    · rwa [show j - 98 = j % 49 by omega]
    · rwa [show j - 147 = j % 49 by omega]

theorem wipe_words (v : alloc.vec.Vec U64) : zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) ⟨v⟩ ⦃ z => z.val.val = [] ⦄ := by
  have each (l : List U64) : ∃ l', zeroize.each (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes).zeroize l = ok l' := by
    induction l with
    | nil => exact ⟨_, rfl⟩
    | cons a l ih => obtain ⟨l', e⟩ := ih; simp only [zeroize.each, e, zeroize.Zeroize.Blanket.zeroize, bind_tc_ok]; exact ⟨_, rfl⟩
  obtain ⟨l, e⟩ := each v.val
  simp only [zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize, alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e, bind_tc_ok, spec_ok]
  rfl
theorem compare_spec {z} (H : Holds g y) (e : compareMasks g.layout y r = some z) :
    keygen.Keygen.compare_masks g r ⦃ g' => Gave r z (.Ok ()) r (Now g g') ⦄ := by
  obtain ⟨s, D, e1, hD, lD, e⟩ := sums_bind e
  obtain ⟨lb, e⟩ := need_bind e
  cases pure_some e
  unfold keygen.Keygen.compare_masks
  simp only [Std.uncurry, e1, bind_tc_ok, zread, lift]
  refine spec_bind (bounds_spec s _ hD lD) fun b hb => spec_bind (leaves_spec _ _ (n := 49) (by simpa using H.bits) (by simp)
    (by simp [H.bits.length, lb]) (by norm_num)) fun n hn => spec_bind (wipe_words _) fun w hw => (spec_ok _).2 ?_
  rw [to_slice_val, hb] at hn
  exact ⟨rfl, rfl, .refl _, ⟨H.fixed, by rw [hw]; exact holdsP_zeros 0, hn, H.s₁, H.s₂⟩, _, _, _, _, rfl⟩

theorem public_spec {z} (H : Holds g y) (e : publicKey g.layout y r = some z) :
    keygen.Keygen.public_key g r ⦃ a r' => Gave r z a r' fun _ => True ⦄ := by
  have := @usize_big
  obtain ⟨ρ, e1, e⟩ := (reads_seed _).bind e
  obtain ⟨s, e2, sp⟩ := seed_some e1
  unfold keygen.Keygen.public_key
  rw [e2, bind_tc_ok]
  refine spec_bind sp fun a ha => spec_bind (Mldsa.try_expand_a_spec .MlDsa65 a) fun ⟨A, b⟩ ⟨_, m2, m1⟩ => ?_
  subst ha
  replace m2 : b = true ↔ (expandA ml65 real used (bytes a.val)).isSome := m2
  replace m1 : ∀ M ∈ expandA ml65 real used (bytes a.val), IsMatrix A M := m1
  rcases hM : expandA ml65 real used (bytes a.val) with _ | M <;> rw [hM] at e m1 m2
  · obtain rfl : b = false := by simpa using m2
    cases e
    simp only [Std.uncurry_apply_pair, Bool.false_eq_true, if_false, spec_ok]
    rfl
  obtain rfl : b = true := by simpa using m2
  replace m1 := m1 _ rfl
  replace e : inRuns g.layout.t.val (image M y.s₁ y.s₂) giveResidues r = some z := e
  simp only [Std.uncurry_apply_pair, if_true]
  step as ⟨s2, back, h2, hback⟩
  refine spec_bind (Mldsa.times_ntt_spec (k := 6) (l := 5) A _ _ s2 m1 (by rw [deref_val]; exact H.s₁.2.1) (by simp [h2])) fun s3 ⟨c1, c2, c3⟩ => ?_
  have l3 : s3.val.length = 6 := by rw [c3.1, h2]; simp
  have e3 : (back s3).val = s3.val := by rw [hback]; exact Array.from_slice_val _ _ l3
  refine spec_bind (key_loop _ (back s3) H.s₂.2.1 (e3 ▸ c1)) fun t ⟨d1, d2⟩ => ?_
  rw [e3, c2, deref_val, H.s₁.2.2, H.s₂.2.2] at d2
  have lt : (t.val.flatMap (·.val)).length = 1536 := by rw [NunatakCores.Proof.Values.flat_length]; simp
  simp only [lift, bind_tc_ok]
  refine spec_bind (NunatakCores.Proof.Values.flattened _ (by rw [to_slice_val, lt]; omega)) fun s6 h6 => ?_
  rw [to_slice_val] at h6
  refine spec_bind (in_runs_spec (z := z) _ s6 (h6 ▸ d1) (by rw [h6, lt]; norm_num) (by rw [h6, d2, deref_val]; exact e)) fun r1 ⟨h, m⟩ => ?_
  subst h
  exact spec_bind (Mldsa.zeroize_polys_spec t) fun _ _ => (spec_ok _).2 ⟨rfl, rfl, m, trivial⟩

theorem inside_spec (L : keygen.program.Layout) (s : Slice U64) {x z} (h : HoldsP s.val x) (e : inside L x r = some z) :
    keygen.inside r L s ⦃ r' => z = (.ok (), r') ⦄ := by
  obtain ⟨d, D, e1, hD, lD, e⟩ := sums_bind e
  obtain ⟨lx, e⟩ := need_bind e
  rw [forM_fold] at e
  obtain ⟨_, r', rfl⟩ := Calm.foldlM (fun _ _ => calm_givePrimes _ _) _ _ _ e
  have := h.length; have := hD.length
  unfold keygen.inside keygen.inside_loop
  refine loop_calm _ _ _ (fun _ (x : run.Run) _ c => x = c ∧ Moved r c) _ _ _ _ (by simp) e ⟨rfl, .refl _⟩ ?_ ?_
  · rintro i k it it' c _ _ j _ c₁ hi hj en ⟨rfl, m⟩ e
    obtain rfl : k = i.val := by simpa using hi.symm
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    rw [List.getElem_range] at e
    have hk : i.val < 2 := by simpa using hk
    simp only [keygen.inside_loop.body, en, bind_tc_ok, Std.uncurry, m.told, e1, slice_at d i (by omega), arr_at (n := 2#usize) L.inside i _ rfl hk, lift]
    refine spec_bind (caps_at i hk) fun cp hc => spec_bind (ends_spec _ cp (hD.at _) hc (cap_lt hk)) fun a ⟨u, v, w, ea, _, _, hw⟩ => ?_
    rw [arr_at (n := 3#usize) a 2#usize 2 rfl (by decide), ea, bind_tc_ok]
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    refine spec_bind (subP' (h4 ▸ h.at _) (h7 ▸ h.at _)) fun i8 h8 => spec_bind (addP' h8 hw) fun i9 h9 => ?_
    rw [h3, h6, h5] at h9
    rw [give_primes_eq e _ (by rw [vec_of]; simpa [RedP, Array.make] using h9.1) (by rw [vec_of]; simpa [Array.make] using h9.2), bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, m.trans (give_moved e).2⟩
  · rintro it it' c en ⟨rfl, m⟩
    simp only [keygen.inside_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl⟩

/-- The end of work: a level of the tree, and what its roots give. -/
def climbing (L : keygen.program.Layout) (d : ℕ) (y : State) : Turn State := do
  let a ← (if d < 7 then climb L.trees.val[0]! 12 9 y.nodes else climb L.trees.val[1]! 4 49 y.nodes)
  a.2.forM fun roots => if d < 7 then givePrimes L.under.1 roots else inside L roots
  pure { y with nodes := a.1 }
theorem climb_spec {z} (H : Holds g y) (e : climbing g.layout r.done.val y r = some z) :
    keygen.Keygen.climb g r ⦃ g' r' => ∃ y', z = (.ok y', r') ∧ Now g g' y' ⦄ := by
  have tr := H.fixed.2.2.1.trees
  obtain ⟨t0, t1, et⟩ := List.length_eq_two.1 (show g.layout.trees.val.length = 2 from g.layout.trees.property)
  simp only [et, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at tr
  have roots {n x} (h : IsNodes n x) : HoldsP n.below.val.val (x.flatMap (·.map (·.1))) := by rw [List.flatMap_def, ← List.map_flatten]; exact h.2.1
  unfold keygen.Keygen.climb
  unfold climbing at e
  simp only [run.Run.impl.done, Scripts.OnKeys.sums_eq, bind_tc_ok, arr_at (n := 2#usize) _ 0#usize 0 rfl (by decide),
    arr_at (n := 2#usize) _ 1#usize 1 rfl (by decide), keygen.compare.Nodes.roots, zread]
  simp only [et, List.getElem!_cons_zero, List.getElem!_cons_succ] at e ⊢
  split
  · have c : r.done.val < 7 := by scalar_tac
    simp only [if_pos c] at e
    rcases bind_some e with ⟨_, _, e1, rfl⟩ | ⟨a, s, e1, e⟩ <;>
      refine spec_bind (step_spec t0 H.nodes (by norm_num) (by norm_num) (by omega) (by rw [tr.1.2]; decide) e1) fun ⟨b, n, r1⟩ ⟨x, o, h, hn, _, ho⟩ => ?_ <;>
      cases h
    subst ho
    cases b
    · cases pure_some e
      exact (spec_ok _).2 ⟨_, rfl, ⟨H.fixed, H.bits, hn, H.s₁, H.s₂⟩, _, _, _, _, rfl⟩
    · obtain ⟨r2, -, -, gv, e⟩ := primes_bind e
      cases pure_some e
      simp only [Std.uncurry, if_true]
      refine spec_bind (to_vec' _ (fun _ => rfl) _) fun v hv => ?_
      rw [gv v (by rw [hv, deref_val]; exact roots hn), bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ⟨H.fixed, H.bits, hn, H.s₁, H.s₂⟩, _, _, _, _, rfl⟩
  · have c : ¬ r.done.val < 7 := by scalar_tac
    simp only [if_neg c] at e
    rcases bind_some e with ⟨_, _, e1, rfl⟩ | ⟨a, s, e1, e⟩ <;>
      refine spec_bind (step_spec t1 H.nodes (by norm_num) (by norm_num) (by omega) (by rw [tr.2.2]; decide) e1) fun ⟨b, n, r1⟩ ⟨x, o, h, hn, _, ho⟩ => ?_ <;>
      cases h
    subst ho
    cases b
    · cases pure_some e
      exact (spec_ok _).2 ⟨_, rfl, ⟨H.fixed, H.bits, hn, H.s₁, H.s₂⟩, _, _, _, _, rfl⟩
    · simp only [Std.uncurry, if_true]
      rcases bind_some e with ⟨_, _, e2, rfl⟩ | ⟨_, _, e2, e⟩ <;>
        refine spec_bind (inside_spec _ _ (by rw [deref_val]; exact roots hn) e2) fun r2 h => ?_ <;> cases h
      cases pure_some e
      exact (spec_ok _).2 ⟨_, rfl, ⟨H.fixed, H.bits, hn, H.s₁, H.s₂⟩, _, _, _, _, rfl⟩

end Refine.Serac.Proof.Keygen
