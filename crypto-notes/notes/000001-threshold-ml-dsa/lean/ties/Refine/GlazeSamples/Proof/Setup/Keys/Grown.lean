import Refine.GlazeSamples.Proof.Setup.Keys.Small
/-! # The sums over all leaves of a tree, and the bytes of differences -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Keys.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Glaze (Runs strs text)
open GlazeJoined (cut)
open GlazeLasting (IsPrefix)
open GlazeLasting.Setup (Ask)
open GlazeLasting.Setup.Turns (back_val clone32 copied copy_ok filled slice_range vec_mut zd zm zn)
open GlazeLasting.Trees (Grown IsNames title)
open MoulinUnaided.Ring (big big_sub wrap_eq)
open moulin_mpc.ring.int192 (I192)
open _root_.Refine.GlazeSamples.Tags (All Holds all_replicate columns_eq room sec_deref sec_mut sec_new)
open _root_.Refine.GlazeSamples.Leaves.Own (add32 mul32 sub32)
open _root_.Refine.GlazeSamples.Tie (Residues)
variable {s : setup.shape.Shape}

theorem numbered (hs : s.form = params.Form.SAMPLES) (t c n : Usize) (d : Std.Array Usize 2#usize) (hc : c.val < 20) (hn : n.val ≤ 64)
    (hd : Array.index_usize d t ⦃ b => b.val = depth t.val ⦄) :
    setup.keys.grown_loop ⟨0#usize, n⟩ s.form s.threshold s.parties t c d (alloc.vec.Vec.new U64) (alloc.vec.Vec.new _) ⦃ r =>
      All r.1.val n.val (fun y x => x.val = title c.val (depth t.val) y) ∧ All r.2.val n.val fun y a => ∃ z : I32, a.val = [1#i32, z] ∧ z.val = y + least t.val ⦄ := by
  have := room; have := depth_le t.val; have := least_le t.val
  unfold setup.keys.grown_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U64 × alloc.vec.Vec (Std.Array I32 2#usize)) => All r.1.val k (fun y x => x.val = title c.val (depth t.val) y) ∧
    All r.2.val k fun y a => ∃ z : I32, a.val = [1#i32, z] ∧ z.val = y + least t.val) _ _ _ _ (by simp) ⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩⟩ ?_ ?_
  · rintro y it it' ⟨u, w⟩ hy e ⟨h1, h2⟩
    have := h1.1; have := h2.1
    dsimp only at *
    simp only [setup.keys.grown_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    have cy : (UScalar.cast .U64 y).val = y.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)
    have iy : (UScalar.hcast .I32 y).val = y.val := by rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
    refine spec_bind hd fun b hb => spec_bind (name_spec c b _ (by omega) (by omega) (by omega)) fun x hx => ?_
    step as ⟨u', hu⟩
    refine spec_bind (offset_spec (s := ⟨s.form, s.threshold, s.parties⟩) hs t) fun o ho => ?_
    step as ⟨z, hz⟩; step as ⟨w', hw⟩
    exact ⟨_, rfl, hu ▸ h1.push (by rw [hx, hb, cy]), hw ▸ h2.push ⟨z, Array.make_val .., by omega⟩⟩
  · rintro it it' ⟨u, w⟩ e h
    simp only [setup.keys.grown_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem summed_by {x} {v r v' r' : ℕ → ℤ} (h : Leaves.SumsAre x ((List.range 9984).map v) ((List.range 4).map r)) (e1 : ∀ i, v i = v' i) (e2 : ∀ m, r m = r' m) :
    Summed x v' r' := funext e1 ▸ funext e2 ▸ summed_of h
theorem two_shl (b : Usize) (h : b.val ≤ 6) : 1#usize <<< b ⦃ r => r.val = 2 ^ b.val ⦄ := by
  have : 2 ^ b.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) h
  have : b.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_eq_of_lt (by have := room; have : Usize.size = Usize.max + 1 := by rw [Usize.max_succ_eq_pow]; simp [Usize.size, Usize.numBits]
                             omega)
variable [Ext] [T : GlazeLasting.Trees.Laws] {G : Grown} [R : GlazeLasting.Trees.Grows G] [L : Leaves.Laws]
theorem grown_spec (hs : s.form = params.Form.SAMPLES) (sid) (j h x : Usize) (hx : x.val < 40) (root : Std.Array U8 32#usize) :
    setup.keys.grown s sid (Array.make 2#usize [j, h]) x root ⦃ r =>
      let f := leaf (bytes sid.val) j.val h.val x.val (G.leaves (names (bytes sid.val) j.val h.val (x.val / 20)) (depth (x.val / 20)) (x.val % 20) (bytes root.val)) 0
      ∃ a b, r.val = [a, b] ∧ Summed a (vector x.val f 1) (residue x.val f 1) ∧
        Summed b (vector x.val f (· + least (x.val / 20))) (residue x.val f (· + least (x.val / 20))) ⦄ := by
  unfold setup.keys.grown
  simp only [columns_eq]
  step as ⟨j', hj⟩; step as ⟨h', hh⟩; step as ⟨t, ht⟩; step as ⟨c, hc⟩
  obtain rfl : j' = j := by simpa [Array.make] using hj
  obtain rfl : h' = h := by simpa [Array.make] using hh
  have ht : t.val = x.val / 20 := ht
  have hc : c.val = x.val % 20 := hc
  have dl := depth_le t.val; have ll := least_le t.val
  rw [← ht, ← hc]
  refine spec_bind (hs ▸ depths_spec) fun d hd => ?_
  have hd := hd t (by omega)
  obtain ⟨u, eu, hu⟩ := spec_imp_exists (uses_spec t (by omega))
  obtain ⟨b, eb, hb⟩ := spec_imp_exists hd
  simp only [eu, eb, bind_tc_ok]
  refine spec_bind (T.names sid j' h' u) fun n hn => spec_bind (R.leaves n _ b c root hn (by omega) (by omega) (by omega)) fun nodes ⟨n1, n2⟩ =>
    spec_bind L.empty fun s0 _ => spec_bind L.empty fun s1 _ => spec_bind (two_shl b (by omega)) fun m hm => ?_
  have : 2 ^ b.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine spec_bind (numbered hs t c m d (by omega) (by omega) hd) ?_
  rintro ⟨nm, w⟩ ⟨h1, h2⟩
  have l1 := h1.1; have l2 := h2.1
  dsimp only at h1 h2 l1 l2
  simp only [uncurry_apply_pair, sec_deref, bind_tc_ok]
  refine spec_bind (L.label sid j' h' u) fun p hp => spec_bind (hs ▸ Shape.Own.long_spec) fun k hk => ?_
  refine spec_mono (L.sums _ _ _ k _ hp (by simp) (by omega) (by simp [Slice.length, deref_val]; omega) (by simp only [Slice.length, deref_val]; omega)
    (by simp only [Slice.length, deref_val]; omega) fun a ha z hz => ?_) fun r hr => ?_
  · rw [deref_val] at ha
    obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨v, e, q⟩ := h2.2 y hy
    rw [e] at hz
    rcases List.mem_pair.1 hz with rfl | rfl
    · decide
    · rw [q, abs_le]; omega
  have en : nats nm.val = listOf (2 ^ depth t.val) fun y => title c.val (depth t.val) (y ^^^ 0) :=
    List.ext_getElem (by simp [nats, listOf, l1, hm, hb]) fun i i1 i2 => by simpa [nats, listOf] using h1.2 i (by simpa [nats] using i1)
  simp only [deref_val, Slice.length, n1, en, hk, l1, hm, hb, hu] at hr
  have w0 (y) (hy : y ∈ range (2 ^ depth t.val)) : (w.val[y]!.val[0]!).val = (1 : ℕ → ℤ) y ∧ (w.val[y]!.val[1]!).val = y + least t.val := by
    have hy : y < w.val.length := by rw [l2, hm, hb]; exact mem_range.1 hy
    obtain ⟨v, e, q⟩ := h2.2 y hy
    rw [getElem!_pos w.val y hy, e]; exact ⟨rfl, q⟩
  obtain ⟨a, c', e⟩ : ∃ a b, r.val = [a, b] := List.length_eq_two.1 (by simp)
  have q0 := hr 0 a (by rw [e]; rfl)
  have q1 := hr 1 c' (by rw [e]; rfl)
  refine ⟨a, c', e, summed_by q0 ?_ ?_, summed_by q1 ?_ ?_⟩ <;> intro i
  · unfold vector leaf names; rw [← ht, ← hc]; exact sum_congr rfl fun y m => by rw [(w0 y m).1]
  · unfold residue leaf names; rw [← ht, ← hc]; exact congrArg (· % (Q2 : ℤ)) (sum_congr rfl fun y m => by rw [(w0 y m).1])
  · unfold vector leaf names; rw [← ht, ← hc]; exact sum_congr rfl fun y m => by rw [(w0 y m).2]
  · unfold residue leaf names; rw [← ht, ← hc]; exact congrArg (· % (Q2 : ℤ)) (sum_congr rfl fun y m => by rw [(w0 y m).2])

end Refine.GlazeSamples.Keys.Own
