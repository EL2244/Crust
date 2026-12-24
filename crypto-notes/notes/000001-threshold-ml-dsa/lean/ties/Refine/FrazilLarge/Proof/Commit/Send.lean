import Refine.FrazilLarge.Proof.Commit.Image
import Refine.FrazilLarge.Proof.Keys.Seen
import Refine.Frazil.Proof.Commit.Send
/-! # A preparer's Commit -/
noncomputable section
namespace Refine.FrazilLarge.Commit
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share)
open frazil_large.items (Order Nonces)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.SeedEngine.Proof Refine.LargeEngine.Proof
open Refine.Frazil (Heads)
open Refine.Frazil.Proof.Commit (Pads Low low_of q_pos top_lt foldlM_concat foldlM_prefix)

theorem tops_spec (x : Slice U32) (r : Usize) (hr : r.val ≤ 13) (hx : ∀ y ∈ nats x.val, y < q) :
    commit.tops x r ⦃ y => nats y.val = (nats x.val).map (top r.val) ⦄ := by
  have : commit.tops = frazil.commit.tops := by
    funext x r
    unfold commit.tops frazil.commit.tops commit.tops_loop frazil.commit.tops_loop commit.tops_loop.body
      frazil.commit.tops_loop.body commit.OVER frazil.commit.OVER
    rfl
  exact this ▸ Frazil.Proof.Commit.tops_spec x r hr hx
theorem seed_spec (sh : Share) (fresh : Array U8 48#usize) (γ : Digest) (a : Usize) :
    commit.seed sh fresh γ a ⦃ r => bytes r.val.val = noiseSeed sh (bytes fresh.val) (bytes γ.val) a.val ⦄ := by
  unfold commit.seed
  simp only [lift, bind_tc_ok, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index]
  refine spec_bind (digest_spec "frazil-large/noise" _ ⟨by decide +kernel, by decide +kernel⟩) fun r hr => (spec_ok _).2 ?_
  rw [hr, noiseSeed, ← Frazil.Proof.cast8, ← Frazil.Proof.cast16]
  simp [joined, parts, Array.make]
instance : Inhabited commit.Weights := ⟨⟨default, default⟩⟩
/-- What all attempts of a batch read. -/
structure Ready (sh : Share) (p : Profile) (o : Order) (j : ℕ) (x : Nonces) (w : Array commit.Weights 2#usize) : Prop where
  group : FitGroup sh.group
  row : Seated p
  me : j < p.terms.n.val
  order : Bounded o ∧ Attempts o
  nonces : FitNonces p o x
  weights : ∀ a < 2, HasWeights p a j p.terms.n.val (w.val[a]!).ring.val (w.val[a]!).residues.val
theorem Ready.inputs {sh p o j x w} (h : Ready sh p o j x w) {attempt a wire} (ht : attempt < o.count.val) (ha : a < 2)
    (hw : IsWire sh.group p x attempt a wire) : Inputs sh.group p j x attempt a w.val[a]! wire := by
  have V := h.row.values
  have e := h.nonces.fold
  refine ⟨h.row, h.me, ha, ht.trans_le (h.order.1.count_le.2 h.order.2.1), e ▸ foldOf_cases p o, ?_, ⟨h.nonces.x.holds, h.nonces.x.planes, ?_⟩,
    h.weights a ha, hw⟩
  · rw [e]
    by_cases c : foldOf p o = 1
    · rw [c, Nat.mul_one]; exact Nat.mod_lt _ (by omega)
    · exact (Nat.mul_le_mul_right _ ((Nat.succ_le_succ (Nat.mod_le ..)).trans ht)).trans ((Nat.mul_comm ..).trans_le (foldOf_room p o c).2)
  · rw [h.nonces.x.count, e, Nat.mul_comm]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul (by omega)).2 (ht.trans_le (h.row.sets_room o).1)))

variable [X : frazil.Ext]
theorem both_spec {o t h u} (hX : Real X) (sh : Share) (p : Profile) (j : Usize) (x : Nonces) (a : Usize) (w : Array commit.Weights 2#usize)
    (seed : Digest) (pads : Slice mldsa.keccak.Stream) (l : Slice U32) (out : alloc.vec.Vec U8) (hR : Ready sh p o j.val x w) (ha : a.val < o.count.val)
    (hp : Pads pads.val p.terms.n.val t h) (ll : l.val.length = 3072) (low : Low l.val) (ho : out.val.length < 2 ^ 55)
    (e : attemptMessage sh.group p j.val t x a.val (bytes seed.val) h = some u) :
    commit.both (sh, p, j) (x, a) (w, seed) pads l out ⦃ pads' l' out' => Pads pads'.val p.terms.n.val t u.2 ∧ Low l'.val ∧ l'.val.length = 3072 ∧
      bytes out'.val = bytes out.val ++ u.1 ∧ u.1.length = commitBytes p a.val j.val ⦄ := by
  have : Fact Words64 := ⟨hX.words⟩
  have row := hR.row
  have dg := (sizes row).digits
  have big := LargeEngine.Calls.wide
  have B := row.bundles_le
  have small := hR.order.1.count_le.1
  have hm := hR.nonces.mu
  have lm : x.mu.data.val.length = o.count.val * bundles p := (hm.length_of_ne nofun).trans (Nat.one_mul _)
  have room : bundles p * (a.val + 1) ≤ o.count.val * bundles p := (Nat.mul_comm ..).trans_le (Nat.mul_le_mul_right _ ha)
  have most : o.count.val * bundles p ≤ 576 * 1280 := Nat.mul_le_mul small B.2.1
  have split : bundles p * (a.val + 1) = _ := Nat.mul_succ ..
  obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨b, eb, hb⟩ := spec_imp_exists ((parts_holds hX.words).2.2 p row).2.2.2.2.2.1
  unfold commit.both
  simp only [eb, bind_tc_ok, uncurry_apply_pair]
  have : b.val * a.val ≤ 576 * 1280 := by rw [hb]; omega
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  have : b.val * i3.val ≤ 576 * 1280 := by rw [hb, h3]; omega
  step as ⟨i4, h4⟩
  rw [hb] at h1
  rw [hb, h3] at h4
  step as ⟨mu, emu, lmu⟩
  have wire : IsWire sh.group p x a.val 0 mu.val := by
    have lmu : mu.val.length = bundles p := by have : mu.val.length = i4.val - i1.val := lmu; omega
    refine ⟨low_of fun c hc => ?_, lmu, fun k hk => ?_⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      exact hm.below nofun d (List.mem_of_mem_drop (List.mem_of_mem_take (emu ▸ hd)))
    · rw [bundle, hm.word nofun 0 (by omega), Int.cast_natCast, Nat.zero_mul, Nat.zero_add, ← h1, emu]
      congr 2
      simp_lists
  refine spec_bind (turns_spec p row) fun T hT => ?_
  refine spec_bind (image_spec sh.group T mu l hR.group row hT wire ll low) fun l' hl' => ?_
  rw [Gr.aget w 0#usize (by simp), Gr.aget w 1#usize (by simp), bind_tc_ok]
  refine spec_bind (terms_spec (u := y) hX p j x a 0#usize _ mu seed pads (hR.inputs ha (by simp) wire) hp hy) fun ⟨wide, pads1⟩ ⟨w1, w2, w3, w4⟩ => ?_
  simp only [bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (terms_spec (u := z) hX p j x a 1#usize _ l' seed pads1 (hR.inputs ha (by simp) hl') w2 hz) fun ⟨narrow, pads2⟩ ⟨n1, n2, n3, n4⟩ => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok,
    alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (tops_spec _ _ dg.2 (n1 ▸ n3)) fun s es => ?_
  have es : nats s.val = z.1.map (top p.digits.val) := by rw [es]; exact congrArg _ n1
  have h0 : _ ≤ 1280 := sent_le (p := p) (a := 0) (x := a.val) (j := j.val)
  have h1 : _ ≤ 1536 := sent_le (p := p) (a := 1) (x := a.val) (j := j.val)
  have w4 : y.1.length = (sentPlaces p 0 a.val j.val).length := w4
  have n4 : z.1.length = (sentPlaces p 1 a.val j.val).length := n4
  have plen (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := by simp [pack]
  have tops : ∀ c ∈ s.val, c.val < 2 ^ p.digits.val := fun c hc => by
    have hc : c.val ∈ nats s.val := List.mem_map_of_mem hc
    rw [es] at hc
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
    exact e ▸ top_lt (n3 d hd)
  have ls : s.val.length ≤ 1536 := by rw [← nats_length, es, List.length_map]; omega
  step
  step
  refine spec_bind (put_values_spec hX.words out _ 23#usize (by omega) (by rw [deref_val, ← nats_length, w1]; omega) (by simp) fun c hc => ?_)
    fun v hv => ?_
  · rw [deref_val] at hc
    exact (w3 _ (w1 ▸ List.mem_map_of_mem hc)).trans (by decide)
  rw [deref_val, w1] at hv
  have lv := congrArg List.length hv
  rw [List.length_append, bytes_length, bytes_length, plen] at lv
  have lv : v.val.length = out.val.length + (y.1.length * 23 + 7) / 8 := lv
  refine spec_bind (put_values_spec hX.words v _ p.digits (by omega) (by rw [deref_val, vec_mk_val]; omega) (by omega)
    (by rwa [deref_val, vec_mk_val])) fun v' hv' => ?_
  have hv' : bytes v'.val = bytes v.val ++ pack p.digits.val (nats s.val) := by simpa only [deref_val, vec_mk_val] using hv'
  rw [es, hv, List.append_assoc] at hv'
  exact (spec_ok _).2 ⟨n2, hl'.1, hl'.2.1, hv', by rw [List.length_append, plen, plen, List.length_map, w4, n4, commitBytes, wideBytes]⟩

theorem all_spec {o t u} (hX : Real X) (sh : Share) (p : Profile) (j : Usize) (γ : Digest) (x : Nonces) (w : Array commit.Weights 2#usize)
    (fresh : Array U8 48#usize) (pads : Slice mldsa.keccak.Stream) (l : Slice U32) (out : alloc.vec.Vec U8) (hR : Ready sh p o j.val x w)
    (hp : Pads pads.val p.terms.n.val t fun _ => 0) (ll : l.val.length = 3072) (low : Low l.val) (ho : out.val.length < 2 ^ 50)
    (e : ((List.range o.count.val).foldlM (init := (([] : Bytes), (fun _ => 0 : Heads))) fun s a =>
      (attemptMessage sh.group p j.val t x a (noiseSeed sh (bytes fresh.val) (bytes γ.val) a) s.2).map fun r => (s.1 ++ r.1, r.2)) = some u) :
    commit.all (sh, p, j) (γ, x, o.count) (w, fresh) pads l out ⦃ _ _ r => bytes r.val = bytes out.val ++ u.1 ∧
      u.1.length = ∑ a ∈ Finset.range o.count.val, commitBytes p a j.val ⦄ := by
  set f := fun (s : Bytes × Heads) (a : ℕ) =>
    (attemptMessage sh.group p j.val t x a (noiseSeed sh (bytes fresh.val) (bytes γ.val) a) s.2).map fun r => (s.1 ++ r.1, r.2) with hf
  have small := hR.order.1.count_le.1
  unfold commit.all commit.all_loop
  refine index_loop _ (fun k (s : Slice mldsa.keccak.Stream × Slice U32 × alloc.vec.Vec U8) => ∃ y,
    (List.range k).foldlM f ([], fun _ => 0) = some y ∧ Pads s.1.val p.terms.n.val t y.2 ∧ (Low s.2.1.val ∧ s.2.1.val.length = 3072) ∧
    bytes s.2.2.val = bytes out.val ++ y.1 ∧ y.1.length = ∑ a ∈ Finset.range k, commitBytes p a j.val ∧ y.1.length ≤ k * 2 ^ 13) _ _ _ _ (by simp)
    ⟨_, rfl, hp, ⟨low, ll⟩, by simp, rfl, le_rfl⟩ ?_ ?_
  · rintro k it it' ⟨s, d, v⟩ hk nx ⟨y, hy, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3
    obtain ⟨y', hy'⟩ := foldlM_prefix (l := List.range (k.val + 1)) (by
      rw [show o.count.val = k.val + 1 + (o.count.val - (k.val + 1)) by omega, List.range_add (n := k.val + 1)]; exact List.prefix_append ..) e
    have step' := hy'
    rw [List.range_succ, foldlM_concat, hy, Option.bind_some] at step'
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 step'
    simp only [commit.all_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (seed_spec sh fresh γ k) fun seed hseed => ?_
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    have lo := congrArg List.length h3
    rw [List.length_append, bytes_length, bytes_length] at lo
    refine spec_bind (both_spec (u := r) hX sh p j x k w _ s d v hR hk h1 h2.2 h2.1 (by omega) (by rw [hseed]; exact hr))
      fun ⟨s', d', v'⟩ ⟨g1, g2, g2', g3, g4⟩ => (spec_ok _).2 ⟨_, rfl, _, hy', g1, ⟨g2, g2'⟩, by rw [g3, h3, List.append_assoc], ?_, ?_⟩
    · rw [List.length_append, Finset.sum_range_succ, h4, g4]
    · have := commitBytes_lt (sizes hR.row) k.val j.val
      rw [List.length_append, g4]; omega
  · rintro it it' ⟨s, d, v⟩ nx ⟨y, hy, -, -, h3, h4, -⟩
    obtain rfl := Option.some.inj (hy.symm.trans e)
    simp only [commit.all_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h3, h4⟩

theorem commits : Commits := by
  intro hX
  have : Fact Words64 := ⟨hX.words⟩
  refine ⟨sent_bytes_spec, fun sh p o layer γ x fresh out b hs part bounded attempts hx hl ho hb => ?_⟩
  have row : Seated p := ⟨_, hs.group.row, part⟩
  have facts := part_facts hs.group.row part
  unfold commit.send
  refine spec_bind (((parts_holds hX.words).2.2 p row).2.1 sh.me) fun r hr => ?_
  rw [commitMessage, ← hr] at hb
  rw [← hr]
  rcases r with _ | j
  · obtain rfl := Option.some.inj hb
    exact (spec_ok _).2 ⟨by simp, nofun⟩
  have hj := (rankOf_some hr.symm).1
  obtain ⟨u, e, rfl⟩ := Option.map_eq_some_iff.1 hb
  refine spec_bind (streams_spec sh p layer γ facts.1.n (hl ▸ facts.2)) fun pads hp => ?_
  refine spec_bind (weights_spec p 0#usize j row (by simp) hj) fun w0 h0 => ?_
  refine spec_bind (weights_spec p 1#usize j row (by simp) hj) fun w1 h1 => ?_
  rw [show Array.index_usize profile.PLACES 1#usize = ok 1536#usize by unfold profile.PLACES; rfl, bind_tc_ok]
  step as ⟨n, hn⟩
  step as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (all_spec (u := u) hX sh p j γ x _ fresh _ _ out ⟨hs.group, row, hj, ⟨bounded, attempts⟩, hx, fun a ha => ?_⟩ hp
    (by show v.val.length = _; rw [hv, List.length_replicate, hn]) (low_of fun c hc => ?_) ho e) fun ⟨_, _, r⟩ h => (spec_ok _).2 ⟨h.1, ?_⟩
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    exacts [h0, h1]
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    replace hd : d ∈ v.val := hd
    rw [hv] at hd
    rw [List.eq_of_mem_replicate hd]; exact q_pos
  · rintro _ ⟨⟩; exact h.2

end Refine.FrazilLarge.Commit
