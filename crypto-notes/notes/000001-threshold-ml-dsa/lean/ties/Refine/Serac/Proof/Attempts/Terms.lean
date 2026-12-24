import Refine.Serac.Proof.Attempts.Term
import Refine.SeedEngine.Proof.Fq
/-! # The terms of a signer -/
noncomputable section
namespace Refine.Serac.Proof.Step
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.NunatakCores (Cores block chain lines runs pairs placesIn groupsIn inSlot size keeps deg lists slotF place byPlace)
open Refine.NunatakCores.Proof hiding bind_ok
open Refine.NunatakCores.Prep (Mat times plus minus scaled asQ sixteenth toSlot fromSlot placed weighed lineSums HoldsQ HoldsN HoldPlanes chunk
  rankOf polysAt At Left BitOf nats_get red_get map_res_get mulA)
open nunatak_cores.layout (Origin Fresh Slot)
open Turn Attempts
open Refine.NunatakCores.Prep (weighed_le weighed_length weighed_nil nats_fromSlot fromSlot_all fromSlot_length times_get times_length plus_get minus_get
  scaled_get take_succ')
variable {r r' : run.Run} {c : nunatak_cores.profile.Profile}

theorem le_one (l : List Bool) (i : ℕ) : (l.map Bool.toNat)[i]! ≤ 1 :=
  NunatakCores.Prep.getD_prop (P := (· ≤ 1)) (Nat.zero_le _) (fun a ha => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact Bool.toNat_le _) i
/-- One more plane of at most four. -/
theorem add_row (W : Words64) {n : ℕ} {rows : List (List ℕ)} (v : Slice U32) (w : Slice U64) (g : U32) (hv : nats v.val = weighed 1 rows (List.replicate n 0))
    (hw : n ≤ 64 * w.val.length) (hn : n < 2 ^ 32) (hg : g.val = 2 ^ rows.length) (hr : ∀ r ∈ rows, ∀ i : ℕ, r[i]! ≤ 1) (h4 : rows.length < 4) :
    nunatak_cores.values.add_plane v w g ⦃ x => nats x.val = weighed 1 (rows ++ [((List.range n).map (bit w.val)).map Bool.toNat]) (List.replicate n 0) ⦄ := by
  have lv : v.val.length = n := by simpa [weighed, nats] using congrArg List.length hv
  refine spec_mono (add_plane_spec W v w g (by omega) (by omega)) fun x e => ?_
  rw [e, hv, hg]
  refine List.ext_getElem (by simp [weighed]) fun i h1 h2 => ?_
  have hi : i < n := by simpa [weighed] using h2
  have b := weighed_le (c := 1) (m := 0) (rows := rows ++ [((List.range n).map (bit w.val)).map Bool.toNat]) (a := List.replicate n 0) (fun r hr' => by
    rcases List.mem_append.1 hr' with h | h
    · exact hr r h
    · rw [List.mem_singleton.1 h]; exact le_one _) (by simp) _ (List.getElem_mem h2)
  have p : 2 ^ (rows.length + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) h4
  have e' : (((List.range n).map (bit w.val)).map Bool.toNat)[i]! = (bit w.val i).toNat := by simp [hi]
  simp only [weighed, List.getElem_mapIdx, List.mapIdx_append, List.sum_append, List.mapIdx_cons, List.mapIdx_nil, List.sum_cons, List.sum_nil,
    List.length_append, List.length_singleton, Nat.zero_add, Nat.add_zero, e', one_mul] at b ⊢
  omega

/-- The step of terms for one slot. -/
def dithered (c : nunatak_cores.profile.Profile) (l : List Bool) (j : ℕ) (all : List ℕ) (x : Slot × ℕ) : Turn (List ℕ) := do
  let digits ← (List.range 4).mapM fun e => do (·.map Bool.toNat) <$> clear (← value x.1.dithers.val[4 * j + e]!)
  need (∀ v ∈ digits, v.length = lanes c l x.2)
  need ((← value x.1.dithers.val[0]!).2 = lanes c l x.2)
  pure (fromSlot c (block c) x.2 (weighed 1 digits (List.replicate (lanes c l x.2) 0)) all)
theorem reads_digit (w : Wire) : Reads (do (·.map Bool.toNat) <$> clear (← value w)) := (reads_value _).then fun _ => (reads_clear _).map _
theorem reads_dithered (c l j all x) : Reads (dithered c l j all x) := (Reads.mapM fun _ _ => reads_digit _).then fun _ => (reads_need _).then fun _ =>
  (reads_value _).then fun _ => (reads_need _).then fun _ => reads_pure _
theorem dither_spec (W : Words64) (hc : Cores c) {s : ℕ} (hs : s < c.slots.val) {l : List Bool} (x : Slot) (j : Usize) (out : Slice U32) {all'}
    (hr : pairs x.runs.val[1]! = runs c (block c) s) (hd : 4 * j.val + 4 ≤ x.dithers.val.length) (lo : out.val.length = l.length * block c)
    (hl : l.length ≤ 384) (ho : ∀ a ∈ nats out.val, a < 16) (h : dithered c l j.val (nats out.val) (x, s) r = some (.ok all', r')) :
    attempts.dither r c x j out ⦃ z => nats z.val = all' ∧ z.val.length = out.val.length ∧ ∀ a ∈ all', a < 16 ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  have := x.dithers.property
  obtain ⟨digits, h1, h⟩ := (Reads.mapM fun _ _ => reads_digit _).bind h
  obtain ⟨ld, h⟩ := need_bind h
  obtain ⟨y, hy, h⟩ := (reads_value _).bind h
  obtain ⟨ly, h⟩ := need_bind h
  cases pure_some h
  dsimp only at h1 ld hy ly ⊢
  have f := mapM_reads (fun _ _ => reads_digit _) h1
  have l4 : digits.length = 4 := by simpa using f.length_eq.symm
  have b := hc.block_eq
  have pl := placesIn_le c s
  have nb : lanes c l s ≤ 384 * 1536 := Nat.mul_le_mul hl (by omega)
  have ones : ∀ v ∈ digits, ∀ i : ℕ, v[i]! ≤ 1 := fun v hv => by
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨_, -, u⟩ := (reads_value _).bind (List.forall₂_iff_get.1 f |>.2 e (by simpa using l4 ▸ he) he)
    obtain ⟨t, -, u⟩ := map_value u
    exact (show digits[e] = _ from u) ▸ le_one t
  unfold attempts.dither
  simp only [run.Run.impl.plan, bind_tc_ok, zeroize.Zeroizing.new]
  step as ⟨w, ew⟩
  obtain ⟨-, a1, a2⟩ := value_some hy
  rw [getElem!_pos _ _ (by omega), ← ew] at a1 a2
  have ec : Plan.count r.plan w = ok (Batch.node r.plan w.val).count := by
    unfold Plan.count
    rw [cell_eq (d := Batch.node r.plan w.val) (by simp [Batch.node, a1]), bind_tc_ok]
  rw [ec, bind_tc_ok]
  step as ⟨v, hv⟩
  refine spec_bind (Pₘ := fun z : zeroize.Zeroizing (alloc.vec.Vec U32) => nats z.val.val = weighed 1 digits (List.replicate (lanes c l s) 0)) ?_
    fun part hp => ?_
  · unfold attempts.dither_loop
    refine index_loop _ (fun e (z : zeroize.Zeroizing (alloc.vec.Vec U32)) => nats z.val.val = weighed 1 (digits.take e) (List.replicate (lanes c l s) 0))
      _ _ _ _ (by simp) (by rw [← ly, ← a2]; simp [weighed_nil, hv, nats]) ?_ ?_
    · intro e it it' z he en hz
      have he : e.val < 4 := he
      simp only [attempts.dither_loop.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut]
      step as ⟨i, ei⟩
      step as ⟨i1, e1⟩
      step as ⟨w, ew⟩
      obtain ⟨t, ht, u⟩ := (reads_value _).bind (List.forall₂_iff_get.1 f |>.2 e.val (by simpa using he) (by omega))
      obtain ⟨bits, u, eu⟩ := map_value u
      obtain ⟨v, ev, lv, -, rfl⟩ := clear_some u
      simp only [List.get_eq_getElem, List.getElem_range] at ht eu
      have lt : t.2 = lanes c l s := by rw [← ld _ (List.getElem_mem (show e.val < digits.length by omega)), eu]; simp
      rw [getElem!_pos _ _ (by omega), show x.dithers.val[4 * j.val + e.val] = w by simp only [ew, e1, ei]] at ht
      rw [known_bits_eq ht ev, bind_tc_ok]
      step as ⟨g, eg⟩
      have eg : g.val = 2 ^ (digits.take e.val).length := by
        rw [eg, List.length_take, l4, min_eq_left he.le, Nat.shiftLeft_eq, U32.size_eq, one_mul]
        exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) he.le) (by norm_num))
      refine spec_bind (add_row W _ v.deref g hz (by rw [deref_val]; omega) (by omega) eg (fun u hu => ones u (List.mem_of_mem_take hu))
        (by simp; omega)) fun s2 e2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [take_succ' _ _ (by omega), getElem!_pos digits _ (by omega), eu, lt, ← deref_val v]
      exact e2
    · intro it it' z en hz
      simp only [attempts.dither_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [show (4#usize).val = digits.length from l4.symm, List.take_length] at hz⟩
  refine spec_bind (block_spec' hc) fun n hn => spec_bind (runs_one x) fun u hu => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have lp : part.val.val.length = lanes c l s := by simpa [weighed, nats] using congrArg List.length hp
  have : l.length * block c ≤ 384 * 1536 := Nat.mul_le_mul hl (by omega)
  refine spec_mono (scatter_slot W hc hs out _ n u hn (hu ▸ hr) (by omega)
    (by rw [deref_val, lp, lo, Nat.mul_div_cancel _ (by omega)]; rfl)) fun z hz => ?_
  refine ⟨by rw [hz, nats_fromSlot, deref_val, hp], by rw [hz, fromSlot_length], fromSlot_all (by decide) ho fun a ha => ?_⟩
  have := weighed_le (c := 1) (m := 0) ones (by simp) a ha
  rw [l4] at this; omega

theorem At.slice {v : List U32} {n a k : ℕ} {f} (h : At v n f) (hk : a + k ≤ n) : At (List.slice a (a + k) v) k fun i => f (a + i) := by
  rw [List.slice, Nat.add_sub_cancel_left]; exact (h.drop a).take (by omega)
/-- The terms of all attempts. -/
theorem terms_loop (W : Words64) {A : Mat} (a : mldsa.ring.Matrix) (core y low : zeroize.Zeroizing (alloc.vec.Vec U32)) (out : alloc.vec.Vec U32)
    (weight centre : U32) (n : Usize) {f g h : ℕ → Fq} (ha : Mldsa.IsMatrix a A) (hn : n.val ≤ 128) (ly : y.val.val.length = n.val * 1280)
    (ry : Red y.val.val) (hl : At low.val.val (n.val * 1536) f) (hc : At core.val.val (n.val * 1536) g) (ho : At out.val (n.val * 1536) h)
    (hw : weight.val < q) (hx : centre.val < q) :
    attempts.Batch.terms_loop1 ⟨0#usize, n⟩ core y low a out weight centre ⦃ z => At z.val (n.val * 1536) fun i =>
      (times A (y.val.val.map res))[i]! + f i + sixteenth * (h i - res weight * g i) + res centre ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  have hC := core_val
  have hN := nonce_val
  unfold attempts.Batch.terms_loop1
  refine index_loop _ (fun k (z : alloc.vec.Vec U32) => At z.val (n.val * 1536) fun i => if i < 1536 * k then
    (times A (y.val.val.map res))[i]! + f i + sixteenth * (h i - res weight * g i) + res centre else h i) _ _ _ _ (by simp) (ho.congr (by simp)) ?_ ?_
  · intro k it it' z hk en hz
    have := hz.1; have := hl.1; have := hc.1
    simp only [attempts.Batch.terms_loop1.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨a0, e0⟩
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    step as ⟨a4, e4⟩
    step as ⟨a5, e5⟩
    rw [hC] at e0 e2
    rw [hN] at e3 e5
    have t2 : a2.val = a0.val + 1536 := by omega
    have t5 : a5.val = a3.val + 1280 := by omega
    step as ⟨ys, y1, y2⟩
    step as ⟨ls, l1, l2⟩
    step as ⟨cs, c1, c2⟩
    step as ⟨os, back, o1, o2, o3⟩
    rw [t2] at l1 c1 o1
    rw [t5] at y1
    have ay := At.slice (a := a3.val) (k := 1280) (At.of ry) (by omega)
    rw [← y1] at ay
    refine spec_bind (term_spec W a ys ls cs os weight centre ha ay.1 ay.red (l1 ▸ At.slice hl (by omega)) (c1 ▸ At.slice hc (by omega))
      (o1 ▸ At.slice hz (by omega)) hw hx) fun s hs => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have ls := hs.1
    rw [o3, show (z.setSlice! a0.val s.val).val = z.val.setSlice! a0.val s.val by simp [alloc.vec.Vec.setSlice!]; rfl]
    refine ⟨by simpa using hz.1, fun i hi => ?_⟩
    dsimp only
    by_cases b : a0.val ≤ i ∧ i < a0.val + 1536
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), if_pos (by omega)]
      obtain ⟨u1, u2⟩ := hs.2 (i - a0.val) (by omega)
      refine ⟨u1, u2.trans ?_⟩
      dsimp only
      rw [if_neg (by omega), show a0.val + (i - a0.val) = i by omega, times_get _ _ (by rw [List.length_map, ly, Nat.mul_div_cancel _ (by norm_num)]; exact hi),
        show i / 1536 = k.val by omega, show i % 1536 = i - a0.val by omega]
      rw [show polysAt 5 (ys.val.map res) 0 = polysAt 5 (y.val.val.map res) k.val from byPlace_congr fun t ht => by
        rw [map_res_get, map_res_get, Nat.mul_zero, Nat.zero_add, (ay.2 t ht).2, e3]]
    · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]
      obtain ⟨u1, u2⟩ := hz.2 i hi
      exact ⟨u1, u2.trans (if_congr (by omega) rfl rfl)⟩
  · intro it it' z en hz
    simp only [attempts.Batch.terms_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hz.congr fun i hi => if_pos (by omega)⟩

theorem reads_terms (sh L y j) : Reads (terms sh L y j) :=
  (reads_need _).then fun _ => (Reads.foldlM (fun _ _ => reads_dithered _ _ _ _ _) _).then fun _ => reads_pure _
theorem asQ_nats (v : List U32) : asQ (nats v) = v.map res := by simp [asQ, nats, res]
theorem asQ_get (v : List U32) (i : ℕ) : (asQ (nats v))[i]! = res v[i]! := by rw [asQ_nats, map_res_get]
theorem terms_spec (W : Words64) {sh : key.Share} {y : State} (b : attempts.Batch) (j : Usize) {n : ℕ} {v} (hs : FitShare sh)
    (hL : Shaped sh.group.profile y.carried b.layout) (hn : n ≤ 128) (ln : y.carried.length = n * stages sh.group.profile)
    (hc : HoldsQ b.core.val.val y.core) (lc : y.core.length = n * 1536) (hy : HoldsN b.y.val.val y.y) (hl : HoldsN b.low.val.val y.low)
    (h : terms sh b.layout y j.val b.run = some (.ok v, r')) :
    attempts.Batch.terms b sh j ⦃ out b' => HoldsQ out.val v ∧ b' = { b with low := b'.low } ∧ b'.low.val.val = [] ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  have hp := hs.group.row
  have fs := hp.fields
  have bl := hp.cores.block_eq
  have cn : y.count sh.group.profile = n := by rw [State.count, ln, Nat.mul_div_cancel _ hp.stages.1]
  obtain ⟨⟨ly, ll⟩, h⟩ := need_bind h
  obtain ⟨u, hu, h⟩ := (Reads.foldlM (fun _ _ => reads_dithered _ _ _ _ _) _).bind h
  cases pure_some h
  rw [cn] at ly
  have lc' := hc.length
  have lb : y.carried.length * block sh.group.profile.cores = n * 1536 := by rw [ln, Nat.mul_assoc, bl.1]
  unfold attempts.Batch.terms
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨out, eo⟩
  have me := hs.me
  have me : sh.me.val < 32 := by simp only [N] at me; omega
  step as ⟨weight, w⟩
  obtain ⟨w1, w2⟩ := w
  refine spec_bind (centre_spec hp j) fun centre ⟨c1, c2⟩ => ?_
  refine spec_bind (Pₘ := fun k : Usize => k.val = (if j.val ≤ f sh.group.profile then b.layout.slots.val else []).length) ?_ fun k hk => ?_
  · split <;> rename_i t
    · rw [if_pos (by scalar_tac), hL.slots.1]; exact (spec_ok _).2 rfl
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec U32 => nats z.val = u ∧ z.val.length = n * 1536 ∧ ∀ a ∈ u, a < 16) ?_ fun out1 ⟨o1, o2, o3⟩ => ?_
  · unfold attempts.Batch.terms_loop0
    refine loop_calm _ _ _ (fun _ z t x => x = b.run ∧ nats z.val = t ∧ z.val.length = n * 1536 ∧ ∀ a ∈ t, a < 16) _ _ k _ (by simpa using hk) hu
      ⟨rfl, by simp [eo, nats, lc'], by simp [eo, lc', lc], by simp⟩ ?_ ?_
    · rintro i _ it it' z _ _ x t₁ r₁ e1 e2 en ⟨rfl, rfl, a2, a3⟩ ea
      obtain rfl : i.val = _ := by simpa using e1
      have jf : j.val ≤ f sh.group.profile := by by_contra t; simp [t] at e2
      rw [if_pos jf] at e2
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e2
      rw [List.getElem_zipIdx, Nat.zero_add] at ea
      have hi : i.val < b.layout.slots.val.length := by simpa using hi
      obtain ⟨k1, -, -, -, -, k2, -⟩ := hL.slots.2 i.val hi
      obtain ⟨_, er⟩ := reads_dithered _ _ _ _ _ _ _ ea
      simp only [attempts.Batch.terms_loop0.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
      step as ⟨l, el⟩
      subst el
      refine spec_bind (dither_spec W hp.cores (hi.trans_eq hL.slots.1) _ j _ k1 (by rw [k2]; omega) (a2.trans lb.symm)
        (by rw [ln]; exact Nat.mul_le_mul hn hp.stages.2) a3 ea) fun s ⟨s1, s2, s3⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
      exact ⟨by cases er; rfl, s1, s2.trans a2, s3⟩
    · rintro it it' z en ⟨-, a⟩
      simp only [attempts.Batch.terms_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  have hC := core_val
  step as ⟨m, em⟩
  have em : m.val = n := by rw [em, hC, vec_len_val, o2]; omega
  subst em
  have ro : Red out1.val := fun a ha => (o3 _ (o1 ▸ List.mem_map_of_mem ha)).trans (by decide)
  have ll' : b.low.val.val.length = m.val * 1536 := by rw [← lc, ← ll, ← hl.2]; simp [nats]
  have ly' : b.y.val.val.length = m.val * 1280 := by rw [← ly, ← hy.2]; simp [nats]
  refine spec_bind (terms_loop W _ _ _ _ out1 weight centre m hs.group.matrix.2 hn ly' hy.1 (ll' ▸ At.of hl.1) (lc ▸ hc.at) (o2 ▸ At.of ro) w1 c1)
    fun z hz => spec_bind (wipe _) fun e he => (spec_ok _).2 ⟨?_, rfl, he⟩
  have lu : u.length = m.val * 1536 := by rw [← o1, ← o2]; simp [nats]
  have lt : (times (matrix sh.group) (asQ y.y)).length = m.val * 1536 := by rw [times_length]; simp [ly]
  refine hz.holds (by simp [lt, ll, lc, lu]) fun i hi => ?_
  rw [getElem!_pos _ i (by simp [lt, ll, lc, lu, hi]), List.getElem_map, ← getElem!_pos _ i (by simp [lt, ll, lc, lu, hi]),
    plus_get _ _ (by simp [lt, ll, lc, hi]) (by simp [lc, lu, hi]), plus_get _ _ (by omega) (by simp [ll, lc, hi]),
    scaled_get _ _ (by simp [lc, lu, hi]), minus_get _ _ (by simp [lu, hi]) (by simp [lc, hi]), scaled_get _ _ (by omega),
    ← hy.2, ← hl.2, ← o1, asQ_nats, asQ_get, asQ_get, c2, ← w2]
  rfl

end Refine.Serac.Proof.Step
