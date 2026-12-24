import Refine.NunatakCores.Proof.Batch.Terms.Slots
/-! # The term of a signer -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin Layout Slot Fresh Piece)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open Terms
namespace Terms
theorem at_nats {v : List U32} {l : List ℕ} (h : HoldsN v l) : At v l.length fun i => (l[i]! : ℕ) := by
  rw [← h.2, nats_length]
  exact (At.of h.1).congr fun i _ => by rw [nats_get]; rfl
theorem asQ_get (l : List ℕ) {i : ℕ} (h : i < l.length) : (asQ l)[i]! = (l[i]! : ℕ) := by simp [asQ, h]
/-- One more row of bits. -/
theorem plane_step (W : Words64) {m n : ℕ} (v : Slice U32) (s : Slice U64) (w : U32) {rows : List (List ℕ)} {row : List ℕ}
    (hv : nats v.val = weighed 1 rows (List.replicate n 0)) (hr : ∀ a ∈ rows, ∀ x ∈ a, x ≤ 1) (hl : rows.length < 16) (hs : HoldsBits m s.val row)
    (hn : row.length = n) (hn' : n < 2 ^ 32) (hw : w.val = 2 ^ rows.length) :
    values.add_plane v s w ⦃ z => nats z.val = weighed 1 (rows ++ [row]) (List.replicate n 0) ⦄ := by
  have l1 : v.val.length = n := by rw [← nats_length, hv]; simp
  obtain ⟨s1, s2⟩ := hs.at
  refine spec_mono (add_plane_spec W v s w (by omega) (by omega)) fun z hz => ?_
  rw [hz, weighed_snoc, hv, hw]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  have b1 := weighed_lt hr n _ (List.getElem_mem (n := i) (by simpa using hi))
  have b2 : 2 ^ rows.length ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
  have b3 : 2 ^ rows.length * (bit s.val i).toNat ≤ 2 ^ rows.length * 1 := Nat.mul_le_mul_left _ (Bool.toNat_le _)
  rw [List.getElem_mapIdx, List.getElem_mapIdx, s2 i (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [Nat.one_mul]
theorem dithers_sum {r : seed_engine.run.Run} {x : Party} (L : Live r x) (j : Usize) (v : alloc.vec.Vec Usize)
    (part : zeroize.Zeroizing (alloc.vec.Vec U32)) {n : ℕ} {rows : List (List ℕ)} (hn : n < 2 ^ 32) (hp : part.val.val = List.replicate n 0#u32)
    (hv : 4 * j.val + 4 ≤ v.val.length) (e : (List.range 4).mapM (fun e => known x (nats v.val)[4 * j.val + e]! n) = .ok rows) :
    batch.Batch.terms_loop0_loop0 ⟨0#usize, 4#usize⟩ r j v part ⦃ z => nats z.val.val = weighed 1 rows (List.replicate n 0) ⦄ := by
  obtain ⟨lr, gr⟩ := mapM_ok e
  have ar := mapM_all e fun _ _ => known_le
  rw [List.length_range] at lr gr
  have hmax := v.property
  unfold batch.Batch.terms_loop0_loop0
  refine index_loop _ (fun k (z : zeroize.Zeroizing (alloc.vec.Vec U32)) => nats z.val.val = weighed 1 (rows.take k) (List.replicate n 0)) _ _ _ _
    (by simp) (by simp [hp, weighed_nil_in, nats]) ?_ ?_
  · intro i it it' z hi e hz
    have hi : i.val < 4 := by simpa using hi
    unfold batch.Batch.terms_loop0_loop0.body
    simp only [e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut]
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    step as ⟨w, hw⟩
    have g := gr i.val hi
    rw [getElem!_pos (List.range 4) _ (by simpa using hi), List.getElem_range, nats_get, getElem!_pos v.val _ (by omega)] at g
    refine spec_bind (known_spec L w (c := n) (v := rows[i.val]!) (by rw [hw]; simpa only [hc, ha] using g)) fun s ⟨s1, s2⟩ => ?_
    step as ⟨u, hu, _⟩
    have lt : (rows.take i.val).length = i.val := by simp; omega
    have p2 : 2 ^ i.val ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hi.le
    refine spec_bind (plane_step L.W z.val.slice s u hz (fun a h => ar a (List.mem_of_mem_take h)) (by omega) s1 s2 hn
      (by rw [hu, lt, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)])) fun t ht => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), ← getElem!_pos rows _ (by omega)]
    exact ht
  · intro it it' z e hz
    unfold batch.Batch.terms_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lr])] at hz⟩
theorem sums_spec (z z1 : zeroize.Zeroizing (alloc.vec.Vec U32)) (w : U32) (out : alloc.vec.Vec U32) {n : ℕ} {f g u : ℕ → Fq} {c : Fq}
    (h : At z.val.val n f) (h1 : At z1.val.val n g) (ho : At out.val n u) (hw : IsQ w c) :
    batch.Batch.terms_loop1 ⟨0#usize, out.len⟩ z z1 w out ⦃ r => At r.val n fun i => sixteenth * u i + f i + c * g i ⦄ := by
  have hn := h.1
  have hn1 := h1.1
  have hn2 := ho.1
  unfold batch.Batch.terms_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U32) => At x.val n fun i => if i < k then sixteenth * u i + f i + c * g i else u i)
    _ _ _ _ (by simp) (ho.congr (by simp)) ?_ ?_
  · intro l it it' x hl e hx
    have hl : l.val < n := by simpa [hn2] using hl
    have hx1 := hx.1
    unfold batch.Batch.terms_loop1.body
    simp only [e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨y, hy⟩
    obtain ⟨y1, y2⟩ := hx.get (i := l.val) (hi := by omega)
    refine spec_bind (Mldsa.mul_spec y _ (hy ▸ y1) (by rw [sixteenth_val]; decide)) fun a ⟨a1, a2⟩ => ?_
    step as ⟨d, hd⟩
    obtain ⟨d1, d2⟩ := h.get (i := l.val) (hi := by omega)
    refine spec_bind (Mldsa.add_spec a d a1 (hd ▸ d1)) fun s ⟨s1, s2⟩ => ?_
    step as ⟨k, hk⟩
    obtain ⟨k1, k2⟩ := h1.get (i := l.val) (hi := by omega)
    refine spec_bind (Mldsa.mul_spec w k hw.1 (hk ▸ k1)) fun m ⟨m1, m2⟩ => ?_
    refine spec_bind (Mldsa.add_spec s m s1 m1) fun t ⟨t1, t2⟩ => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    refine (hx.set t1 t2).congr fun i _ => ?_
    by_cases c' : i = l.val
    · rw [if_pos c', if_pos (by omega), s2, a2, m2, hy, y2, if_neg (by omega), hd, d2, hk, k2, sixteenth_val, ← sixteenth_eq, ← hw.2, c',
        mul_comm (u _)]; rfl
    · rw [if_neg c']; split_ifs <;> first | rfl | omega
  · intro it it' x e hx
    unfold batch.Batch.terms_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun i hi => if_pos (by simpa [hn2] using hi)⟩
theorem owns_spec (z : zeroize.Zeroizing (alloc.vec.Vec U8)) (z1 : zeroize.Zeroizing (alloc.vec.Vec U32)) (k : Usize) (v : Array Mldsa.Poly 5#usize)
    {n : ℕ} {f : ℕ → Fq} (hz : z.val.val.length = n) (h : At z1.val.val n f) (hk : 1280 * (k.val + 1) ≤ n) :
    batch.Batch.terms_loop2_loop0 ⟨0#usize, profile.NONCE⟩ z z1 k v ⦃ r =>
      Five r fun l => -eighth * ((nats z.val.val)[1280 * k.val + l]! : ℕ) - f (1280 * k.val + l) ⦄ := by
  have hn := h.1
  have hmax := z.val.property
  have := nonce_val
  have hq : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
  have := eighth_val
  unfold batch.Batch.terms_loop2_loop0
  refine index_loop _ (fun j (x : Array Mldsa.Poly 5#usize) => ∀ l < j, wordAt x.val l < q ∧
    (wordAt x.val l : Fq) = -eighth * ((nats z.val.val)[1280 * k.val + l]! : ℕ) - f (1280 * k.val + l)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' x hl e hx
    unfold batch.Batch.terms_loop2_loop0.body
    simp only [e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i, hi⟩
    rw [nonce_val] at hi
    step as ⟨i1, h1⟩
    step as ⟨y, hy⟩
    step as ⟨c, hc⟩
    have y1 : (UScalar.cast .U32 y).val = y.val := by simp
    have c1 : c.val = 1047552 := by omega
    have c2 : (c.val : Fq) = -eighth := by rw [c1, eighth_eq]; decide +kernel
    refine spec_bind (Mldsa.mul_spec _ c (by rw [y1]; exact y.hBounds.trans (by decide)) (by rw [c1]; decide)) fun u ⟨u1, u2⟩ => ?_
    step as ⟨i5, h5⟩
    rw [nonce_val] at h5
    step as ⟨i6, h6⟩
    step as ⟨w, hw⟩
    obtain ⟨w1, w2⟩ := h.get (i := i6.val) (hi := by omega)
    refine spec_bind (Mldsa.sub_spec u w u1 (hw ▸ w1)) fun t ⟨t1, t2⟩ => ?_
    step as ⟨a, ha⟩
    step as ⟨d, hd⟩
    step as ⟨b, back, hb, hback⟩
    step as ⟨b', hb'⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [wordAt_set (l := l.val) (by simp; omega) ha hd hb hback hb']
    by_cases c' : j = l.val
    · rw [if_pos c', t2, u2, y1, hw, w2, c', nats_get, show 1280 * k.val + l.val = i1.val by omega, getElem!_pos z.val.val _ (by omega), ← hy,
        show i6.val = i1.val by omega, ← c2, mul_comm]
      exact ⟨t1, rfl⟩
    · rw [if_neg c']; exact hx j (by omega)
  · intro it it' x e hx
    unfold batch.Batch.terms_loop2_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => hx l (by omega)⟩
theorem products_spec (z : zeroize.Zeroizing (alloc.vec.Vec U8)) (z1 : zeroize.Zeroizing (alloc.vec.Vec U32)) (g : key.Group) (m : Usize)
    (out : alloc.vec.Vec U32) {mask : List ℕ} {f : ℕ → Fq} (hg : FitGroup g) (hz : z.val.val.length = m.val * 1280) (h : HoldsN z1.val.val mask)
    (hl : mask.length = m.val * 1280) (ho : At out.val (m.val * 1536) f) (hm : m.val ≤ 64) :
    batch.Batch.terms_loop2 ⟨0#usize, m⟩ z z1 g out ⦃ r => At r.val (m.val * 1536) fun i =>
      f i + (times (matrix g) (minus (scaled (-eighth) (asQ (nats z.val.val))) (asQ mask)))[i]! ⦄ := by
  generalize hv : minus (scaled (-eighth) (asQ (nats z.val.val))) (asQ mask) = v
  have lv : v.length = m.val * 1280 := by rw [← hv]; simp [hz, hl]
  have := core_val
  have := @usize_big
  unfold batch.Batch.terms_loop2
  refine index_loop _ (fun k (x : alloc.vec.Vec U32) => At x.val (m.val * 1536) fun i =>
    if i / 1536 < k then f i + (times (matrix g) v)[i]! else f i) _ _ _ _ (by simp) (ho.congr (by simp)) ?_ ?_
  · intro k it it' x hk e hx
    unfold batch.Batch.terms_loop2.body
    simp only [e, bind_tc_ok]
    refine spec_bind (owns_spec z z1 k _ hz (hl ▸ at_nats h) (by omega)) fun v1 f1 => ?_
    step as ⟨i1, e1⟩
    rw [core_val] at e1
    refine spec_bind (tail_at x i1 hx (by omega)) ?_
    rintro ⟨s, back⟩ ⟨t1, t2⟩
    refine spec_bind (add_times_at _ v1 s hg.matrix.2 f1.red (by omega) t1) fun s1 t3 => ?_
    step
    refine ⟨_, rfl, At.step (by omega) (fun j hj => ?_) (t2 s1 _ t3)⟩
    rw [times_get _ _ (by omega), hj, f1.vq, polysAt]
    refine congrArg (fun w => place (mulA _ w) _) (byPlace_congr fun l hl' => ?_)
    rw [← hv, minus_get _ _ (by simp; omega) (by simp; omega), scaled_get _ _ (by simp; omega), asQ_get _ (by simp; omega), asQ_get _ (by omega)]
  · intro it it' x e hx
    unfold batch.Batch.terms_loop2.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun i hi => if_pos (by omega)⟩
end Terms

variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : seed_engine.run.Run} {x x' : Party}
/-- terms erases low and changes nothing else. -/
theorem terms_spec (W : Words64) (hs : FitShare sh) (h : Prepares sh b y) (j : Usize) (hj : y.rank = some j.val)
    (hl : y.shared.length = y.core.length) {v : List Fq} (e : terms sh sh.group.profile (matrix sh.group) y j.val = .ok v) :
    batch.Batch.terms b sh j ⦃ z b' => HoldsQ z.val v ∧ v.length = y.core.length ∧ Prepares sh b' { y with low := [] } ⦄ := by
  simp only [terms, bind_ok, pure_ok, need_ok] at e
  obtain ⟨_, ⟨lm, ll⟩, u', eu, rfl⟩ := e
  have L := h.layout.2
  have hp := L.row
  have hf := L.from_length
  have hb := hp.block_eq
  have sl := L.slots.1
  have lc := h.core.2
  have ln := h.nonce.2
  have jl := (h.rank_lt hj).1
  have me := hs.me
  have := hp.n_le
  have := core_val
  have := @usize_big
  unfold batch.Batch.terms
  rw [h.layout.1]
  refine spec_bind (SeedEngine.Proof.lagrangeQ_spec _ _ (by omega)) fun w hw => ?_
  rw [L.roles.2.1] at hw
  simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl _) fun out ho => ?_
  refine spec_bind (Pₘ := fun r : key.Group × alloc.vec.Vec U32 => r.1 = sh.group ∧ nats r.2.val = u' ∧ u'.length = y.core.length ∧ ∀ a ∈ u', a < 16)
    ?_ ?_
  · unfold batch.Batch.terms_loop0
    rw [← sl, ← vec_len_val] at eu
    refine each_loop _ (fun _ (z : alloc.vec.Vec U32) a => nats z.val = a ∧ a.length = y.core.length ∧ ∀ c ∈ a, c < 16) _ _ _ eu
      ⟨by rw [ho, vec_len_val, h.core.1.length]; simp [nats], by simp, fun a ha => by rw [List.eq_of_mem_replicate ha]; decide⟩ ?_ ?_
    · rintro s it it' z a a' hs' e ⟨rfl, ha, ha'⟩ ea
      rw [vec_len_val] at hs'
      simp only [bind_ok, pure_ok] at ea
      obtain ⟨rows, er, rfl⟩ := ea
      have Lo := L.lower (s := s.val) (by omega)
      have ld := Lo.dithers.1
      have d0 := (Lo.dithers.2 0 (by omega)).1.1
      have nl := lanes_le hp hf.2.2.1 1 s.val
      have bound := weighed_lt (mapM_all er fun _ _ => known_le) (lanes sh.group.profile y.order 1 s.val)
      rw [(mapM_ok er).1, List.length_range] at bound
      unfold batch.Batch.terms_loop0.body
      simp only [e, bind_tc_ok]
      refine spec_bind (slot_at_in s hs') fun l hl => ?_
      subst hl
      refine spec_bind (plan_spec (h.live W)) fun P hP => ?_
      subst hP
      step as ⟨w0, hw0⟩
      refine spec_bind (Batch.Proof.count_spec _ w0 (hw0 ▸ d0.1)) fun c hc => ?_
      have hc : c.val = lanes sh.group.profile y.order 1 s.val := by rw [hc, hw0]; exact d0.2.2
      refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl _) fun v1 h1 => ?_
      simp only [zeroize.Zeroizing.new, bind_tc_ok]
      refine spec_bind (dithers_sum (h.live W) j _ _ (by omega) (by rw [← hc]; exact h1) (by omega) er) fun part hpart => ?_
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      refine spec_bind (block_spec hp) fun n hn => spec_bind (runs_at_in Lo 1#usize (by simp)) fun rs hrs => ?_
      refine spec_bind (scatter_slot_in W core.marker.CopyU32 (fun _ => rfl) hp (s := s.val) (c := attempts y.order * sh.group.profile.stages.val) z.slice part.val.deref n rs
        (.inr hn) (by omega) (by rw [hrs, hn]; rfl) ((nats_length _).symm.trans (ha.trans (by rw [lc, hn, Nat.mul_assoc, hb.1])))
        (Nat.le_trans (Nat.mul_le_mul hf.2.2.1 hb.2.2.2.2.2) (by omega))
        (by rw [deref_val, ← nats_length, hpart, hn]; simp [lanes, placesIn, size])) fun t ht => (spec_ok _).2 ⟨_, rfl, ?_, by simpa using ha,
          fromSlot_all_in (P := (· < 16)) (by decide) bound ha'⟩
      show nats t.val = _
      rw [ht, deref_val, hn, ← hpart]; exact scattered_map (fun a : U32 => a.val) rfl ..
    · rintro it it' z e hz
      unfold batch.Batch.terms_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hz⟩
  · rintro ⟨g, out1⟩ ⟨rfl, h1, l1, b1⟩
    have r1 : HoldsN out1.val u' := ⟨fun a ha => (b1 _ (h1 ▸ List.mem_map_of_mem ha)).trans (by decide), h1⟩
    refine spec_bind (sums_spec _ _ w out1 (ll ▸ at_nats h.masks.2.1) (hl ▸ h.joint.2.1.at) (l1 ▸ at_nats r1) hw) fun out2 h2 => ?_
    step as ⟨m, hm⟩
    have hm : m.val = attempts y.order := by rw [hm, core_val, vec_len_val, h2.1, lc]; omega
    refine spec_bind (products_spec _ _ _ m out2 hs.group (by rw [← nats_length, h.own.1, h.own.2, hm]) h.masks.1 (by omega) (by rw [hm, ← lc]; exact h2)
      (by omega)) fun out3 h3 => spec_bind (wipe _) fun z hz => (spec_ok _).2 ?_
    rw [h.own.1] at h3
    have lt : (times (matrix sh.group) (minus (scaled (-eighth) (asQ y.own)) (asQ y.mask))).length = y.core.length := by
      rw [times_length, minus_length, scaled_length, asQ_length, asQ_length, h.own.2, lm, ln, lc]; omega
    have lm' : m.val * 1536 = y.core.length := by rw [hm, lc]
    rw [lm'] at h3
    refine ⟨h3.holds (by simp [lt, l1, ll, hl]) fun i hi => ?_, by simp [lt, l1, ll, hl], h.run, ⟨rfl, L⟩, h.rank, h.nonce, h.core, h.carried,
      h.g, h.own, ⟨h.masks.1, ⟨by rw [hz]; nofun, by rw [hz]; rfl⟩, h.masks.2.2⟩, h.joint, h.difference⟩
    rw [plus_get _ _ (by simp; omega) (by omega), plus_get _ _ (by simp; omega) (by simp; omega), plus_get _ _ (by simp; omega) (by simp; omega),
      scaled_get _ _ (by simp; omega), scaled_get _ _ (by omega), asQ_get _ (by omega), asQ_get _ (by omega)]

end Refine.NunatakCores.Prep
