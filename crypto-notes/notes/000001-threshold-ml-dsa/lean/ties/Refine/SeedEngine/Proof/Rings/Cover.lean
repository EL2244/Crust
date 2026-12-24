import Refine.SeedEngine.Proof.Rings.Weights
import Refine.SeedEngine.Proof.Rings.Sizes
import Refine.SeedEngine.Proof.Bundle.CoverQ
/-! # The covers of bundles modulo 2^n -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (read)
variable {m : ℕ} {e : small.Small} {L : List (ℕ × ℕ)}

/-- The slice lists these bundles, which are small. -/
structure Listed (m : ℕ) (bundles : Slice (Usize × Usize)) (L : List (ℕ × ℕ)) : Prop where
  same : bundles.val.map (fun b => (b.1.val, b.2.val)) = L
  each : ∀ b ∈ L, 1 ≤ b.1 ∧ b.1 ≤ 41 ∧ b.2 < cap
  len : ∀ k, ringLen m (L.take k) < 2 ^ 44
theorem Listed.length {bundles} (h : Listed m bundles L) : bundles.len.val = L.length := by rw [← h.same]; simp
theorem Listed.at {bundles} (h : Listed m bundles L) (b : Usize) (hb : b.val < L.length) :
    Slice.index_usize bundles b ⦃ n c => L[b.val] = (n.val, c.val) ∧ 1 ≤ n.val ∧ n.val ≤ 41 ∧ c.val < cap ⦄ := by
  have lb : b.val < bundles.val.length := by rw [← h.same] at hb; simpa using hb
  refine spec_mono (Slice.index_usize_spec bundles b lb) ?_
  rintro ⟨n, c⟩ e
  have : L[b.val] = (n.val, c.val) := by simp [← h.same, ← e]
  exact ⟨this, by simpa [this] using h.each _ (List.getElem_mem hb)⟩
/-- Vector b holds the planes of the points y b of bundle b. -/
def Sums (m : ℕ) (L : List (ℕ × ℕ)) (v : List (alloc.vec.Vec U64)) (y : ℕ → (n : ℕ) → ℕ → ℕ → GR m n) : Prop :=
  v.length = L.length ∧ ∀ b n c, L[b]? = some (n, c) → (v[b]!).val.length = m * c ∧ ∀ i < c, laneG m n c (v[b]!).val i = y b n c i
theorem Sums.congr {v y z} (h : Sums m L v y) (e : ∀ b < L.length, ∀ n c i, y b n c i = z b n c i) : Sums m L v z :=
  ⟨h.1, fun b n c hb => ⟨(h.2 b n c hb).1, fun i hi => ((h.2 b n c hb).2 i hi).trans (e b (List.getElem?_eq_some_iff.1 hb).1 n c i)⟩⟩
/-- The pad of a stream at point i of bundle b. -/
def padAt (m : ℕ) (L : List (ℕ × ℕ)) (t : Tape) (b n c i : ℕ) : GR m n :=
  planesAt m n c (split n (m * c) (number (read t (ringLen m (L.take b)) ((m * c * n + 7) / 8)))) i

theorem moved_zero {N M j : ℕ} {l : List ℕ} (h : l.length = N) (hj : j < l.length) :
    (moved M true (nats (List.replicate N 0#u64)) l)[j]! = l[j]! % M := by
  rw [getElem!_pos _ _ (by simp [moved, ← h, hj]), getElem!_pos l _ hj]
  simp [moved, nats]
theorem add_ring_pads_spec (W : Words64) (he : IsSmall e m) {p np t next} (k : Usize) (bundles) (hb : Listed m bundles L) {a : Eight} {w}
    (ha : G m a w) (sums : Slice (alloc.vec.Vec U64)) {y} (hs : Sums m L sums.val y) (hp : Holds p np t next) (hk : k.val < np)
    (h0 : next k.val = 0) : bundle.add_ring_pads e p k bundles a sums ⦃ p' s' => Holds p' np t (Function.update next k.val (ringLen m L)) ∧
      Sums m L s'.val fun b n c i => y b n c i + padAt m L (t k.val) b n c i * w n ⦄ := by
  have h8 := he.1.bounds.2.1
  have c32 := cap_eq
  unfold bundle.add_ring_pads bundle.add_ring_pads_loop
  refine index_loop _ (fun j (z : pads.Pads × Slice (alloc.vec.Vec U64)) => Holds z.1 np t (Function.update next k.val (ringLen m (L.take j))) ∧
    Sums m L z.2.val fun b n c i => y b n c i + if b < j then padAt m L (t k.val) b n c i * w n else 0) _ _ _ _ (by simp)
    ⟨(show next = Function.update next k.val 0 by rw [← h0, Function.update_eq_self]) ▸ hp, hs.congr (by simp)⟩ ?_ ?_
  · rintro b it it' ⟨q, s⟩ hj nx ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    rw [hb.length] at hj
    simp only [bundle.add_ring_pads_loop.body, nx, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec s b (g2 ▸ hj)) ?_
    rintro _ rfl
    refine spec_bind (fromElem_spec _ _ rfl _) fun z hz => spec_bind (hb.at b hj) ?_
    rintro ⟨n, c⟩ ⟨eb, n1, n2, n3⟩
    obtain ⟨l1, l2⟩ := g3 b.val n.val c.val (by rw [List.getElem?_eq_getElem hj, eb])
    have lz : z.val.length = m * c.val := by rw [hz, List.length_replicate, vec_len_val, l1]
    have big : m * c.val ≤ 8 * c.val := Nat.mul_le_mul_right _ h8
    have next' := ringLen_succ m hj
    have small := hb.len (b.val + 1)
    rw [eb] at next'
    dsimp only at next'
    refine spec_bind (add_wide_part_spec W k z n true g1 hk (by omega) (by omega) (by rw [Function.update_self, lz]; omega)) ?_
    rintro ⟨q', _⟩ ⟨x, rfl, ex, hq⟩
    rw [Function.update_self, lz] at ex hq
    rw [Function.update_idem, ← next'] at hq
    have lx : x.val.length = m * c.val := by simpa [moved, split, lz] using congrArg List.length ex
    step as ⟨v, back, ev, eback⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, bundle.add_ring_pad]
    have ev : v = s.val[b.val]! := by rw [ev, getElem!_pos s.val _ (g2 ▸ hj)]
    refine spec_bind (g_scaled he v.slice x.deref ha n (by omega) (by simpa using lx) (ev ▸ l1)) fun o ⟨o1, o2⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, hq, by simp [eback, g2], fun b' n' c' e' => ?_⟩
    dsimp only
    rw [eback, Slice.set_val_eq]
    by_cases d : b' = b.val
    · subst d
      rw [List.getElem?_eq_getElem hj, eb] at e'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e')
      rw [getElem!_pos _ _ (by simpa [g2] using hj), List.getElem_set_self]
      refine ⟨o1, fun i hi => (o2 i hi).trans ?_⟩
      rw [show laneG m n.val c.val v.slice.val i = _ from ev ▸ l2 i hi, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), add_zero, mul_comm,
        deref_val]
      congr 2
      refine along_congr _ fun d hd => ?_
      have := plane_lt hd hi
      rw [ex, hz, moved_zero (by rw [vec_len_val, l1]; simp [split]) (by simpa [split] using this), cast_mod_pow (two_pow_G m (by omega))]
    · have : (s.val.set b.val ⟨o⟩)[b']! = s.val[b']! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)]
      rw [this]
      obtain ⟨u1, u2⟩ := g3 b' n' c' e'
      exact ⟨u1, fun i hi => (u2 i hi).trans (congrArg _ (if_congr (by omega) rfl rfl))⟩
  · rintro it it' ⟨q, s⟩ nx ⟨g1, g2⟩
    simp only [bundle.add_ring_pads_loop.body, nx, bind_tc_ok]
    rw [hb.length] at g1 g2
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_length] at g1, g2.congr fun b hb _ _ _ => by rw [if_pos hb]⟩

theorem ring_bytes_spec (W : Words64) (he : IsSmall e m) (bundles) (hb : Listed m bundles L) :
    bundle.ring_bytes e bundles ⦃ r => r.val = ringLen m L ⦄ := by
  have M := umax W
  have h8 := he.1.bounds.2.1
  have c32 := cap_eq
  have hm := he.2.1
  unfold bundle.ring_bytes bundle.ring_bytes_loop
  refine index_loop _ (fun j (r : Usize) => r.val = ringLen m (L.take j)) _ _ _ _ (by simp) (by simp [ringLen]) ?_ ?_
  · intro b it it' r hj nx g
    rw [hb.length] at hj
    simp only [bundle.ring_bytes_loop.body, nx, bind_tc_ok]
    refine spec_bind (hb.at b hj) ?_
    rintro ⟨n, c⟩ ⟨eb, n1, n2, n3⟩
    have big : m * c.val ≤ 8 * c.val := Nat.mul_le_mul_right _ h8
    refine spec_bind (Usize.mul_spec (x := e.m) (y := c) (by rw [hm]; omega)) fun i1 e1 => spec_bind (hb.at b hj) ?_
    rintro ⟨n', c'⟩ ⟨eb', -⟩
    have en : n'.val = n.val := (Prod.mk.inj (eb'.symm.trans eb)).1
    rw [hm] at e1
    refine spec_bind (Wide.bytes_spec W i1 n' (by omega) (by omega)) fun i3 e3 => ?_
    have next' := ringLen_succ m hj
    have small := hb.len (b.val + 1)
    rw [eb] at next'
    dsimp only at next'
    rw [e1, en] at e3
    step as ⟨o, eo⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' r nx g
    simp only [bundle.ring_bytes_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hb.length, List.take_length] at g⟩

/-- The term of the key for covers with number a. -/
def coverTerm (k : keys.Keys) (r : ℕ) (g : Common.Bytes) (L : List (ℕ × ℕ)) (b n c i a : ℕ) : GR (degreeOf k.terms) n :=
  padAt _ L (coverTape k a "seed-engine/cover-ring" r g) b n c i *
    coverWord k.terms.n.val k.terms.slots.val (pointG _ n) (slotG k.terms n) (nats k.crews.val)[a]! k.me.val

theorem cover_group (W : Words64) (k : keys.Keys) (r : ℕ) (g : Common.Bytes) (hk : Keyed k) (he : IsSmall e (degreeOf k.terms)) (bundles)
    (hb : Listed (degreeOf k.terms) bundles L) {a : Eight}
    (ha : G (degreeOf k.terms) a fun n => ∏ s ∈ range k.terms.slots.val, (pointG _ n k.me.val - slotG k.terms n s))
    (off : alloc.vec.Vec Eight) (lo : off.val.length = k.terms.n.val)
    (ho : ∀ l < k.terms.n.val, G (degreeOf k.terms) off.val[l]! fun n => pointG _ n k.me.val - pointG _ n l) (these : Slice Usize) (c : ℕ)
    (ht : ∀ j < these.val.length, (these.val[j]!).val = c + j ∧ c + j < k.crews.val.length) (sums : Slice (alloc.vec.Vec U64))
    {y : ℕ → (n : ℕ) → ℕ → ℕ → GR (degreeOf k.terms) n} {p}
    (h0 : Sums _ L sums.val fun b n d i => y b n d i + ∑ a ∈ range c, coverTerm k r g L b n d i a)
    (hp : Holds p these.val.length (fun i => coverTape k (nats these.val)[i]! "seed-engine/cover-ring" r g) fun _ => 0) :
    bundle.ring_cover_loop2_loop0 ⟨0#usize, these.len⟩ k.crews bundles sums e a off these p ⦃ s =>
      Sums _ L s.val fun b n d i => y b n d i + ∑ a ∈ range (c + these.val.length), coverTerm k r g L b n d i a ⦄ := by
  have b := valid_bounds hk.valid
  unfold bundle.ring_cover_loop2_loop0
  refine index_loop _ (fun j (s : Slice (alloc.vec.Vec U64) × pads.Pads) =>
    (Sums _ L s.1.val fun b n d i => y b n d i + ∑ a ∈ range (c + j), coverTerm k r g L b n d i a) ∧ ∃ next, (∀ l, j ≤ l → next l = 0) ∧
      Holds s.2 these.val.length (fun i => coverTape k (nats these.val)[i]! "seed-engine/cover-ring" r g) next)
    _ _ _ _ (by simp) ⟨h0, _, fun _ _ => rfl, hp⟩ ?_ ?_
  · rintro j it it' ⟨s, p⟩ hj nx ⟨g1, next, hn, hp⟩
    have hj : j.val < these.val.length := by simpa using hj
    obtain ⟨t1, t2⟩ := ht _ hj
    simp only [bundle.ring_cover_loop2_loop0.body, nx, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec these j hj) ?_
    rintro _ rfl
    step as ⟨crew, hc⟩
    refine spec_bind (ring_word_spec he ha off.deref (y := fun l n => pointG _ n k.me.val - pointG _ n l) (by rw [deref_val]; omega)
      (by rw [deref_val, lo]; exact ho) crew) fun w hw => ?_
    refine spec_bind (add_ring_pads_spec W he j bundles hb hw s g1 hp hj (hn _ le_rfl)) ?_
    rintro ⟨p', s'⟩ ⟨q1, q2⟩
    refine (spec_ok _).2 ⟨_, rfl, q2.congr fun b _ n d i => ?_, _, fun l hl => ?_, q1⟩
    · rw [← add_assoc c, sum_range_succ, ← add_assoc, coverTerm, coverWord, deref_val, lo, Residue.nats_get, Residue.nats_get, t1,
        getElem!_pos k.crews.val _ t2, hc]
      simp only [t1]
    · rw [Function.update_of_ne (by omega), hn l (by omega)]
  · rintro it it' ⟨s, p⟩ nx ⟨h, -⟩
    simp only [bundle.ring_cover_loop2_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem ring_order (W : Words64) (n : Usize) (h : n.val ≤ 2 ^ 31) :
    bundle.ring_cover_loop1 ⟨0#usize, n⟩ (alloc.vec.Vec.new Usize) ⦃ r => nats r.val = List.range n.val ⦄ := order_spec W n h
theorem ring_off (k : keys.Keys) (hk : Keyed k) (he : IsSmall e (degreeOf k.terms)) (x : U8) (hx : x.val = k.me.val + 1) :
    bundle.ring_cover_loop0 ⟨0#usize, k.terms.n⟩ e x (alloc.vec.Vec.new Eight) ⦃ r => r.val.length = k.terms.n.val ∧
      ∀ l < k.terms.n.val, G (degreeOf k.terms) r.val[l]! fun n => pointG _ n k.me.val - pointG _ n l ⦄ := by
  have b := valid_bounds hk.valid
  have fit := points_fit hk.valid
  have me := hk.me
  have U := @usize_big
  unfold bundle.ring_cover_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec Eight) => r.val.length = j ∧
    ∀ l < j, G (degreeOf k.terms) r.val[l]! fun n => pointG _ n k.me.val - pointG _ n l) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' o hl nx ⟨lo, ho⟩
    simp only [bundle.ring_cover_loop0.body, nx, bind_tc_ok]
    refine point_spec' l (by omega) fun z hz => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (ring_zeros_spec he x _ (by omega) (by simp [Array.make]; omega)) fun a ha => ?_
    step as ⟨o', e'⟩
    refine ⟨_, rfl, by simp [e', lo], fun l' hl' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with c | rfl
    · have : o'.val[l']! = o.val[l']! := by rw [e']; simp_lists
      exact this ▸ ho l' c
    · have : o'.val[l.val]! = a := by rw [e']; simp_lists
      exact this ▸ ha.congr fun n => by simp [Array.make, nats, hx, hz, pointG]
  · intro it it' o nx ho
    simp only [bundle.ring_cover_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩

theorem ring_cover_spec (W : Words64) (k : keys.Keys) (r : Usize) (g : Array U8 64#usize) (hk : Keyed k) (bundles)
    (hb : Listed (degreeOf k.terms) bundles L) (sums : Slice (alloc.vec.Vec U64)) {y} (hs : Sums _ L sums.val y) :
    bundle.ring_cover k r g bundles sums ⦃ o => Sums _ L o.val fun b n d i =>
      y b n d i + coverRing k.terms k r.val (bytes g.val) (ringLen (degreeOf k.terms) (L.take b)) n d i ⦄ := by
  have M := umax W
  have four : lanes.LANES.val = 4 := by simp [lanes.LANES]
  have big := crews_lt hk
  have b := valid_bounds hk.valid
  have fit := points_fit hk.valid
  have me := hk.me
  unfold bundle.ring_cover
  refine spec_bind (small_spec _ hk.valid) fun e he => point_spec' k.me (by omega) fun x hx => ?_
  refine spec_bind (other_slots_spec k.terms _ hk.valid) fun v hv => spec_bind (zeros_others _ hk.valid he x (by omega) v hv) fun a ha => ?_
  have ha : G (degreeOf k.terms) a fun n => ∏ s ∈ range k.terms.slots.val, (pointG _ n k.me.val - slotG k.terms n s) := ha.congr fun n => by
    rw [erase_eq_of_notMem (by simp; omega), hx, pointG]
  refine spec_bind (ring_bytes_spec W he bundles hb) fun len hlen => spec_bind (ring_off k hk he x hx) fun off ⟨lf, hf⟩ => ?_
  refine spec_bind (ring_order W _ (by simpa using big)) fun order ho => ?_
  have lo : order.val.length = k.crews.val.length := by simpa using congrArg List.length ho
  have small := hb.len L.length
  rw [List.take_length] at small
  step as ⟨n, hn⟩
  have hn : n.val = (k.crews.val.length + 3) / 4 := by rw [hn, four]; simp [lo]
  unfold bundle.ring_cover_loop2
  refine index_loop _ (fun j (s : Slice (alloc.vec.Vec U64)) => Sums _ L s.val fun b n d i =>
    y b n d i + ∑ a ∈ range (min (4 * j) k.crews.val.length), coverTerm k r.val (bytes g.val) L b n d i a) _ _ _ _ (by simp)
    (hs.congr (by simp)) ?_ ?_
  · rintro j it it' s hj nx h
    simp only [bundle.ring_cover_loop2.body, nx, bind_tc_ok]
    rename' ha => hz
    step as ⟨a, ha⟩
    step as ⟨rest, e1, e2⟩
    refine spec_bind (Pₘ := fun t : Slice Usize => t.val = rest.val.take 4) ?_ fun these ht => ?_
    · split
      · exact (spec_ok _).2 (List.take_of_length_le (by scalar_tac)).symm
      · step as ⟨t, e3, e4⟩
        rw [e3, four]; simp [List.slice]
    have lt : these.val.length = min 4 (k.crews.val.length - 4 * j.val) := by rw [ht, e1]; simp [lo, ha, four]
    have at' : ∀ i < these.val.length, (these.val[i]!).val = 4 * j.val + i ∧ 4 * j.val + i < k.crews.val.length := fun i hi => by
      refine ⟨?_, by omega⟩
      have : these.val[i]! = order.val[4 * j.val + i]! := by rw [ht, e1, ha, four]; simp_lists
      rw [this, ← Residue.nats_get, ho]; simp_lists
    refine spec_bind (pads_covers_spec W k _ these r len g (by omega) (by omega) (by decide +kernel) fun b hb => ?_) fun p hp => ?_
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have := at' i hi
      rw [getElem!_pos these.val i hi] at this
      rw [hk.covers]; omega
    rw [show min (4 * j.val) k.crews.val.length = 4 * j.val by omega] at h
    refine spec_bind (cover_group W k _ _ hk he bundles hb hz off lf hf these _ at' s h hp) fun s' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show min (4 * (j.val + 1)) k.crews.val.length = 4 * j.val + these.val.length by omega]
  · rintro it it' s nx h
    simp only [bundle.ring_cover_loop2.body, nx, bind_tc_ok]
    rw [show min (4 * n.val) k.crews.val.length = k.crews.val.length by omega] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.SeedEngine.Batch.Words.Rings
