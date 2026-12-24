import Refine.SeedEngine.Proof.Rings.Lay
import Refine.SeedEngine.Proof.Rings.Sizes
import Refine.SeedEngine.Proof.Rings.Terms
/-! # A bundle modulo 2^n before its cover -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Classical
variable {m : ℕ} {s s' s'' : store.Store} {P : Plan} {e : small.Small}

theorem starred_points {l} (h : Starred m s s' l) : s'.points = s.points := by
  obtain ⟨_, e, -⟩ := h
  rw [e]
theorem starred_refl : Starred m s s [] := ⟨[], rfl, by simp, .nil⟩
theorem starred_trans {l l'} (h : Starred m s s' l) (h' : Starred m s' s'' l') : Starred m s s'' (l ++ l') := by
  have p := starred_points h
  obtain ⟨u, e1, e2, e3⟩ := h
  obtain ⟨v, f1, f2, f3⟩ := h'
  refine ⟨u ++ v, by rw [f1, e1], by rw [f2, e2, List.append_assoc], ?_⟩
  rw [List.filterMap_append]
  exact List.rel_append e3 (p ▸ f3)
theorem starred_length {l} (h : Starred m s s' l) : s'.stars.val.length ≤ s.stars.val.length + l.length := by
  obtain ⟨u, -, e2, e3⟩ := h
  rw [e2, List.length_append, e3.length_eq]
  exact Nat.add_le_add_left (List.length_filterMap_le ..) _
theorem wipe_words (v : alloc.vec.Vec U64) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  obtain ⟨l, h⟩ := Refine.Mldsa.each_returns _ Refine.Mldsa.u64_returns v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, h]

theorem packedZ_append (n t : ℕ) (l : List ℕ) (p : ℕ) : packedZ P n t (l ++ [p]) = packedZ P n t l ++
    if bitsIn (step P p).ring = n ∧ (step P p).packed.map (·.val) = some t then [p] else [] := by
  unfold packedZ
  rw [List.filter_append]
  split
  · rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using ‹_›)]; simp
  · rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using ‹_›)]; simp
/-- The lanes of a place, and those of slot t among the places l. -/
def lanesOf (P : Plan) (x : List store.Data) (n p : ℕ) : List (GR (degreeOf P.terms) n) :=
  (List.range (step P p).count.val).map (maskedAt (ringAt (degreeOf P.terms) n x) (polys (degreeOf P.terms) x) (step P p))
theorem lanes_length (x : List store.Data) (n t : ℕ) (l : List ℕ) : ((packedZ P n t l).flatMap (lanesOf P x n)).length = lanesZ P n t l := by
  simp [lanesZ, lanesOf, List.length_flatMap]
theorem count_lt {r : ℕ} (h : RoundOk P r) {p : ℕ} (hp : p ∈ places P r) : (step P p).count.val < cap :=
  (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hp)).trans_lt h.size.2

theorem ring_blocks_spec (W : Words64) (r t n points : Usize) (blocks : Slice U64) (h : RoundOk P r.val) (he : IsSmall e (degreeOf P.terms))
    (h1 : 1 ≤ n.val) (h2 : n.val ≤ 41) (room : lanesZ P n.val t.val (places P r.val) ≤ degreeOf P.terms * points.val) (hp : points.val < cap)
    (hs : s.stars.val.length + cap < 2 ^ 60)
    (there : ∀ p ∈ packedZ P n.val t.val (places P r.val), RingThere (degreeOf P.terms) s.points.val (step P p))
    (hb : Laid (degreeOf P.terms) n.val points.val blocks.val []) :
    bundle.ring_blocks e P s (r, t) (n, points) blocks ⦃ a s' b => a.val = lanesZ P n.val t.val (places P r.val) ∧
      Starred (degreeOf P.terms) s s' ((packedZ P n.val t.val (places P r.val)).map fun p => (n.val, step P p)) ∧
      Laid (degreeOf P.terms) n.val points.val b.val (slotRing P s.points.val r.val n.val t.val) ⦄ := by
  have M := umax W
  have b8 := valid_bounds h.terms
  have big : degreeOf P.terms * points.val ≤ 8 * points.val := Nat.mul_le_mul_right _ b8.2.2.2.2
  have lp := h.size.1
  obtain ⟨r1, r2⟩ := h.round
  rw [cap_eq] at hp hs lp
  unfold bundle.ring_blocks
  step as ⟨a, ha⟩
  step with places_at a ha r1 r2 as ⟨v, hv⟩
  have lv : v.len.val = (places P r.val).length := by rw [← hv]; simp
  unfold bundle.ring_blocks_loop
  refine index_loop _ (fun i (z : store.Store × Slice U64 × Usize) => z.2.2.val = lanesZ P n.val t.val ((places P r.val).take i) ∧
    Starred (degreeOf P.terms) s z.1 ((packedZ P n.val t.val ((places P r.val).take i)).map fun p => (n.val, step P p)) ∧
    Laid (degreeOf P.terms) n.val points.val z.2.1.val ((packedZ P n.val t.val ((places P r.val).take i)).flatMap (lanesOf P s.points.val n.val)))
    _ _ _ _ (by simp) ⟨rfl, starred_refl, hb⟩ ?_ ?_
  · rintro i it it' ⟨u, b, a⟩ hi nx ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    rw [lv] at hi
    simp only [bundle.ring_blocks_loop.body, nx, bind_tc_ok]
    refine round_at r i h hi ?_
    have mono := lanesZ_mono (P := P) n.val t.val (List.take_sublist (i.val + 1) (places P r.val))
    have mem := List.getElem_mem hi
    rw [List.take_succ_eq_append_getElem hi] at mono ⊢
    generalize (places P r.val)[i.val] = p at *
    rw [lanesZ_append] at mono ⊢
    rw [packedZ_append]
    refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec core.cmp.PartialEqUsize (fun _ _ => by simp)
      (step P p).packed (some t)) ?_
    rintro _ rfl
    by_cases c : (step P p).packed = some t
    · rw [decide_eq_true c, if_pos rfl, ringEq_eq, bind_tc_ok]
      by_cases d : (step P p).ring = .Z n
      · have both : bitsIn (step P p).ring = n.val ∧ (step P p).packed.map (·.val) = some t.val := ⟨(ring_is _ n h1).1 d, (packed_is _ t).1 c⟩
        rw [decide_eq_true d, if_pos rfl]
        rw [if_pos both] at mono ⊢
        rw [if_pos both]
        have pts := starred_points g2
        have ls := starred_length g2
        rw [List.length_map] at ls
        have : (packedZ P n.val t.val ((places P r.val).take i.val)).length ≤ (places P r.val).length :=
          (List.length_filter_le ..).trans (List.length_take_le' ..)
        refine spec_bind (ringForms_holds W e _ u _ n he (by omega) (count_lt h mem) (by omega)
          (pts ▸ there p (List.mem_filter.2 ⟨mem, decide_eq_true both⟩))) ?_
        rintro ⟨x, u'⟩ ⟨x1, -, x3, x4⟩
        rw [pts] at x4
        refine spec_bind (lay_ring_spec W b x.deref e.m a _ points (v := lanesOf P s.points.val n.val p) b8.2.2.2.2 he.2.1 g3
          (by rw [lanes_length, g1]) (by simp [lanesOf]) (by simpa using x1)
          (fun j hj => by rw [deref_val, x4 j hj]; simp [lanesOf, List.getD_eq_getElem?_getD, hj]) (by omega) (by omega)) fun b' hb' => ?_
        refine spec_bind (wipe_words x) fun _ _ => ?_
        step as ⟨a', ha'⟩
        refine ⟨_, rfl, by dsimp only; omega, ?_, ?_⟩
        · rw [List.map_append]; exact starred_trans g2 x3
        · rw [List.flatMap_append, List.flatMap_singleton]; exact hb'
      · have no : ¬ (bitsIn (step P p).ring = n.val ∧ (step P p).packed.map (·.val) = some t.val) := fun u => d ((ring_is _ n h1).2 u.1)
        rw [decide_eq_false d, if_neg Bool.false_ne_true, if_neg no, if_neg no, List.append_nil]
        exact (spec_ok _).2 ⟨_, rfl, g1, g2, g3⟩
    · have no : ¬ (bitsIn (step P p).ring = n.val ∧ (step P p).packed.map (·.val) = some t.val) := fun u => c ((packed_is _ t).2 u.2)
      rw [decide_eq_false c, if_neg Bool.false_ne_true, if_neg no, if_neg no, List.append_nil]
      exact (spec_ok _).2 ⟨_, rfl, g1, g2, g3⟩
  · rintro it it' ⟨u, b, a⟩ nx g
    simp only [bundle.ring_blocks_loop.body, nx, bind_tc_ok]
    rw [lv, List.take_length] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem add_blocks_spec (he : IsSmall e m) (sum blocks : Slice U64) (f : Array Eight 8#usize) (k n : Usize) {count : ℕ} {y : (n : ℕ) → GR m n}
    {l : List (GR m n.val)} (hn : n.val ≤ 64) (hk : k.val ≤ m) (hs : sum.val.length = m * count) (hb : Laid m n.val count blocks.val l)
    (hf : ∀ d < m, G m f.val[d]! fun n => y n * genG m n ^ d) :
    bundle.add_blocks e sum blocks f k n ⦃ o => o.val.length = m * count ∧ ∀ i < count, laneG m n.val count o.val i =
      laneG m n.val count sum.val i + y n.val * ∑ d ∈ range k.val, genG m n.val ^ d * l.getD (d * count + i) 0 ⦄ := by
  have h8 := he.1.bounds.2.1
  obtain ⟨lb, hb⟩ := hb
  have big : m * m * count ≤ Usize.max := lb ▸ blocks.property
  have U := @usize_big
  have ls : sum.len.val = m * count := by simpa using hs
  unfold bundle.add_blocks bundle.add_blocks_loop
  refine index_loop _ (fun j (o : Slice U64) => o.val.length = m * count ∧ ∀ i < count, laneG m n.val count o.val i =
      laneG m n.val count sum.val i + y n.val * ∑ d ∈ range j, genG m n.val ^ d * l.getD (d * count + i) 0) _ _ _ _ (by simp)
    ⟨hs, by simp⟩ ?_ ?_
  · rintro d it it' o hd nx ⟨g1, g2⟩
    have k1 : (d.val + 1) * (m * count) ≤ m * (m * count) := Nat.mul_le_mul_right _ (by omega)
    have k2 : (d.val + 1) * (m * count) = d.val * (m * count) + m * count := by ring
    rw [← mul_assoc m] at k1
    simp only [bundle.add_blocks_loop.body, nx, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (x := d) (y := sum.len) (by rw [ls]; omega)) fun i1 e1 => ?_
    step as ⟨i2, e2⟩
    refine spec_bind (Usize.mul_spec (x := i2) (y := sum.len) (by rw [e2, ls]; omega)) fun i3 e3 => ?_
    rw [ls] at e1
    rw [e2, ls] at e3
    step as ⟨v, v1, v2⟩
    have v2 : v.val.length = m * count := by have : v.val.length = _ := v2; omega
    refine spec_bind (Residue.at_spec f d (by show _ < 8; omega)) ?_
    rintro _ rfl
    refine spec_bind (g_scaled he o v (hf d.val (by omega)) n hn v2 g1) fun o' ⟨p1, p2⟩ => (spec_ok _).2 ⟨_, rfl, p1, fun i hi => ?_⟩
    rw [p2 i hi, g2 i hi, sum_range_succ, ← hb d.val (by omega) i hi,
      laneG_congr (l := v.val) (l' := blocks.val.drop (d.val * (m * count))) (count' := count) (i' := i) fun c hc => by
        have := plane_lt hc hi
        rw [v1, e1, e3, Residue.nats_get, Residue.nats_get]
        simp only [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take]
        rw [if_pos (by omega)]]
    ring
  · rintro it it' o nx g
    simp only [bundle.add_blocks_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

/-- The packed places modulo 2^n of the first k slots. -/
def sentIn (P : Plan) (r n k : ℕ) : List (ℕ × Step) := (List.range k).flatMap fun t => (packedZ P n t (places P r)).map fun p => (n, step P p)
theorem sentIn_length {r : ℕ} (h : RoundOk P r) (n k : ℕ) : (sentIn P r n k).length ≤ k * cap := by
  induction k with
  | zero => simp [sentIn]
  | succ k ih =>
    have : (packedZ P n k (places P r)).length ≤ cap := (List.length_filter_le ..).trans h.size.1.le
    rw [sentIn, List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, List.length_map, Nat.succ_mul]
    exact Nat.add_le_add ih this

theorem ring_bundle_spec (W : Words64) (r n points : Usize) (f : Slice (Array Eight 8#usize)) (j : ℕ) (h : RoundOk P r.val)
    (he : IsSmall e (degreeOf P.terms)) (hb : (n.val, points.val) ∈ ringBundles P r.val) (hs : s.stars.val.length + 17 * cap < 2 ^ 60)
    (there : ∀ a ∈ sentIn P r.val n.val P.terms.slots.val, RingThere (degreeOf P.terms) s.points.val a.2)
    (lf : f.val.length = P.terms.slots.val) (hf : ∀ t < P.terms.slots.val, ∀ d < degreeOf P.terms,
      G (degreeOf P.terms) (f.val[t]!).val[d]! fun n => indicator P.terms.slots.val (slotG P.terms n) t (pointG _ n j) * genG _ n ^ d) :
    bundle.ring_bundle e P s r (n, points) f ⦃ o s' => o.val.length = degreeOf P.terms * points.val ∧
      Starred (degreeOf P.terms) s s' (sentIn P r.val n.val P.terms.slots.val) ∧
      ∀ i < points.val, laneG _ n.val points.val o.val i = barePoint P s.points.val r.val j n.val points.val i ⦄ := by
  have M := umax W
  have b8 := valid_bounds h.terms
  obtain ⟨n1, n2, -, n4, n5⟩ := bundle_facts h hb
  dsimp only at n1 n2 n4 n5
  have hm := he.2.1
  have c32 := cap_eq
  have big : degreeOf P.terms * points.val ≤ 8 * points.val := Nat.mul_le_mul_right _ b8.2.2.2.2
  have big2 : degreeOf P.terms * degreeOf P.terms ≤ 8 * 8 := Nat.mul_le_mul b8.2.2.2.2 b8.2.2.2.2
  have big3 : degreeOf P.terms * degreeOf P.terms * points.val ≤ 8 * 8 * points.val := Nat.mul_le_mul_right _ big2
  unfold bundle.ring_bundle
  refine spec_bind (Usize.mul_spec (x := e.m) (y := points) (by rw [hm]; omega)) fun i0 e0 => ?_
  refine spec_bind (fromElem_spec _ _ rfl i0) fun sum hsum => ?_
  refine spec_bind (Usize.mul_spec (x := e.m) (y := e.m) (by rw [hm]; omega)) fun i1 e1 => ?_
  refine spec_bind (Usize.mul_spec (x := i1) (y := points) (by rw [e1, hm]; omega)) fun i2 e2 => ?_
  refine spec_bind (fromElem_spec _ _ rfl i2) fun blocks hblocks => ?_
  rw [hm] at e0
  rw [e1, hm] at e2
  refine spec_bind (Pₘ := fun z : store.Store × alloc.vec.Vec U64 × alloc.vec.Vec U64 => z.2.1.val.length = degreeOf P.terms * points.val ∧
      Starred (degreeOf P.terms) s z.1 (sentIn P r.val n.val P.terms.slots.val) ∧
      ∀ i < points.val, laneG _ n.val points.val z.2.1.val i = barePoint P s.points.val r.val j n.val points.val i) ?_ ?_
  swap
  · rintro ⟨u, o, b⟩ g
    exact spec_bind (wipe_words b) fun _ _ => (spec_ok _).2 g
  unfold bundle.ring_bundle_loop
  refine index_loop _ (fun k (z : store.Store × alloc.vec.Vec U64 × alloc.vec.Vec U64) =>
    z.2.2.val.length = degreeOf P.terms * degreeOf P.terms * points.val ∧ z.2.1.val.length = degreeOf P.terms * points.val ∧
      Starred (degreeOf P.terms) s z.1 (sentIn P r.val n.val k) ∧ ∀ i < points.val, laneG _ n.val points.val z.2.1.val i =
        ∑ t ∈ range k, indicator P.terms.slots.val (slotG P.terms n.val) t (pointG _ n.val j) * ∑ d ∈ range (degreeOf P.terms),
          genG _ n.val ^ d * (slotRing P s.points.val r.val n.val t).getD (d * points.val + i) 0) _ _ _ _ (by simp)
    ⟨by simp [hblocks, e2], by simp [hsum, e0], starred_refl,
      fun i _ => laneG_zero fun x hx => List.eq_of_mem_replicate (hsum ▸ hx)⟩ ?_ ?_
  · rintro t it it' ⟨u, o, b⟩ ht nx ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    have ht : t.val < P.terms.slots.val := by simpa [lf] using ht
    simp only [bundle.ring_bundle_loop.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (core.slice.Slice.fill.spec _ _ _ ((spec_ok _).2 rfl)) fun z ⟨_, hz⟩ => ?_
    have pts := starred_points g3
    have ls := starred_length g3
    have := sentIn_length h n.val t.val
    have : t.val * cap ≤ 16 * cap := Nat.mul_le_mul_right _ (by omega)
    refine spec_bind (ring_blocks_spec (s := u) W r t n points z h he n1 n2 (n5 _ ht) n4 (by omega) (fun p hp => pts ▸ there (n.val, step P p)
      (List.mem_flatMap.2 ⟨t.val, List.mem_range.2 ht, List.mem_map_of_mem hp⟩))
      (laid_zero (by rw [hz, List.length_replicate]; exact g1) fun x hx => List.eq_of_mem_replicate (hz ▸ hx))) ?_
    rintro ⟨a, u', b'⟩ ⟨x1, x2, x3⟩
    rw [pts] at x3
    refine spec_bind (Residue.slice_at_spec f t (lf ▸ ht)) ?_
    rintro _ rfl
    refine spec_bind (Pₘ := fun k : Usize => k.val = if 0 < a.val then degreeOf P.terms else 0) ?_ fun k hk => ?_
    · have c : (UScalar.cast_fromBool .Usize (decide (a > 0#usize))).val = if 0 < a.val then 1 else 0 := by
        rw [UScalar.cast_fromBool_val_eq]; by_cases c : 0 < a.val <;> simp [c]
      refine spec_mono (Usize.mul_spec (x := e.m) (by rw [c, hm]; split <;> omega)) fun k hk => by rw [hk, c, hm]; split <;> simp
    refine spec_bind (add_blocks_spec he o.slice _ _ k n (l := slotRing P s.points.val r.val n.val t.val) (by omega) (by rw [hk]; split <;> omega) g2
      (by simpa using x3) (hf _ ht)) fun o' ⟨p1, p2⟩ => (spec_ok _).2 ⟨_, rfl, x3.1, p1, ?_, fun i hi => ?_⟩
    · rw [sentIn, List.range_succ, List.flatMap_append, List.flatMap_singleton]; exact starred_trans g3 x2
    · refine (p2 i hi).trans ?_
      rw [sum_range_succ, ← g4 i hi, hk]
      split
      · rfl
      · have : slotRing P s.points.val r.val n.val t.val = [] :=
          List.eq_nil_of_length_eq_zero ((lanes_length s.points.val n.val t.val _).trans (by omega))
        simp only [this, List.getD_nil, mul_zero, sum_const_zero]; rfl
  · rintro it it' ⟨u, o, b⟩ nx ⟨-, g⟩
    simp only [bundle.ring_bundle_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show f.len.val = P.terms.slots.val by simpa using lf] at g

end Refine.SeedEngine.Batch.Words.Rings
