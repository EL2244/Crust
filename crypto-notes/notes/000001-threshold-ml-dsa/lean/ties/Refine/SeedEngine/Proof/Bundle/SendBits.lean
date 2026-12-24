import Refine.SeedEngine.Proof.Bundle.Form
import Refine.SeedEngine.Proof.Bundle.Cover
/-! # The bundle of bits -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Finset Classical
namespace Bits
variable {m n : ℕ} {P : Plan} {s : store.Store} {x : Mem}

theorem wipe (v : alloc.vec.Vec U64) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  spec_bind (Product.wipe_each _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial
/-- The lanes of slot t among the places l. -/
def lanes (P : Plan) (x : Mem) (t : ℕ) (l : List ℕ) : List K := (packedIn P .Bit t l).flatMap fun p => (masked x.points (step P p) .none).ks
theorem lanes_append (t : ℕ) (l : List ℕ) (p : ℕ) : lanes P x t (l ++ [p]) = lanes P x t l ++
    if (step P p).ring = .Bit ∧ (step P p).packed.map (·.val) = some t then (masked x.points (step P p) .none).ks else [] := by
  unfold lanes packedIn
  rw [List.filter_append, List.flatMap_append]
  split
  · rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using ‹_›)]; simp
  · rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using ‹_›)]; simp

theorem blocksSent_spec (W : Words64) (r points t : Usize) (e : small.Small) (blocks : alloc.vec.Vec U64) (len : Usize) (h : Regular P)
    (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hs : Stands P s x) (hp : PackedThere P x r.val) (he : IsSmall e (deg P))
    (hn : points.val = bundle P r.val .Bit) (ht : t.val < P.terms.slots.val) (hl : len.val = (places P r.val).length)
    (hb : Laid (deg P) points.val blocks.val []) :
    bundle.send_bits_loop0_loop0 ⟨0#usize, len⟩ P.steps P.rounds s r points e.m e.low blocks t 0#usize ⦃ b =>
      Laid (deg P) points.val b.val (slotBits P x r.val t.val) ⦄ := by
  have M := umax W
  have small := h.bundle_lt h1 h2 .Bit
  have room := h.lanes_le_bits (r := r.val) ht
  have h8 := h.deg_bounds.2
  have : deg P * bundle P r.val .Bit ≤ 8 * bundle P r.val .Bit := Nat.mul_le_mul_right _ h8
  rw [cap_eq] at small
  unfold bundle.send_bits_loop0_loop0
  refine index_loop _ (fun i (z : alloc.vec.Vec U64 × Usize) => Laid (deg P) points.val z.1.val (lanes P x t.val ((places P r.val).take i)) ∧
    (lanes P x t.val ((places P r.val).take i)).length = z.2.val ∧ z.2.val = lanesIn P .Bit t.val ((places P r.val).take i))
    _ _ _ _ (by simp) ⟨hb, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨b, a⟩ hi nx ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    rw [hl] at hi
    simp only [bundle.send_bits_loop0_loop0.body, nx, bind_tc_ok]
    refine place_at h r i h1 h2 hi fun p ep hp' _ => spec_bind (step_at p hp') ?_
    rintro _ rfl
    have mono := lanesIn_mono (P := P) .Bit t.val (List.take_sublist (i.val + 1) (places P r.val))
    rw [List.take_succ_eq_append_getElem hi, ← ep] at mono ⊢
    rw [lanes_append, lanesIn_append]
    rw [lanesIn_append] at mono
    refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec core.cmp.PartialEqUsize (fun _ _ => by simp)
      (step P p.val).packed (some t)) ?_
    rintro _ rfl
    have same : (step P p.val).packed = some t ↔ (step P p.val).packed.map (·.val) = some t.val := by
      cases (step P p.val).packed <;> simp [UScalar.eq_equiv]
    by_cases c : (step P p.val).packed = some t
    · rw [decide_eq_true c, if_pos rfl, ringEq_eq, bind_tc_ok]
      by_cases d : (step P p.val).ring = .Bit
      · rw [decide_eq_true d, if_pos rfl]
        rw [if_pos ⟨d, same.1 c⟩] at mono ⊢
        rw [if_pos ⟨d, same.1 c⟩]
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := h.steps _ hp'
        refine spec_bind (form_spec W e h hs he hp' d (hk t c).2.2.2.1
          (hp _ (ep ▸ List.getElem_mem hi) (by rw [c]; rfl))) fun v hv => ?_
        simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
        refine spec_bind (lay_spec W _ v.deref e.m a _ points h.degree he.2.1 g1 g2 hv.length (by simpa using hv.words)
          (fun j hj => by simpa using hv.lane_getD (by omega)) (by rw [hn]; omega) (by omega)) fun b' hb' => ?_
        refine spec_bind (wipe v) fun _ _ => ?_
        step as ⟨a', ha'⟩
        exact ⟨_, rfl, hb', by rw [List.length_append, hv.length]; dsimp only; omega, by dsimp only; omega⟩
      · rw [decide_eq_false d, if_neg Bool.false_ne_true, if_neg (fun u => d u.1), if_neg (fun u => d u.1), List.append_nil]
        exact (spec_ok _).2 ⟨_, rfl, g1, g2, g3⟩
    · rw [decide_eq_false c, if_neg Bool.false_ne_true, if_neg (fun u => c (same.2 u.2)), if_neg (fun u => c (same.2 u.2)), List.append_nil]
      exact (spec_ok _).2 ⟨_, rfl, g1, g2, g3⟩
  · rintro it it' ⟨b, a⟩ nx ⟨g1, -⟩
    simp only [bundle.send_bits_loop0_loop0.body, nx, bind_tc_ok]
    rw [hl, List.take_length] at g1
    exact (spec_ok _).2 ⟨_, rfl, g1⟩

theorem lane_slice {w b i : ℕ} (l : List U64) (hi : i < 64 * w) :
    lane m w (l.slice (b * m * w) ((b + 1) * m * w)) i = lane m w (l.drop (b * m * w)) i :=
  sum_congr rfl fun c hc => by
    have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt (mem_range.1 hc))
    rw [Nat.succ_mul] at this
    rw [bit_slice _ (by rw [show (b + 1) * m * w = b * m * w + m * w by ring, Nat.add_sub_cancel_left]; omega), bit_drop]

theorem join_spec {y : K} {l : List K} (e : small.Small) (w : Usize) (sum blocks : alloc.vec.Vec U64) (a : U8) (he : IsSmall e m)
    (hw : w.val = (n + 63) / 64) (hb : Laid m n blocks.val l) (hs : sum.val.length = m * w.val) (ha : IsE m a y) :
    bundle.send_bits_loop0_loop1 ⟨0#usize, e.m⟩ e.m e.low w sum blocks a ⦃ o => o.val.length = m * w.val ∧ ∀ i < n,
      lane m w.val o.val i = lane m w.val sum.val i + y * ∑ b ∈ range m, zeta m ^ b * l.getD (b * n + i) 0 ⦄ := by
  have hm := he.2.1
  have h8 := he.1.bounds.2.1
  obtain ⟨lb, hb⟩ := hb
  rw [← hw] at lb hb
  have big : m * m * w.val ≤ Usize.max := lb ▸ blocks.slice.property
  have U := @usize_big
  unfold bundle.send_bits_loop0_loop1
  refine index_loop _ (fun k (z : alloc.vec.Vec U64 × U8) => IsE m z.2 (zeta m ^ k * y) ∧ z.1.val.length = m * w.val ∧ ∀ i < n,
    lane m w.val z.1.val i = lane m w.val sum.val i + y * ∑ b ∈ range k, zeta m ^ b * l.getD (b * n + i) 0) _ _ _ _ (by simp)
    ⟨by show IsE m a (zeta m ^ 0 * y); rwa [pow_zero, one_mul], hs, by simp⟩ ?_ ?_
  · rintro b it it' ⟨o, f⟩ hk nx ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    rw [hm] at hk
    have k1 : (b.val + 1) * m ≤ m * m := Nat.mul_le_mul_right _ hk
    have k2 : m * m ≤ 8 * 8 := Nat.mul_le_mul h8 h8
    have k3 : (b.val + 1) * m * w.val ≤ m * m * w.val := Nat.mul_le_mul_right _ k1
    have k4 : (b.val + 1) * m * w.val = b.val * m * w.val + m * w.val := by ring
    have k5 : (b.val + 1) * m = b.val * m + m := by ring
    simp only [bundle.send_bits_loop0_loop1.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (Usize.mul_spec (x := b) (y := e.m) (by rw [hm]; omega)) fun i2 e2 => ?_
    refine spec_bind (Usize.mul_spec (x := i2) (y := w) (by rw [e2, hm]; omega)) fun i3 e3 => ?_
    step as ⟨i4, e4⟩
    refine spec_bind (Usize.mul_spec (x := i4) (y := e.m) (by rw [e4, hm]; omega)) fun i5 e5 => ?_
    refine spec_bind (Usize.mul_spec (x := i5) (y := w) (by rw [e5, e4, hm]; omega)) fun i6 e6 => ?_
    rw [e2, hm] at e3
    rw [e5, e4, hm] at e6
    step as ⟨v, v1, v2⟩
    have v2 : v.val.length = m * w.val := by have : v.val.length = _ := v2; omega
    refine spec_bind (add_scaled_spec e _ v w f he g1 g2 v2) fun o' ⟨p1, p2⟩ => spec_bind (double_spec e f he g1) fun f' p3 => ?_
    rw [← mul_assoc, ← pow_succ'] at p3
    refine (spec_ok _).2 ⟨_, rfl, p3, p1, fun i hi => ?_⟩
    have := p2 i (by omega)
    rw [v1, e3, e6, lane_slice _ (by omega), hb b.val hk i (by omega), if_pos hi] at this
    refine this.trans ?_
    rw [show lane m w.val o.slice.val i = _ from g3 i hi, sum_range_succ]; ring
  · rintro it it' ⟨o, f⟩ nx ⟨-, g2, g3⟩
    simp only [bundle.send_bits_loop0_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g2, hm ▸ g3⟩

theorem putSent_spec (W : Words64) (mm points w : Usize) (out : alloc.vec.Vec U8) (sum : alloc.vec.Vec U64) (hd : Degree m) (hm : mm.val = m)
    (h8 : 8 ∣ points.val) (hp : points.val < 2 ^ 40) (hw : w.val = (points.val + 63) / 64) (hs : sum.val.length = m * w.val)
    (ho : out.val.length < 2 ^ 58) :
    bundle.send_bits_loop1 ⟨0#usize, mm⟩ out points w sum ⦃ o =>
      bytes o.val = bytes out.val ++ planeBytes m ((List.range points.val).map (lane m w.val sum.val)) ⦄ := by
  have M := umax W
  have b8 := hd.bounds.2.1
  unfold bundle.send_bits_loop1
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length ≤ out.val.length + k * 2 ^ 40 ∧ bytes o.val = bytes out.val ++
    (List.range k).flatMap fun c => pack 1 (((List.range points.val).map (lane m w.val sum.val)).map fun y => ((coords m y).testBit c).toNat))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' o hc nx ⟨g1, g2⟩
    rw [hm] at hc
    have k1 : (c.val + 1) * w.val ≤ m * w.val := Nat.mul_le_mul_right _ hc
    have k2 : m * w.val ≤ 8 * w.val := Nat.mul_le_mul_right _ b8
    have k3 : (c.val + 1) * w.val = c.val * w.val + w.val := by ring
    simp only [bundle.send_bits_loop1.body, nx, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (x := c) (y := w) (by omega)) fun i1 e1 => ?_
    step as ⟨i2, e2⟩
    refine spec_bind (Usize.mul_spec (x := i2) (y := w) (by rw [e2]; omega)) fun i3 e3 => ?_
    rw [e2] at e3
    step as ⟨v, v1, v2⟩
    have v2 : v.val.length = w.val := by have : v.val.length = _ := v2; omega
    refine spec_bind (put_bits_spec W o v points (by omega) (by omega) (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have := congrArg List.length ho'
      simp only [bytes_length, List.length_append, le_length] at this
      omega
    · rw [ho', g2, List.range_succ (n := c.val), List.flatMap_append, List.flatMap_singleton, List.append_assoc, v1, e1, e3, hw,
        plane_bytes hd h8 hc _ (hw ▸ hs)]
  · rintro it it' o nx ⟨-, g2⟩
    simp only [bundle.send_bits_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ g2⟩

theorem slots_spec (W : Words64) (r points w j : Usize) (e : small.Small) (sum blocks : alloc.vec.Vec U64) (h : Regular P)
    (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hs : Stands P s x) (hp : PackedThere P x r.val) (he : IsSmall e (deg P))
    (hn : points.val = bundle P r.val .Bit) (hw : w.val = (points.val + 63) / 64) (hj : j.val < P.terms.n.val)
    (ls : sum.val = List.replicate (deg P * w.val) 0#u64) (lb : blocks.val.length = deg P * deg P * w.val) :
    bundle.send_bits_loop0 ⟨0#usize, P.terms.slots⟩ j P s r P.terms.n P.terms.f P.terms.holders P.terms.long P.terms.slots points e.m e.low w
      sum blocks ⦃ o _ => o.val.length = deg P * w.val ∧ ∀ i < points.val, lane (deg P) w.val o.val i =
        ∑ t ∈ range P.terms.slots.val, indicator P.terms.slots.val (slotE P.terms) t (pointE (deg P) j.val) *
          ∑ b ∈ range (deg P), zeta (deg P) ^ b * (slotBits P x r.val t).getD (b * points.val + i) 0 ⦄ := by
  have n31 := h.n_le
  unfold bundle.send_bits_loop0
  refine index_loop _ (fun k (z : alloc.vec.Vec U64 × alloc.vec.Vec U64) => z.2.val.length = deg P * deg P * w.val ∧
    z.1.val.length = deg P * w.val ∧ ∀ i < points.val, lane (deg P) w.val z.1.val i =
      ∑ t ∈ range k, indicator P.terms.slots.val (slotE P.terms) t (pointE (deg P) j.val) *
        ∑ b ∈ range (deg P), zeta (deg P) ^ b * (slotBits P x r.val t).getD (b * points.val + i) 0) _ _ _ _ (by simp)
    ⟨lb, by simp [ls], fun i _ => by simp [ls, lane, bit_zeros]⟩ ?_ ?_
  · rintro t it it' ⟨o, b⟩ ht nx ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    simp only [bundle.send_bits_loop0.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (core.slice.Slice.fill.spec _ _ _ ((spec_ok _).2 rfl)) fun z ⟨z1, z2⟩ => ?_
    step as ⟨a, ha⟩
    refine spec_bind (places_at a ha h1 h2) fun v hv => ?_
    refine spec_bind (blocksSent_spec W r points t e ⟨z⟩ v.len h h1 h2 hs hp he hn ht (by rw [← hv]; simp)
      (laid_zero (hw ▸ z1.trans g1) fun u hu => List.eq_of_mem_replicate (by rwa [vec_mk_val, z2] at hu))) fun b' hb' => ?_
    have cj := cast_point (j := j) (by omega)
    step as ⟨y, ey⟩
    refine spec_bind (indicator_spec P.terms t y h.terms ht (isE_point (points_fit h.terms) hj (by omega))) fun f hf => ?_
    refine spec_bind (join_spec e w o b' f he hw hb' g2 hf) fun o' ⟨p1, p2⟩ => (spec_ok _).2 ⟨_, rfl, hw ▸ hb'.1, p1, fun i hi => ?_⟩
    rw [sum_range_succ, ← g3 i hi]
    exact p2 i hi
  · rintro it it' ⟨o, b⟩ nx ⟨-, g2, g3⟩
    simp only [bundle.send_bits_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g2, g3⟩
end Bits
open Bits

theorem send_bits_spec (W : Words64) {P : Plan} {k : keys.Keys} {s : store.Store} {x : Mem} (r : Usize) (g : Array U8 64#usize)
    (out : alloc.vec.Vec U8) (h : Regular P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hk : Keyed k) (ht : k.terms = P.terms)
    (hs : Stands P s x) (hp : PackedThere P x r.val) (ho : out.val.length < 2 ^ 58) :
    bundle.send_bits k P s r (some g) out ⦃ o => bytes o.val = bytes out.val ++
      planeBytes (deg P) ((List.range (bundle P r.val .Bit)).map (bitPoint k P x r.val (bytes g.val))) ⦄ := by
  have M := umax W
  have small := h.bundle_lt h1 h2 .Bit
  have b8 := h.deg_bounds.2
  rw [cap_eq] at small
  unfold bundle.send_bits
  refine spec_bind (bundle_spec W P r .Bit h h1 h2) fun points hn => ?_
  split
  · have : bundle P r.val .Bit = 0 := by rw [← hn, ‹points = _›]; rfl
    rw [this, spec_ok]
    simp [planeBytes, pack, le]
  rw [ht]
  refine spec_bind (small_spec _ h.terms) fun e he => ?_
  have he : IsSmall e (deg P) := he
  have hm := he.2.1
  step as ⟨w, hw⟩
  have hw : w.val = (points.val + 63) / 64 := hw
  have k1 : deg P * w.val ≤ 8 * w.val := Nat.mul_le_mul_right _ b8
  have k2 : deg P * deg P ≤ 8 * 8 := Nat.mul_le_mul b8 b8
  have k3 : deg P * deg P * w.val ≤ 8 * 8 * w.val := Nat.mul_le_mul_right _ k2
  refine spec_bind (Usize.mul_spec (x := e.m) (y := w) (by rw [hm]; omega)) fun i e0 => ?_
  refine spec_bind (fromElem_spec _ _ rfl i) fun sum ls => ?_
  refine spec_bind (Usize.mul_spec (x := e.m) (y := e.m) (by rw [hm]; omega)) fun i1 e1 => ?_
  refine spec_bind (Usize.mul_spec (x := i1) (y := w) (by rw [e1, hm]; omega)) fun i2 e2 => ?_
  refine spec_bind (fromElem_spec _ _ rfl i2) fun blocks lb => ?_
  refine spec_bind (slots_spec W r points w k.me e sum blocks h h1 h2 hs hp he hn hw (ht ▸ hk.me) (by rw [ls, e0, hm])
    (by rw [lb, List.length_replicate, e2, e1, hm])) ?_
  rintro ⟨o, b⟩ ⟨g1, g2⟩
  have h8 : 8 ∣ points.val := hn ▸ Framed.eight_dvd
  have dk : degreeOf k.terms = deg P := by rw [ht]; rfl
  have key : (do let c ← bundle.cover k r g points o.slice; ok ⟨c⟩ : Result (alloc.vec.Vec U64)) ⦃ z => z.val.length = deg P * w.val ∧
      ∀ i < points.val, lane (deg P) w.val z.val i = bitPoint k P x r.val (bytes g.val) i ⦄ := by
    refine spec_bind (cover_spec W k r g points o.slice hk h8 (by omega) (by rw [dk, ← hw]; exact g1)) fun c ⟨c1, c2⟩ =>
      (spec_ok _).2 ⟨c1.trans g1, fun i hi => ?_⟩
    have := c2 i hi
    rw [dk, ← hw, show lane (deg P) w.val o.slice.val i = _ from g2 i hi, hn] at this
    exact this
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind key fun z ⟨z1, z2⟩ => ?_
  refine spec_bind (putSent_spec W e.m points w out z h.degree hm h8 (by omega) hw z1 ho) fun o' ho' => ?_
  refine spec_bind (wipe z) fun _ _ => spec_bind (wipe b) fun _ _ => (spec_ok _).2 ?_
  rw [ho', ← hn, List.map_congr_left fun i hi => z2 i (List.mem_range.1 hi)]

end Refine.SeedEngine.Batch.Proof
