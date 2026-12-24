import Refine.SeedEngine.Proof.Bundle.Lay
import Refine.SeedEngine.Proof.Bundle.Order
import Refine.SeedEngine.Proof.Pads
import Refine.SeedEngine.Proof.Keys
/-! # The cover of a bundle of bits -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
open Common (Bytes)
open Refine.Mldsa (read)

namespace Cover
theorem wipe_each {Z : Type} (f : Z → Result Z) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih => unfold zeroize.each; exact spec_bind (h x) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
theorem wipe_words (v : alloc.vec.Vec U64) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  spec_bind (wipe_each _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial
theorem number_xor {a b : Bytes} (h : a.length = b.length) : number (xorBytes a b) = number a ^^^ number b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [xorBytes, Rust.number]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have lt : x.val ^^^ y.val < 2 ^ 8 := Nat.xor_lt_two_pow x.isLt y.isLt
      have e := ih (b := b) (by simpa using h)
      rw [xorBytes] at e
      rw [xorBytes, List.zipWith_cons_cons, number_cons, number_cons, number_cons, e, Fin.val_ofNat, Nat.mod_eq_of_lt (show _ < 256 from lt)]
      refine Nat.eq_of_testBit_eq fun i => ?_
      have key : ∀ a b : ℕ, b < 2 ^ 8 → (b + 256 * a).testBit i = if i < 8 then b.testBit i else a.testBit (i - 8) :=
        fun a b hb => by rw [add_comm]; exact Nat.testBit_two_pow_mul_add a hb i
      rw [Nat.testBit_xor, key _ _ lt, key _ _ x.isLt, key _ _ y.isLt]
      split <;> rw [Nat.testBit_xor]
theorem planePoint_xor {a b : Bytes} (h : a.length = b.length) (m n i : ℕ) :
    planePoint m n (xorBytes a b) i = planePoint m n a i + planePoint m n b i := by
  rw [planePoint, planePoint, planePoint, ← Finset.sum_add_distrib, number_xor h]
  exact Finset.sum_congr rfl fun c _ => by rw [Nat.testBit_xor, castK_xor, add_mul]
theorem planePoint_zero {l : List U8} {k : ℕ} (h : l = List.replicate k 0#u8) (m n i : ℕ) : planePoint m n (bytes l) i = 0 := by
  have : number (bytes l) = 0 := by
    subst h
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, bytes_cons, number_cons, ih]; rfl
  simp [planePoint, this]

theorem sum_perm (F : ℕ → K) {l : List ℕ} {n : ℕ} (h : l.Perm (List.range n)) :
    ∑ u ∈ Finset.range l.length, F l[u]! = ∑ b ∈ Finset.range n, F b := by
  have : ∑ u ∈ Finset.range l.length, F l[u]! = (l.map F).sum := by
    rw [Finset.sum_range, ← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
    simp
  rw [this, (h.map _).sum_eq]
  rfl

/-- After t keys, the points of out and the pads x that wait for their weight add up to the first t terms. -/
def Sofar (m n : ℕ) (wts : List ℕ) (base : ℕ → K) (term : ℕ → ℕ → K) (t : ℕ) (out : List U64) (x : List U8) : Prop :=
  out.length = m * ((n + 63) / 64) ∧ x.length = m * n / 8 ∧ ∀ i < n,
    lane m ((n + 63) / 64) out i + inE m wts[t]! * planePoint m n (bytes x) i = base i + ∑ u ∈ Finset.range t, term u i

theorem group_spec (W : Words64) {m : ℕ} (e : small.Small) (he : IsSmall e m) (points w first c : Usize) (order : alloc.vec.Vec Usize)
    (weights : alloc.vec.Vec U8) (out : Slice U64) (planes : alloc.vec.Vec U64) (x : alloc.vec.Vec U8) (p : pads.Pads) (T : ℕ → Tape)
    {base : ℕ → K} {term : ℕ → ℕ → K} (h8 : 8 ∣ points.val) (hp : points.val < 2 ^ 40) (hw : w.val = (points.val + 63) / 64)
    (hl : weights.val.length = order.val.length) (hs : ∀ a ∈ weights.val, a.val < 2 ^ m) (hc : 4 * first.val + c.val ≤ order.val.length)
    (hT : ∀ k < c.val, ∀ i, term (4 * first.val + k) i =
      planePoint m points.val (read (T k) 0 (m * points.val / 8)) i * inE m (nats weights.val)[4 * first.val + k]!)
    (hH : Holds p c.val T fun _ => 0) (hpl : planes.val.length = m * w.val)
    (h : Sofar m points.val (nats weights.val) base term (4 * first.val) out.val x.val) :
    bundle.cover_loop2_loop0 ⟨0#usize, c⟩ points out e.m e.low w order weights planes (.Bytes x) first p ⦃ o pl s =>
      pl.val.length = m * w.val ∧ ∃ y, s = .Bytes y ∧ Sofar m points.val (nats weights.val) base term (4 * first.val + c.val) o.val y.val ⦄ := by
  have hm := he.1.bounds.2.1
  have L : lanes.LANES.val = 4 := by simp [lanes.LANES]
  have big : order.val.length ≤ Usize.max := order.property
  have small : m * points.val / 8 ≤ 2 ^ 56 := by
    have : m * points.val ≤ 8 * 2 ^ 40 := Nat.mul_le_mul hm hp.le
    omega
  unfold bundle.cover_loop2_loop0
  refine index_loop _ (fun k (s : Slice U64 × alloc.vec.Vec U64 × terms.Part × pads.Pads) => s.2.1.val.length = m * w.val ∧
    (∃ next, Holds s.2.2.2 c.val T next ∧ ∀ l, k ≤ l → next l = 0) ∧
    ∃ y, s.2.2.1 = .Bytes y ∧ Sofar m points.val (nats weights.val) base term (4 * first.val + k) s.1.val y.val) _ _ _ _ (by simp)
    ⟨hpl, ⟨_, hH, fun _ _ => rfl⟩, x, rfl, by simpa using h⟩ ?_ ?_
  · rintro k it it' ⟨o, pl, s, q⟩ hk n ⟨g1, ⟨next, g2, g3⟩, y, g4, g5, g6, g7⟩
    dsimp only at g1 g2 g4 g5 g6 g7
    subst g4
    simp only [bundle.cover_loop2_loop0.body, n, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨a, ea⟩
    have ea : a.val = 4 * first.val + k.val := by rw [ea, e2, L]
    have z := g3 _ le_rfl
    step with add_bytes_spec W k y true g2 hk (by omega) as ⟨q', s', y', es, f1, f2⟩
    subst es
    rw [z, g6] at f1
    have ly : y'.val.length = m * points.val / 8 := by
      have := congrArg List.length f1
      simpa [xorBytes, g6] using this
    have keep : ∃ next, Holds q' c.val T next ∧ ∀ l, k.val + 1 ≤ l → next l = 0 :=
      ⟨_, f2, fun l hl => by rw [Function.update_of_ne (by omega), g3 l (by omega)]⟩
    have sum : ∀ i < points.val, lane m ((points.val + 63) / 64) o.val i + inE m (nats weights.val)[a.val]! * planePoint m points.val (bytes y'.val) i =
        base i + ∑ u ∈ Finset.range (4 * first.val + (k.val + 1)), term u i := fun i hi => by
      rw [← add_assoc (4 * first.val), Finset.sum_range_succ, ← add_assoc, ← g7 i hi, hT _ hk, f1, planePoint_xor (by simp [g6]), ea]
      ring
    step as ⟨i3, e3⟩
    apply spec_bind (Pₘ := fun b : Bool => b = false → (nats weights.val)[a.val + 1]! = (nats weights.val)[a.val]!)
    · split
      · simp
      · rename_i ne
        have ne : a.val + 1 ≠ order.val.length := fun c => ne (by scalar_tac)
        step as ⟨i5, e5⟩
        step as ⟨u, hu⟩
        step as ⟨v, hv⟩
        intro c
        have c : u = v := by simpa using c
        rw [Residue.nats_get, Residue.nats_get, ← e5, getElem!_pos weights.val _ (by omega), getElem!_pos weights.val _ (by omega), ← hu, ← hv, c]
    intro b hb
    split
    · simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
      step with readPlanes_spec (m := m) W y'.deref points _ h8 hm hp (by simpa using ly) (hw ▸ g1) as ⟨r, r1, r2⟩
      step as ⟨v, hv⟩
      have ev : IsE m v (inE m (nats weights.val)[a.val]!) :=
        ⟨hs _ (hv ▸ List.getElem_mem _), by rw [Residue.nats_get, getElem!_pos weights.val _ (by omega), hv]⟩
      step with add_scaled_spec e o (alloc.vec.Vec.deref ⟨r⟩) w v he ev (hw ▸ g5) (by simpa [hw] using r1) as ⟨o', o1, o2⟩
      step with core.slice.Slice.fill.spec core.clone.CloneU8 _ 0#u8 ((spec_ok _).2 rfl) as ⟨y0, y1, y2⟩
      refine ⟨_, rfl, by simpa [hw] using r1, keep, _, rfl, hw ▸ o1, Eq.trans y1 ly, fun i hi => ?_⟩
      have hi' : i < 64 * w.val := by omega
      have z0 : planePoint m points.val (bytes y0.val) i = 0 := planePoint_zero y2 ..
      have := o2 i hi'
      have e2 := r2 i (hw ▸ hi')
      rw [if_pos hi, deref_val] at e2
      rw [hw, show (alloc.vec.Vec.deref ⟨r⟩).val = r.val from deref_val _, e2] at this
      replace this := this.trans (sum i hi)
      dsimp only
      show _ + _ * planePoint m points.val (bytes y0.val) i = _
      rw [z0, mul_zero, add_zero, this]
    · refine (spec_ok _).2 ⟨_, rfl, g1, keep, _, rfl, g5, ly, fun i hi => ?_⟩
      rw [← sum i hi, ← add_assoc (4 * first.val), ← ea, hb (by simpa using ‹¬ b = true›)]
  · rintro it it' ⟨o, pl, s, q⟩ n ⟨g1, -, g2⟩
    simp only [bundle.cover_loop2_loop0.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g2⟩

theorem groups_spec (W : Words64) {m : ℕ} (e : small.Small) (he : IsSmall e m) (k : keys.Keys) (r : Usize) (g : Array U8 64#usize)
    (points w len n : Usize) (order : alloc.vec.Vec Usize) (weights : alloc.vec.Vec U8) (out : Slice U64) (planes : alloc.vec.Vec U64)
    (x : alloc.vec.Vec U8) {base : ℕ → K} {term : ℕ → ℕ → K} (h8 : 8 ∣ points.val) (hp : points.val < 2 ^ 40)
    (hw : w.val = (points.val + 63) / 64) (hlen : len.val < 2 ^ 60) (hn : n.val = (order.val.length + 3) / 4)
    (hl : weights.val.length = order.val.length) (hs : ∀ a ∈ weights.val, a.val < 2 ^ m)
    (ho : ∀ b ∈ order.val, b.val < k.covers.val.length ∧ b.val < k.crews.val.length)
    (hT : ∀ u < order.val.length, ∀ i, term u i = planePoint m points.val
      (read (coverTape k (nats order.val)[u]! "seed-engine/cover-bits" r.val (bytes g.val)) 0 (m * points.val / 8)) i *
        inE m (nats weights.val)[u]!)
    (hpl : planes.val.length = m * w.val) (h : Sofar m points.val (nats weights.val) base term 0 out.val x.val) :
    bundle.cover_loop2 ⟨0#usize, n⟩ k.terms k.me k.«name» k.pairs k.sets k.seeds k.crews k.covers k.tag k.origin k.salt k.«seal» r g points out e.m e.low w order weights
      len planes (.Bytes x) ⦃ o pl => ∃ y, Sofar m points.val (nats weights.val) base term order.val.length o.val y ⦄ := by
  have L : lanes.LANES.val = 4 := by simp [lanes.LANES]
  have big : order.val.length ≤ Usize.max := order.property
  unfold bundle.cover_loop2
  refine index_loop _ (fun f (s : Slice U64 × alloc.vec.Vec U64 × terms.Part) => s.2.1.val.length = m * w.val ∧
    ∃ y, s.2.2 = .Bytes y ∧ Sofar m points.val (nats weights.val) base term (min (4 * f) order.val.length) s.1.val y.val) _ _ _ _ (by simp)
    ⟨hpl, x, rfl, by simpa using h⟩ ?_ ?_
  · rintro f it it' ⟨o, pl, s⟩ hf nx ⟨g1, y, g2, g3⟩
    dsimp only at g1 g2 g3
    subst g2
    rw [min_eq_left (by omega)] at g3
    simp only [bundle.cover_loop2.body, nx, bind_tc_ok]
    step as ⟨i3, e3⟩
    rw [L] at e3
    step as ⟨rest, r1, r2⟩
    have lr : rest.val.length = order.val.length - 4 * f.val := by rw [r1, e3]; simp
    apply spec_bind (Pₘ := fun t : Slice Usize => t.val = (order.val.drop (4 * f.val)).take 4)
    · split
      · rw [spec_ok, ← e3, ← r1, List.take_of_length_le (by scalar_tac)]
      · step as ⟨t, t1, t2⟩
        rw [t1, r1, e3, L]; simp [List.slice]
    intro these ht
    have lt : these.val.length = min 4 (order.val.length - 4 * f.val) := by simp [ht]
    step with pads_covers_spec W k "seed-engine/cover-bits" these r len g (by omega) hlen (by decide +kernel)
      (fun b hb => ho b (List.mem_of_mem_drop (List.mem_of_mem_take (ht ▸ hb)))) as ⟨p, hH⟩
    have lc : these.len.val = these.val.length := by simp
    step with group_spec W e he points w f these.len order weights o pl y p _ h8 hp hw hl hs (by omega) (fun j hj i => by
      rw [hT _ (by omega), Residue.nats_get these.val, Residue.nats_get order.val, ht]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos (show j < 4 by omega)]) (lc ▸ hH) g1 g3
      as ⟨o', pl', s', f1, y', f2, f3⟩
    refine ⟨_, rfl, f1, y', f2, ?_⟩
    rwa [show min (4 * (f.val + 1)) order.val.length = 4 * f.val + these.len.val by omega]
  · rintro it it' ⟨o, pl, s⟩ nx ⟨-, y, -, g3⟩
    simp only [bundle.cover_loop2.body, nx, bind_tc_ok]
    rw [min_eq_right (by omega)] at g3
    exact (spec_ok _).2 ⟨_, rfl, _, g3⟩
end Cover
open Cover

theorem cover_spec (W : Words64) (k : keys.Keys) (r : Usize) (g : Array U8 64#usize) (points : Usize) (out : Slice U64) (hk : Keyed k)
    (h8 : 8 ∣ points.val) (hp : points.val < 2 ^ 40) (ho : out.val.length = degreeOf k.terms * ((points.val + 63) / 64)) :
    bundle.cover k r g points out ⦃ o => o.val.length = out.val.length ∧ ∀ i < points.val,
      lane (degreeOf k.terms) ((points.val + 63) / 64) o.val i =
        lane (degreeOf k.terms) ((points.val + 63) / 64) out.val i + coverBits k r.val (bytes g.val) points.val i ⦄ := by
  have M := Pads.size W
  have hd := (degree_of hk.valid).1
  have hm := hd.bounds.2.1
  generalize em : degreeOf k.terms = m at *
  let Z : ℕ → K := fun b => coverWord k.terms.n.val k.terms.slots.val (pointE m) (slotE k.terms) (nats k.crews.val)[b]! k.me.val
  have word : ∀ b, bundle.word k.terms k.crews.val[b]! k.me ⦃ a => IsE m a (Z b) ⦄ := fun b => by
    have := word_spec k.terms k.crews.val[b]! k.me hk.valid hk.me
    rwa [em, ← Residue.nats_get] at this
  have val : ∀ b, coords m (Z b) < 2 ^ m ∧ inE m (coords m (Z b)) = Z b := fun b => by
    obtain ⟨a, -, h1, h2⟩ := spec_imp_exists (word b)
    rw [← h2, coords_inE hd h1]; exact ⟨h1, rfl⟩
  have pw : 2 ^ m ≤ 256 := Nat.pow_le_pow_right (by norm_num) hm
  have mp : m * points.val ≤ 8 * 2 ^ 40 := Nat.mul_le_mul hm hp.le
  have mw : m * ((points.val + 63) / 64) ≤ 8 * 2 ^ 40 := Nat.mul_le_mul hm (by omega)
  unfold bundle.cover
  step with small_spec k.terms hk.valid as ⟨e, he⟩
  rw [em] at he
  have me := he.2.1
  step as ⟨w, hw⟩
  have hw : w.val = (points.val + 63) / 64 := hw
  step with empties as ⟨v, hv⟩
  step with sort_spec k.terms k.me k.crews v (fun b => coords m (Z b))
    (fun b _ => spec_mono (word b) fun a h => by rw [← h.2, coords_inE hd h.1])
    ⟨by rw [hv, List.length_replicate], fun a ha => by
      rw [hv, getElem!_pos _ _ (by rw [List.length_replicate]; exact ha), List.getElem_replicate]; rfl⟩ as ⟨v1, hv1⟩
  step with join_spec v1 (alloc.vec.Vec.with_capacity Usize k.crews.len) (alloc.vec.Vec.new U8) _ _ k.crews.property (fun b _ => (val b).1.trans_le pw) hv1 rfl rfl as ⟨order, weights, o1, o2⟩
  have lo : order.val.length = k.crews.val.length := by simpa using o1.length_eq
  have lw : weights.val.length = order.val.length := by simpa using congrArg List.length o2
  step as ⟨i2, e2⟩
  step as ⟨len, el⟩
  step as ⟨i3, e3⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 i3 rfl as ⟨planes, p1, p2⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 len rfl as ⟨x, x1, x2⟩
  have L : lanes.LANES.val = 4 := by simp [lanes.LANES]
  step as ⟨n, hn⟩
  let F : ℕ → ℕ → K := fun b i => planePoint m points.val
    (read (coverTape k b "seed-engine/cover-bits" r.val (bytes g.val)) 0 (m * points.val / 8)) i * Z b
  step with groups_spec W e he k r g points w len n order weights out planes x (base := lane m ((points.val + 63) / 64) out.val)
    (term := fun u => F (nats order.val)[u]!) h8 hp hw (by rw [el, e2, me]; omega) (by rw [hn, L]; simp) lw
    (fun a ha => by
      have : a.val ∈ nats weights.val := List.mem_map_of_mem (f := fun z : UScalar _ => z.val) ha
      rw [o2] at this
      obtain ⟨b, -, e⟩ := List.mem_map.1 this
      exact e ▸ (val b).1)
    (fun b hb => by
      have := List.mem_range.1 (o1.subset (List.mem_map_of_mem (f := fun z : UScalar _ => z.val) hb))
      exact ⟨hk.covers ▸ this, this⟩)
    (fun u hu i => by
      rw [o2, getElem!_pos (List.map _ _) u (by simpa using hu), List.getElem_map, (val _).2, getElem!_pos _ u (by simpa using hu)])
    (by rw [p1, e3, me]; simp)
    ⟨ho, by rw [x1, el, e2, me]; simp, fun i _ => by simp [planePoint_zero x1]⟩ as ⟨o, pl, y, s1⟩
  obtain ⟨s1, s2, s3⟩ := s1
  refine spec_bind (wipe_words pl) fun _ _ => (spec_ok _).2 ⟨s1.trans ho.symm, fun i hi => ?_⟩
  have := s3 i hi
  rw [getElem!_neg (nats weights.val) _ (by simp [lw]), show inE m (default : ℕ) = 0 from digits_zero _, zero_mul, add_zero] at this
  have e := sum_perm (fun b => F b i) o1
  rw [nats_length] at e
  rw [this, coverBits, em]
  exact congrArg (_ + ·) e

end Refine.SeedEngine.Batch.Proof
