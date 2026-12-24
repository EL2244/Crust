import Refine.Pingo.Proof.Engine.Draw.Order
import Refine.Pingo.Proof.Seeds.Bits
import Refine.Glaze.Proof.Rotation.Loops
import Refine.Mldsa.Proof.Wipe
/-! # Planes from streams -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Dr
theorem words17 : stream.WORDS.val = 17 := by simp [stream.WORDS]
def wordOf (f : Flow) (w : ℕ) : ℕ := number (read f (8 * w) 8)
theorem word_bit (f : Flow) (w b : ℕ) (hb : b < 64) : (wordOf f w).testBit b = bitsOf f (64 * w + b) := by
  rw [wordOf, ← Sd.num_bytes, Sd.num_testBit, decide_eq_true (show b < 8 * 8 from hb), Bool.true_and]
  congr 1; ring
theorem wipe_any {Z : Type} (i : zeroize.Zeroize Z) (h : ∀ x, ∃ y, i.zeroize x = ok y) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v ⦃ _ => True ⦄ := by
  have : ∀ l, ∃ m, zeroize.each i.zeroize l = ok m := fun l => by
    induction l with
    | nil => exact ⟨_, rfl⟩
    | cons x l ih =>
      obtain ⟨y, e⟩ := h x; obtain ⟨m, e'⟩ := ih
      simp [zeroize.each, e, e']
  obtain ⟨m, e⟩ := this v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e]
theorem wipe_words (v : alloc.vec.Vec U64) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  wipe_any _ Mldsa.u64_returns v
theorem wipe_lanes (v : alloc.vec.Vec Lanes) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v ⦃ _ => True ⦄ :=
  wipe_any _ (fun x => (spec_imp_exists (Mldsa.zeroize_u64_spec x)).imp fun _ h => h.1) v

theorem add_lanes (v : alloc.vec.Vec Lanes) (s w : Usize) (b : Slice Lanes) (hw : w.val < b.val.length) (hs : s.val + w.val < v.val.length) :
    draw.Planes.draw_loop0_loop0_loop0_loop0 ⟨0#usize, stream.LANES⟩ v s b w ⦃ r => r.val.length = v.val.length ∧
      ∀ u, ∀ l < 4, cell r.val u l = if u = s.val + w.val then cell v.val u l ^^^ cell b.val w.val l else cell v.val u l ⦄ := by
  unfold draw.Planes.draw_loop0_loop0_loop0_loop0
  have big := v.property
  refine index_loop _ (fun k (r : alloc.vec.Vec Lanes) => r.val.length = v.val.length ∧
    ∀ u l, cell r.val u l = if u = s.val + w.val ∧ l < k then cell v.val u l ^^^ cell b.val w.val l else cell v.val u l) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    have hk : k.val < 4 := lanes4 ▸ hk
    simp only [draw.Planes.draw_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step with sget b w hw as ⟨a, ha⟩
    step with Sq.get_spec a k (by simpa using hk) as ⟨x, hx⟩
    step as ⟨i, hi⟩
    step with vmut r i (by omega) as ⟨y, back, hy, hb⟩
    step with Sq.get_spec y k (by simpa using hk) as ⟨z, hz⟩
    step with Sq.upd_spec y k (z ^^^ x) (by simpa using hk) as ⟨y', hy'⟩
    refine ⟨_, rfl, by simp [hb, h1], fun u l => ?_⟩
    rw [hb, hy', hy, cell_set _ _ (by omega) _ hk, hi]
    by_cases q : u = s.val + w.val ∧ l = k.val
    · obtain ⟨rfl, rfl⟩ := q
      have := h2 (s.val + w.val) k.val
      rw [if_neg (by omega)] at this
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, by omega⟩, UScalar.val_xor, ← this, hz, hy, hi, hx, ha]; rfl
    · rw [if_neg q, h2]
      congr 1
      exact propext ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
  · rintro it it' r e ⟨h1, h2⟩
    simp only [draw.Planes.draw_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, fun u l hl => by rw [h2, lanes4]; simp [hl]⟩
theorem add_block (v : alloc.vec.Vec Lanes) (s n : Usize) (b : Slice Lanes) (hw : n.val ≤ b.val.length) (hs : s.val + n.val ≤ v.val.length) :
    draw.Planes.draw_loop0_loop0_loop0 ⟨0#usize, n⟩ v s b ⦃ r => r.val.length = v.val.length ∧
      ∀ u, ∀ l < 4, cell r.val u l = if s.val ≤ u ∧ u < s.val + n.val then cell v.val u l ^^^ cell b.val (u - s.val) l else cell v.val u l ⦄ := by
  unfold draw.Planes.draw_loop0_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec Lanes) => r.val.length = v.val.length ∧
    ∀ u, ∀ l < 4, cell r.val u l = if s.val ≤ u ∧ u < s.val + k then cell v.val u l ^^^ cell b.val (u - s.val) l else cell v.val u l) _ _ _ _ (by simp)
    ⟨rfl, fun u l _ => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    simp only [draw.Planes.draw_loop0_loop0_loop0.body, e, bind_tc_ok]
    step with add_lanes r s k b (by omega) (by omega) as ⟨r', g1, g2⟩
    refine ⟨_, rfl, g1.trans h1, fun u l hl => ?_⟩
    rw [g2 u l hl, h2 u l hl]
    by_cases q : u = s.val + k.val
    · subst q; rw [if_pos rfl, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [if_neg q]; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  · rintro it it' r e h
    simp only [draw.Planes.draw_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
theorem add_stream (hw : Words64) (n : Usize) (v : alloc.vec.Vec Lanes) (hn : v.val.length = n.val) {four f} (h : Ahead four f 0) :
    draw.Planes.draw_loop0_loop0 ⟨⟨0#usize, n⟩, stream.WORDS⟩ n four v ⦃ _ r => r.val.length = n.val ∧
      ∀ u < n.val, ∀ l < 4, cell r.val u l = cell v.val u l ^^^ wordOf (f l) u ⦄ := by
  unfold draw.Planes.draw_loop0_loop0
  refine Sq.step_loop _ (fun k (y : stream.Four × alloc.vec.Vec Lanes) => (k < n.val → 17 ∣ k ∧ Ahead y.1 f (k / 17)) ∧ y.2.val.length = n.val ∧
    ∀ u, ∀ l < 4, cell y.2.val u l = if u < k then cell v.val u l ^^^ wordOf (f l) u else cell v.val u l) _ _ _ _ _ (by rw [words17]; omega) (by simp)
    ⟨fun _ => ⟨by simp, by simpa using h⟩, hn, by simp⟩ ?_ ?_
  · rintro k it it' ⟨x, r⟩ hk e ⟨h0, h1, h2⟩
    obtain ⟨d, a⟩ := h0 hk
    dsimp only at a h1 h2
    have w := words17
    simp only [draw.Planes.draw_loop0_loop0.body, e, bind_tc_ok]
    step with block_spec (laws hw) a as ⟨b, x', b1, b2, b3⟩
    step as ⟨i, hi⟩
    have c : (if i < stream.WORDS then n - k else ok stream.WORDS) ⦃ m => m.val = min (k.val + 17) n.val - k.val ⦄ := by
      split
      · step as ⟨m, hm⟩; scalar_tac
      · simp only [spec_ok]; scalar_tac
    step with c as ⟨m, hm⟩
    have b1 : b.val.length = 17 := b1
    step with add_block r k m b (by omega) (by omega) as ⟨r', g1, g2⟩
    refine ⟨_, rfl, fun q => ?_, g1.trans h1, fun u l hl => ?_⟩
    · rw [w] at q ⊢
      rw [min_eq_left (by omega)]
      exact ⟨by omega, by rw [Nat.add_div_right _ (by norm_num)]; exact b3⟩
    · dsimp only
      rw [g2 u l hl, h2 u l hl, w]
      by_cases q : k.val ≤ u ∧ u < k.val + m.val
      · rw [if_pos q, if_neg (by omega), if_pos (by omega), cell, cell, b2 l hl _ (by omega), wordOf]; congr 4; omega
      · rw [if_neg q]; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  · rintro it it' ⟨x, r⟩ e ⟨_, h1, h2⟩
    simp only [draw.Planes.draw_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, fun u hu l hl => by rw [h2 u l hl, if_pos hu]⟩
theorem digits_bit (l : List U64) (h : l.length = 4) (i : ℕ) (hi : i < 256) :
    (Nat.ofDigits (2 ^ 64) (nats l)).testBit i = (l[i / 64]!).val.testBit (i % 64) := by
  match l, h with
  | [a, b, c, d], _ =>
    have t (x : U64) (y j : ℕ) : (x.val + 2 ^ 64 * y).testBit j = if j < 64 then x.val.testBit j else y.testBit (j - 64) := by
      rw [add_comm, Nat.testBit_two_pow_mul_add _ (show x.val < 2 ^ 64 from x.bv.isLt)]
    simp only [nats, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, t]
    have : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 := by omega
    rcases this with q | q | q | q <;> simp only [q, List.getElem!_cons_zero, List.getElem!_cons_succ] <;> split_ifs <;>
      first | omega | exact congrArg _ (by omega)
variable (τ : Tower)
theorem held_add (o s) (v r : List Lanes) (pl) (hl : r.length = v.length) (g : ℕ → ℕ → ℕ) (i : ℕ) (h : ∀ l < 4, cell r (i / 64) l = cell v (i / 64) l ^^^ g l (i / 64)) :
    held τ o s r pl i = held τ o s v pl i + ∑ l ∈ range 4, τ.byte (wt o s l) * bitE τ (g l (i / 64)) (i % 64) := by
  rw [held, held, hl, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l q => by rw [laneE, h l (Finset.mem_range.1 q), bitE_xor, laneE, mul_add]
theorem held_zero (o s) (n : ℕ) (i : ℕ) (hi : i < 64 * n) : held τ o s (.replicate n (Array.repeat 4#usize 0#u64)) (.replicate (8 * n) 0#u64) i = 0 := by
  rw [held, List.length_replicate, wireAt, Finset.sum_eq_zero fun c hc => by
      rw [rep_bang _ _ _ (by have := Finset.mem_range.1 hc; have : c * n ≤ 7 * n := Nat.mul_le_mul_right _ (by omega); omega)]; simp [bitE],
    Finset.sum_eq_zero fun l hl => by rw [laneE, cell, rep_bang _ _ _ (by omega), Sq.rep_get _ _ (by simpa using hl)]; simp [bitE], add_zero]
theorem held_end (o : draw.Order) (v pl) (i : ℕ) : held τ o o.sets.val.length v pl i = wireAt τ pl v.length i := by
  rw [held, Finset.sum_eq_zero fun l _ => by rw [wt, if_neg (lt_irrefl _), byte_zero, zero_mul], add_zero]

end Dr
open Dr
variable {Γ : Family} {R : Rig Γ} {p : Parts} (hw : Words64)
include hw
theorem planes_draw_spec (hp : IsParts p R) {o} (ho : IsOrder R p o) {t l} (h : Named t l) (x : Slice U8) (hx : x.length ≤ 95) (words : Usize) (hl : words.val < 2 ^ 32) :
    draw.Planes.draw p o t x words ⦃ r => IsPlanes R r (R.K.ofSet l (bytes x.val)) words.val ⦄ := by
  have big := hw.max
  unfold draw.Planes.draw
  step with label_on h as ⟨a, ha⟩
  step with ha x hx as ⟨on, hon⟩
  simp only [stream.Four.idle, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ _ words (clone_arr core.clone.CloneU64 (fun _ => rfl) _) as ⟨v, hv, _⟩
  step as ⟨n, hn⟩
  step as ⟨q, hq, _⟩
  have run (four) : draw.Planes.draw_loop0 ⟨0#usize, o.sets.len⟩ p.d p.set p.place p.seeds p.pairs o.sets o.weights words on four v q ⦃ _ r =>
      r.val.length = 8 * words.val ∧ ∀ i < 64 * words.val, wireAt R.τ r.val words.val i =
        R.π.point (fun U => ((bitsOf (R.K.ofSet l (bytes x.val) U) i).toNat : R.τ.E)) R.K.j ⦄ := by
    unfold draw.Planes.draw_loop0
    refine index_loop _ (fun k (y : stream.Four × alloc.vec.Vec Lanes × alloc.vec.Vec U64) => y.2.1.val.length = words.val ∧ y.2.2.val.length = 8 * words.val ∧
      ∀ i < 64 * words.val, held R.τ o k y.2.1.val y.2.2.val i = ∑ s ∈ range k, ∑ m ∈ range 4, R.τ.byte (wt o s m) *
        ((bitsOf (Sd.flowOf p.seeds l (bytes x.val) (ent o.sets.val s m)) i).toNat : R.τ.E)) _ _ _ _ (by simp)
      ⟨by simp [hv], by simp [hq, hn], fun i hi => by rw [hv, hq, hn]; exact held_zero _ _ _ _ _ hi⟩ ?_ ?_
    · rintro k it it' ⟨f0, u, y⟩ hk e ⟨h1, h2, h3⟩
      have hk : k.val < o.sets.val.length := by simpa using hk
      dsimp only at h1 h2 h3
      simp only [draw.Planes.draw_loop0.body, e, bind_tc_ok]
      step with start_spec hp ho k hk hon f0 as ⟨f1, hf⟩
      simp only [core.iter.traits.iterator.Iterator.step_by.trait_default, core.iter.traits.iterator.Iterator.step_by.default]
      rw [if_neg (by have := words17; scalar_tac), bind_tc_ok]
      step with add_stream hw words u h1 hf as ⟨f2, u', g1, g2⟩
      simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
      step with flush_spec R.τ o ho.1 k hk u'.slice y.slice (by show y.val.length = 8 * u'.val.length; omega) as ⟨u2, y2, c1, c2, c3⟩
      refine ⟨_, rfl, c1.trans g1, c2.trans h2, fun i hi => ?_⟩
      refine (c3 i (by show i < 64 * u'.val.length; omega)).trans ?_
      refine (held_add R.τ o _ u.val u'.val y.val (g1.trans h1.symm) (fun m => wordOf (Sd.flowOf p.seeds l (bytes x.val) (ent o.sets.val k.val m))) i
        fun m hm => g2 _ (by omega) m hm).trans ?_
      rw [h3 i hi, Finset.sum_range_succ _ k.val]
      exact congrArg _ (Finset.sum_congr rfl fun m _ => by rw [bitE, word_bit _ _ _ (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod])
    · rintro it it' ⟨f0, u, y⟩ e ⟨h1, h2, h3⟩
      simp only [draw.Planes.draw_loop0.body, e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, h2, fun i hi => ?_⟩
      have := h3 i hi
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
      rw [held_end, h1, order_point hp ho l (bytes x.val) fun _ f => ((bitsOf f i).toNat : R.τ.E)] at this
      exact this
  step with run as ⟨u, r, r1, r2⟩
  step with wipe_lanes u
  exact ⟨rfl, r1, r2⟩
theorem wire_spec {q f words} (h : IsPlanes R q f words) (s w : Usize) (hs : s.val + w.val ≤ words) (hl : words < 2 ^ 32) (n : ℕ) (hn : n ≤ 64 * w.val) :
    draw.Planes.wire q s w ⦃ r => IsWire R.τ w.val n r fun k => R.π.point (fun U => ((bitsOf (f U) (64 * s.val + k)).toNat : R.τ.E)) R.K.j ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  have h2 : q.planes.val.length = 8 * words := h2
  have big := hw.max
  unfold draw.Planes.wire
  step with zero_spec R.τ (n := 0) w (by omega) as ⟨z, hz⟩
  unfold draw.Planes.wire_loop
  refine index_loop _ (fun k (r : small.Wire) => r.val.length = 8 * w.val ∧ ∀ c < k, ∀ u < w.val, r.val[c * w.val + u]! = q.planes.val[c * words + s.val + u]!)
    _ _ _ _ (by simp) ⟨hz.1, by simp⟩ ?_ ?_
  · rintro c it it' r hc e ⟨g1, g2⟩
    have hc : c.val < 8 := by simpa using hc
    have b1 : c.val * w.val ≤ 7 * w.val := Nat.mul_le_mul_right _ (by omega)
    have b2 : c.val * words ≤ 7 * words := Nat.mul_le_mul_right _ (by omega)
    simp only [draw.Planes.wire_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have b3 : j.val * w.val = c.val * w.val + w.val := by rw [hj]; ring
    step as ⟨k, hk⟩
    step as ⟨a, back, a1, a2, a3⟩
    step as ⟨m, hm⟩
    step as ⟨m', hm'⟩
    rw [h1] at hm
    step as ⟨b, hb, hb'⟩
    have lb : w.val ≤ b.length := by rw [hb']; show _ ≤ q.planes.val.length - _; omega
    step as ⟨d, hd, hd'⟩
    have la : a.length = d.length := by omega
    step as ⟨t, ht⟩
    have ld : d.val.length = w.val := hd'
    refine ⟨_, rfl, by rw [a3]; simp [g1], fun c' hc' u hu => ?_⟩
    rw [a3, ht, show (alloc.vec.Vec.setSlice! r i.val d.val).val = r.val.setSlice! i.val d.val by simp [alloc.vec.Vec.setSlice!]; rfl]
    by_cases q : c' = c.val
    · subst q
      rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, hd, hb, hi, hm', hm]
      simp only [List.slice, List.drop_zero, Nat.sub_zero, Nat.add_sub_cancel_left, List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos hu, List.getElem?_drop]
    · have : (c' + 1) * w.val ≤ c.val * w.val := Nat.mul_le_mul_right _ (by omega)
      rw [List.getElem!_setSlice!_same _ _ _ _ (.inl (by rw [hi]; nlinarith))]
      exact g2 c' (by omega) u hu
  · rintro it it' r e ⟨g1, g2⟩
    simp only [draw.Planes.wire_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, g1, fun k hk => ?_⟩
    dsimp only
    rw [← h3 _ (by omega), wireAt, wireAt]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [g2 c (by simpa using hc) _ (by omega), show (64 * s.val + k) / 64 = s.val + k / 64 by omega, show (64 * s.val + k) % 64 = k % 64 by omega, add_assoc]
theorem element_spec {q f words} (h : IsPlanes R q f words) (s : Usize) (hs : s.val + 4 ≤ words) (hl : words < 2 ^ 32) :
    draw.Planes.element q s ⦃ r => extVal R.τ r = R.π.point (fun U => R.τ.get (read (f U) (8 * s.val) 32)) R.K.j ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  have h2 : q.planes.val.length = 8 * words := h2
  have big := hw.max
  let B (i : ℕ) : R.τ.E := R.τ.z ^ (i / 32) * R.τ.Z ^ (i % 32)
  let V (c : ℕ) : R.τ.E := ∑ i ∈ range 256, bitE R.τ (q.planes.val[c * words + (64 * s.val + i) / 64]!).val ((64 * s.val + i) % 64) * B i
  unfold draw.Planes.element draw.Planes.element_loop
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  refine Glaze.Rotation.down_loop _ (fun k x => extVal R.τ x = ∑ c ∈ range (8 - k), R.τ.z ^ c * V (k + c)) _ _ _ (by simpa using ext_zero R.τ) ?_ ?_
  · intro c it it' x hc e hx
    have hc : c.val < 8 := by simpa using hc
    have b2 : c.val * words ≤ 7 * words := Nat.mul_le_mul_right _ (by omega)
    simp only [draw.Planes.element_loop.body, e, bind_tc_ok]
    step with ext_double_spec R.τ x as ⟨y, hy⟩
    step as ⟨m, hm⟩
    step as ⟨m', hm'⟩
    rw [h1] at hm
    step as ⟨b, hb, hb'⟩
    have lb : 4 ≤ b.length := by rw [hb']; show _ ≤ q.planes.val.length - _; omega
    step as ⟨d, hd, hd'⟩
    step with of_words_spec R.τ d (by omega) as ⟨u, hu⟩
    step with ext_plus_spec R.τ y u as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    have e1 : extVal R.τ u = V c.val := by
      rw [hu, valueOf]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [mul_assoc, bitE, digits_bit _ (by rw [List.length_take]; exact min_eq_left hd'.ge) i hi, show (64 * s.val + i) / 64 = s.val + i / 64 by omega, show (64 * s.val + i) % 64 = i % 64 by omega,
        hd, hb, hm', hm]
      simp only [List.slice, List.drop_zero, Nat.sub_zero, List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos (show i / 64 < 4 by omega),
        List.getElem?_drop, add_assoc, B, List.take_take, min_self]
    rw [hv, hy, hx, e1, show 8 - c.val = 8 - (c.val + 1) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum, pow_zero, one_mul, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ', mul_assoc, add_assoc, add_comm 1]
  · intro it it' x e hx
    simp only [draw.Planes.element_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have a : ∑ c ∈ range 8, R.τ.z ^ c * V c = ∑ i ∈ range 256, wireAt R.τ q.planes.val words (64 * s.val + i) * B i := by
      simp only [V, wireAt, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hx]
    simp only [Nat.sub_zero, zero_add]
    rw [a, Finset.sum_congr rfl fun i hi => by rw [h3 _ (by have := Finset.mem_range.1 hi; omega)]]
    simp only [Places.point, Finset.sum_mul, Tower.get, valueOf, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun i hi => ?_
    rw [← Sd.num_bytes, Sd.num_testBit, decide_eq_true (show i < 8 * 32 from Finset.mem_range.1 hi), Bool.true_and, show 8 * (8 * s.val) = 64 * s.val by ring]
    simp only [B]; ring
namespace Dr
end Dr
end Refine.Pingo.Eng
