import Refine.Stateless.Proof.Total.AdderBase
import Refine.Mldsa.Proof.Keccak
/-! # Masks, deals and products -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (vec_read slice_read vec_write set_at zeros clone32 clone64)

theorem xor_len (x y : Slice U64) (h : x.val.length ≤ y.val.length) : adder.xor x y ⦃ r => r.val.length = x.val.length ⦄ := by
  unfold adder.xor adder.xor_loop
  step with zeros _ clone64 as ⟨o, eo⟩
  refine index_loop _ (fun _ (r : Words) => r.val.length = x.val.length) _ _ _ _ (by simp) (by simp [eo]) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < x.val.length := by simpa using hi
    simp only [adder.xor_loop.body, e, bind_tc_ok]
    step as ⟨u⟩
    step as ⟨v⟩
    step with vec_write r i (by omega) as ⟨_, back, _, hb⟩
    step as ⟨z⟩
    exact ⟨_, rfl, by simp [hb, hr]⟩
  · intro it it' r e hr
    simp only [adder.xor_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem and_len (x y : Slice U64) (h : x.val.length ≤ y.val.length) : adder.and x y ⦃ r => r.val.length = x.val.length ⦄ := by
  unfold adder.and adder.and_loop
  step with zeros _ clone64 as ⟨o, eo⟩
  refine index_loop _ (fun _ (r : Words) => r.val.length = x.val.length) _ _ _ _ (by simp) (by simp [eo]) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < x.val.length := by simpa using hi
    simp only [adder.and_loop.body, e, bind_tc_ok]
    step as ⟨u⟩
    step as ⟨v⟩
    step with vec_write r i (by omega) as ⟨_, back, _, hb⟩
    step as ⟨z⟩
    exact ⟨_, rfl, by simp [hb, hr]⟩
  · intro it it' r e hr
    simp only [adder.and_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem xor_w {W : ℕ} (x y : Words) (hx : x.val.length = W) (hy : y.val.length = W) :
    adder.xor x.deref y.deref ⦃ r => r.val.length = W ⦄ :=
  spec_mono (xor_len _ _ (by simp [hx, hy])) fun _ h => by simpa [hx] using h
theorem and_w {W : ℕ} (x y : Words) (hx : x.val.length = W) (hy : y.val.length = W) :
    adder.and x.deref y.deref ⦃ r => r.val.length = W ⦄ :=
  spec_mono (and_len _ _ (by simp [hx, hy])) fun _ h => by simpa [hx] using h

theorem rel_push {W n c : ℕ} (r : adder.Rel) (fs : alloc.vec.Vec Words) (lin : Words) (h : RelOk W n r) (hf : All W fs.val)
    (hl : lin.val.length = W) (hc : fs.val.length ≤ c) (h1 : 1 ≤ c) (hn : n + c ≤ 2 ^ 20) :
    adder.Rel.push r fs lin ⦃ r' => RelOk W (n + c) r' ⦄ := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h
  unfold adder.Rel.push adder.Rel.push_loop
  step as ⟨k, ek⟩
  have ek : k.val = fs.val.length := by rw [ek]; simp; omega
  step with push_to r.products k (by omega) as ⟨v, ev⟩
  refine spec_bind (index_loop _ (fun i (x : alloc.vec.Vec Words × alloc.vec.Vec Words) =>
    x.1.val.length = r.factors.val.length + i ∧ All W x.1.val ∧ x.2.val.length = fs.val.length ∧
      ∀ j, i ≤ j → j < fs.val.length → (x.2.val[j]!).val.length = W)
    (fun y : alloc.vec.Vec Words => y.val.length = r.factors.val.length + fs.val.length ∧ All W y.val) _ _ _ (by simp)
    ⟨by simp, p5, rfl, fun j _ hj => hf _ (by rw [getElem!_pos _ j hj]; exact List.getElem_mem _)⟩ ?_ ?_) ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨a1, a2, a3, a4⟩
    have hi : i.val < fs.val.length := by simpa using hi
    dsimp only at a1 a2 a3 a4
    simp only [adder.Rel.push_loop.body, e, bind_tc_ok]
    step with vec_write y i (by omega) as ⟨u, back, eu, hb⟩
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
    step with push_to x u (by omega) as ⟨x', ex⟩
    refine ⟨_, rfl, by simp [ex, a1]; omega, ex ▸ a2.concat (eu ▸ a4 _ le_rfl hi), by simp [hb, a3], fun j h1 h2 => ?_⟩
    rw [hb, set_at _ _ _ _ (by omega), if_neg (by omega)]
    exact a4 j (by omega) h2
  · rintro it it' ⟨x, y⟩ e ⟨a1, a2, -⟩
    simp only [adder.Rel.push_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using a1, a2⟩
  rintro y ⟨l, a⟩
  step with push_to r.linear lin (by omega) as ⟨z, ez⟩
  refine ⟨by simp [ev]; omega, by simp [ez]; omega, by dsimp only; omega, ?_, a, ez ▸ p6.concat hl⟩
  simp only [ev, nats, List.map_append, List.sum_append] at p4 ⊢
  simp [ek]; omega

theorem draw_spec (s : mldsa.keccak.Stream) (W : Usize) (h : Live s) :
    adder.Adder.draw s W ⦃ o s' => o.val.length = W.val ∧ Live s' ⦄ := by
  unfold adder.Adder.draw adder.Adder.draw_loop
  step with zeros _ clone64 as ⟨o, eo⟩
  refine index_loop _ (fun _ (x : mldsa.keccak.Stream × Words × Std.Array U8 8#usize) => x.2.1.val.length = W.val ∧ Live x.1)
    _ _ _ _ (by simp) ⟨by simp [eo], h⟩ ?_ ?_
  · rintro i it it' ⟨t, r, b⟩ hi e ⟨hr, f, j, ht⟩
    dsimp only at hr ht
    simp only [adder.Adder.draw_loop.body, e, bind_tc_ok, lift, Array.to_slice_mut]
    step with Refine.Mldsa.squeeze_spec t _ ht as ⟨t', y, _, _, ht'⟩
    step with vec_write r i (by omega) as ⟨_, back, _, hb⟩
    exact ⟨_, rfl, by simp [hb, hr], _, _, ht'⟩
  · rintro it it' ⟨t, r, b⟩ e hr
    simp only [adder.Adder.draw_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem push_wire_spec (a : adder.Adder) (x y : Words) {n : ℕ} (h : Loose a n) (hn : n < 2 ^ 20)
    (hx : Has a.role 0 → x.val.length = a.words.val) (hy : Has a.role 1 → y.val.length = a.words.val) :
    adder.Adder.push_wire a x y ⦃ m a' => m.val < a'.wires.val.length ∧ Loose a' (n + 1) ∧
      a'.wires.val.length = a.wires.val.length + 1 ∧ a' = { a with wires := a'.wires } ⦄ := by
  obtain ⟨w1, w2, w3⟩ := h.wires
  unfold adder.Adder.push_wire
  step with push_to a.wires _ (by omega) as ⟨v, ev⟩
  have lv : v.val.length = a.wires.val.length + 1 := by simp [ev]
  step as ⟨m, em⟩
  refine ⟨by simp at em; omega, ⟨h.words, h.streams, ⟨by simp [lv], by simp [lv]; omega, fun w hw => ?_⟩,
    ⟨h.products.1.trans (by omega), fun z hz => (h.products.2 z hz).trans_le (by simp [lv])⟩, h.out.trans (by omega), h.inbox⟩,
    lv⟩
  rcases List.mem_append.1 (ev ▸ hw) with hw | hw
  · exact w3 w hw
  · rw [List.mem_singleton.1 hw]
    intro k hk; interval_cases k
    exacts [by simpa using hx, by simpa using hy]

theorem empty_eq (a : adder.Adder) : adder.Adder.empty a = ok (alloc.vec.Vec.new U64) := rfl

theorem Loose.streamA {a : adder.Adder} {n : ℕ} (h : Loose a n) {s} (hs : Live s) : Loose { a with stream_a := s } n :=
  ⟨h.words, ⟨hs, h.streams.2⟩, h.wires, h.products, h.out, h.inbox⟩
theorem Loose.streamB {a : adder.Adder} {n : ℕ} (h : Loose a n) {s} (hs : Live s) : Loose { a with stream_b := s } n :=
  ⟨h.words, ⟨h.streams.1, hs⟩, h.wires, h.products, h.out, h.inbox⟩
theorem Loose.rel {a : adder.Adder} {n : ℕ} (h : Loose a n) (t) : Loose { a with rel := t } n :=
  ⟨h.words, h.streams, h.wires, h.products, h.out, h.inbox⟩
/-- The first half of a new wire: drawn from seed A if the role holds it. -/
theorem first_half (a : adder.Adder) {n : ℕ} (h : Loose a n) : (if decide (Has a.role (0#usize).val) = true then do
      let (x, s) ← adder.Adder.draw a.stream_a a.words
      ok ({ a with stream_a := s }, x)
    else ok (a, alloc.vec.Vec.new U64)) ⦃ a' x => ∃ s, a' = { a with stream_a := s } ∧ Live s ∧
      (Has a.role 0 → x.val.length = a.words.val) ⦄ := by
  split
  · exact spec_bind (draw_spec _ _ h.streams.1) fun ⟨o, s⟩ ⟨lo, hs⟩ => (spec_ok _).2 ⟨s, rfl, hs, fun _ => lo⟩
  · rename_i c; exact (spec_ok _).2 ⟨_, rfl, h.streams.1, fun k => absurd (decide_eq_true k) c⟩

theorem mask_spec (a : adder.Adder) {n : ℕ} (h : Loose a n) (hn : n < 2 ^ 20) :
    adder.Adder.mask a ⦃ m a' => m.val < a'.wires.val.length ∧ Loose a' (n + 1) ∧ Core a a' ∧ a'.rel = a.rel ⦄ := by
  unfold adder.Adder.mask
  simp only [holds_eq, bind_tc_ok, empty_eq]
  refine spec_bind (first_half a h) ?_
  rintro ⟨_, x⟩ ⟨s, rfl, hs, hx⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun y : adder.Adder × Words => ∃ t, y.1 = { a with stream_a := s, stream_b := t } ∧ Live t ∧
    (Has a.role 1 → y.2.val.length = a.words.val)) ?_ ?_
  · split
    · exact spec_bind (draw_spec _ _ h.streams.2) fun ⟨o, t⟩ ⟨lo, ht⟩ => (spec_ok _).2 ⟨t, rfl, ht, fun _ => lo⟩
    · rename_i c; exact (spec_ok _).2 ⟨_, rfl, h.streams.2, fun k => absurd (decide_eq_true k) c⟩
  rintro ⟨_, y⟩ ⟨t, rfl, ht, hy⟩
  refine spec_mono (push_wire_spec _ x y ((h.streamA hs).streamB ht) hn hx hy) ?_
  rintro ⟨m, a'⟩ ⟨p1, p2, p3, p4⟩
  exact ⟨p1, p2, ⟨by rw [p4]; rfl, by dsimp only at p3 ⊢; omega⟩, by rw [p4]⟩

theorem wire_half (a : adder.Adder) {n : ℕ} (h : Loose a n) (x k : Usize) (hx : x.val < a.wires.val.length) (hk : k.val < 2)
    (c : Has a.role k.val) {β : Type} (f : Words → Result β) {post : β → Prop}
    (hf : ∀ v : Words, v.val.length = a.words.val → f v ⦃ post ⦄) :
    (do let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire) a.wires x
        let v ← Array.index_usize w.half k
        f v) ⦃ post ⦄ := by
  step with vec_at a.wires x hx as ⟨w, hw⟩
  step with pair_at w.half k hk as ⟨v, ev⟩
  exact hf v (ev ▸ h.wires.2.2 w hw _ hk c)

theorem halves_spec (a : adder.Adder) {n : ℕ} (h : Loose a n) (x y : Usize) (hx : x.val < a.wires.val.length)
    (hy : y.val < a.wires.val.length) : adder.Adder.halves a x y ⦃ r => Halves a.role a.words.val r ⦄ := by
  unfold adder.Adder.halves
  simp only [holds_eq, bind_tc_ok, empty_eq]
  refine spec_bind (Pₘ := fun p : adder.Adder × Words => p.1 = a ∧ (Has a.role 0 → p.2.val.length = a.words.val)) ?_ ?_
  · split
    · rename_i c
      refine wire_half a h x 0#usize hx (by simp) (of_decide_eq_true c) _ fun v lv => ?_
      refine wire_half a h y 0#usize hy (by simp) (of_decide_eq_true c) _ fun u lu => ?_
      step with xor_w v u lv lu as ⟨r, lr⟩
      exact fun _ => lr
    · rename_i c; exact (spec_ok _).2 ⟨rfl, fun k => absurd (decide_eq_true k) c⟩
  rintro ⟨a1, r0⟩ ⟨e1, h0⟩
  obtain rfl : a1 = a := e1
  simp only [Std.uncurry_apply_pair]
  split
  · rename_i c
    refine wire_half _ h x 1#usize hx (by simp) (of_decide_eq_true c) _ fun v lv => ?_
    refine wire_half _ h y 1#usize hy (by simp) (of_decide_eq_true c) _ fun u lu => ?_
    step with xor_w v u lv lu as ⟨r, lr⟩
    intro k hk; interval_cases k
    exacts [by simpa using h0, fun _ => by simpa using lr]
  · rename_i c
    refine (spec_ok _).2 fun k hk => ?_
    interval_cases k
    exacts [by simpa using h0, fun k => absurd (decide_eq_true k) c]

theorem take_spec (hw : Words64) (a : adder.Adder) {n : ℕ} (h : Loose a n) : adder.Adder.take a ⦃ o a' =>
    o.val.length = a.words.val ∧ Loose a' n ∧ a' = { a with «at» := a'.at, malformed := a'.malformed } ⦄ := by
  have := h.words
  obtain ⟨i1, i2⟩ := h.inbox
  have big : Usize.max = 2 ^ 64 - 1 := by
    simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from hw]
  unfold adder.Adder.take adder.Adder.take_loop
  step with zeros _ clone64 as ⟨o, eo⟩
  step as ⟨i, ei⟩
  split
  · exact (spec_ok _).2 ⟨by simp [eo], ⟨h.words, h.streams, h.wires, h.products, h.out, h.inbox⟩, rfl⟩
  rename_i c
  have c : i.val ≤ a.inbox.val.length := by scalar_tac
  refine spec_bind (index_loop _ (fun _ (r : Words) => r.val.length = a.words.val) (fun r : Words => r.val.length = a.words.val)
    _ _ _ (by simp) (by simp [eo]) ?_ ?_) fun r lr => ?_
  · intro j it it' r hj e hr
    simp only [adder.Adder.take_loop.body, e, bind_tc_ok]
    step as ⟨k, ek⟩
    step as ⟨u⟩
    step with vec_write r j (by omega) as ⟨_, back, _, hb⟩
    exact ⟨_, rfl, by simp [hb, hr]⟩
  · intro it it' r e hr
    simp only [adder.Adder.take_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
  step as ⟨k, ek⟩
  exact ⟨lr, h.words, h.streams, h.wires, h.products, h.out, by dsimp only; omega, i2⟩

theorem big64 (hw : Words64) : Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from hw]
theorem dealer_val : adder.DEALER.val = 0 := by simp [adder.DEALER]
theorem first_val : adder.FIRST.val = 1 := by simp [adder.FIRST]
/-- A relation is pushed onto table (i, j). -/
theorem table_push {W c : ℕ} {f : ℕ → ℕ → ℕ} (t : Table) (h : Rels W f t) (i j : Usize) (hi : i.val < 3) (hj : j.val < 2)
    (fs : alloc.vec.Vec Words) (lin : Words) (hf : All W fs.val) (hl : lin.val.length = W) (hc : fs.val.length ≤ c) (h1 : 1 ≤ c)
    (hn : f i.val j.val + c ≤ 2 ^ 20) {β : Type} (k : Table → Result β) {post : β → Prop}
    (hk : ∀ t', Rels W (fun a b => if a = i.val ∧ b = j.val then f i.val j.val + c else f a b) t' → k t' ⦃ post ⦄) :
    (do let (x, back) ← Array.index_mut_usize t i
        let (r, back1) ← Array.index_mut_usize x j
        let r1 ← adder.Rel.push r fs lin
        k (back (back1 r1))) ⦃ post ⦄ := by
  step with pair_put t i hi as ⟨x, back, ex, hb⟩
  step with pair_put x j hj as ⟨r, back1, er, hb1⟩
  refine spec_bind (rel_push r fs lin (n := f i.val j.val) (c := c) (by rw [er, ex]; exact h _ hi _ hj) hf hl hc h1 hn) fun r1 h1 => ?_
  exact hk _ (h.put hi hj h1 (hb _) (ex ▸ hb1 _))

theorem two_val {T : Type} (x y : T) :
    (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [x, y]))).val = [x, y] := rfl
theorem three_val {T : Type} (x y z : T) :
    (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 3#usize [x, y, z]))).val = [x, y, z] := rfl
/-- Half k of a deal's relation. -/
def halfRel (a : adder.Adder) (k : Usize) (y z lin p q : Std.Array Words 2#usize) (x : Words) : Result adder.Adder :=
  if decide (Has a.role k.val) = true then do
    let v1 ← Array.index_usize y k
    let v2 ← Array.index_usize z k
    let v3 ← adder.and v1.deref v2.deref
    let v4 ← Array.index_usize lin k
    let v5 ← adder.xor v3.deref v4.deref
    let linear ← adder.xor v5.deref x.deref
    let (b, back) ← Array.index_mut_usize a.rel adder.DEALER
    let (r, back1) ← Array.index_mut_usize b k
    let v6 ← Array.index_usize p k
    let v8 ← Array.index_usize q k
    let r1 ← adder.Rel.push r (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [v6, v8]))) linear
    ok { a with rel := back (back1 r1) }
  else ok a
theorem deal_half (a : adder.Adder) {f : ℕ → ℕ → ℕ} (hr : Rels a.words.val f a.rel) (k : Usize) (hk : k.val < 2)
    (y z lin : Std.Array Words 2#usize) (p q : Std.Array Words 2#usize) (x : Words) (hy : Halves a.role a.words.val y)
    (hz : Halves a.role a.words.val z) (hl : Halves a.role a.words.val lin) (hp : Halves a.role a.words.val p)
    (hq : Halves a.role a.words.val q) (hx : Has a.role k.val → x.val.length = a.words.val) (hn : f 0 k.val < 2 ^ 19) :
    halfRel a k y z lin p q x ⦃ a' => ∃ t, a' = { a with rel := t } ∧
      Rels a.words.val (fun i j => if i = 0 ∧ j = k.val then f 0 k.val + 2 else f i j) t ⦄ := by
  unfold halfRel
  split
  · rename_i c
    have c := of_decide_eq_true c
    have d := dealer_val
    step with pair_at y k hk as ⟨v1, e1⟩
    step with pair_at z k hk as ⟨v2, e2⟩
    step with and_w v1 v2 (e1 ▸ hy _ hk c) (e2 ▸ hz _ hk c) as ⟨v3, l3⟩
    step with pair_at lin k hk as ⟨v4, e4⟩
    step with xor_w v3 v4 l3 (e4 ▸ hl _ hk c) as ⟨v5, l5⟩
    step with xor_w v5 x l5 (hx c) as ⟨li, ll⟩
    step with pair_put a.rel adder.DEALER (by simp [d]) as ⟨b, back, eb, hb⟩
    step with pair_put b k hk as ⟨r, back1, er, hb1⟩
    step with pair_at p k hk as ⟨v6, e6⟩
    step with pair_at q k hk as ⟨v8, e8⟩
    rw [d] at eb hb
    refine spec_bind (rel_push r _ li (n := f 0 k.val) (c := 2) (by rw [er, eb]; exact hr _ (by omega) _ hk) ?_ ll
      (by rw [two_val]; exact le_rfl) (by omega) (by omega)) fun r1 h1 => (spec_ok _).2 ⟨_, rfl, hr.put (by omega) hk h1 (hb _) (eb ▸ hb1 _)⟩
    intro v hv
    rw [two_val, List.mem_pair] at hv
    rcases hv with rfl | rfl
    exacts [e6 ▸ hp _ hk c, e8 ▸ hq _ hk c]
  · exact (spec_ok _).2 ⟨_, rfl, hr.mono fun i _ j _ => by split <;> simp_all⟩

set_option maxHeartbeats 800000 in
theorem deal_loop_spec (W : Usize) (o : Words) (y z lin : Std.Array Words 2#usize) (x1 x2 : Words)
    (hy : Halves .Dealer W.val y) (hz : Halves .Dealer W.val z) (hl : Halves .Dealer W.val lin) (h1 : x1.val.length = W.val)
    (h2 : x2.val.length = W.val) (ho : o.val.length + W.val < 2 ^ 31) :
    adder.Adder.deal_loop ⟨0#usize, W⟩ o y z lin x1 x2 ⦃ o' x => o'.val.length = o.val.length + W.val ∧ x.val.length = W.val ⦄ := by
  unfold adder.Adder.deal_loop
  have y0 := hy 0 (by omega) trivial; have y1 := hy 1 (by omega) trivial
  have z0 := hz 0 (by omega) trivial; have z1 := hz 1 (by omega) trivial
  have l0 := hl 0 (by omega) trivial; have l1 := hl 1 (by omega) trivial
  refine index_loop _ (fun i (x : Words × Words) => x.1.val.length = o.val.length + i ∧ x.2.val.length = W.val) _ _ _ _
    (by simp) ⟨by simp, h2⟩ ?_ ?_
  · rintro i it it' ⟨u, x⟩ hi e ⟨lu, lx⟩
    dsimp only at lu lx
    simp only [adder.Adder.deal_loop.body, e, bind_tc_ok]
    step with pair_at y 0#usize (by simp) as ⟨v1, e1⟩
    have : v1.val.length = W.val := e1 ▸ y0
    step with vec_read v1 i (by omega) as ⟨_⟩
    step with pair_at y 1#usize (by simp) as ⟨v2, e2⟩
    have : v2.val.length = W.val := e2 ▸ y1
    step with vec_read v2 i (by omega) as ⟨_⟩
    step as ⟨_⟩
    step with pair_at z 0#usize (by simp) as ⟨v3, e3⟩
    have : v3.val.length = W.val := e3 ▸ z0
    step with vec_read v3 i (by omega) as ⟨_⟩
    step with pair_at z 1#usize (by simp) as ⟨v4, e4⟩
    have : v4.val.length = W.val := e4 ▸ z1
    step with vec_read v4 i (by omega) as ⟨_⟩
    step as ⟨_⟩
    step as ⟨_⟩
    step with pair_at lin 0#usize (by simp) as ⟨v5, e5⟩
    have : v5.val.length = W.val := e5 ▸ l0
    step with vec_read v5 i (by omega) as ⟨_⟩
    step as ⟨_⟩
    step with pair_at lin 1#usize (by simp) as ⟨v6, e6⟩
    have : v6.val.length = W.val := e6 ▸ l1
    step with vec_read v6 i (by omega) as ⟨_⟩
    step as ⟨_⟩
    step with vec_read x1 i (by omega) as ⟨_⟩
    step with vec_write x i (by omega) as ⟨_, back, _, hb⟩
    step as ⟨g⟩
    have lb : (back g).val.length = W.val := by rw [hb, List.length_set, lx]
    step with vec_read (back g) i (lb ▸ hi) as ⟨g'⟩
    step with push_to u g' (by omega) as ⟨u', eu⟩
    exact ⟨_, rfl, by rw [eu, List.length_append, lu]; rfl, lb⟩
  · rintro it it' ⟨u, x⟩ e hu
    simp only [adder.Adder.deal_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hu⟩

/-- The rest of a deal: both relations and the new wire. -/
theorem deal_end (a : adder.Adder) {n : ℕ} (h : Loose a (n + 1)) (hr : Rels a.words.val (fun _ _ => n) a.rel)
    (hn : n < 2 ^ 18) (y z lin : Std.Array Words 2#usize) (hy : Halves a.role a.words.val y)
    (hz : Halves a.role a.words.val z) (hl : Halves a.role a.words.val lin) (x1 x2 : Words)
    (h1 : Has a.role 0 → x1.val.length = a.words.val) (h2 : Has a.role 1 → x2.val.length = a.words.val) :
    (halfRel a 0#usize y z lin y z x1 >>= fun c => halfRel c 1#usize y z lin z y x2 >>= fun d =>
      adder.Adder.push_wire d x1 x2) ⦃ m a' => m.val < a'.wires.val.length ∧ Fit a' (n + 2) ∧ Core a a' ∧
      a'.products = a.products ⦄ := by
  refine spec_bind (deal_half a hr 0#usize (by simp) y z lin y z x1 hy hz hl hy hz h1 (by omega)) ?_
  rintro _ ⟨t, rfl, ht⟩
  refine spec_bind (deal_half { a with rel := t } ht 1#usize (by simp) y z lin z y x2 hy hz hl hz hy h2
    (by split <;> omega)) ?_
  rintro _ ⟨u, rfl, hu⟩
  refine spec_mono (push_wire_spec _ x1 x2 (h.rel u) (by omega) h1 h2) ?_
  rintro ⟨m, a'⟩ ⟨p1, p2, p3, p4⟩
  refine ⟨p1, ⟨p2, ?_⟩, ⟨by rw [p4]; rfl, by dsimp only at p3 ⊢; omega⟩, by rw [p4]⟩
  rw [p4]
  have e0 : (0#usize).val = 0 := rfl
  have e1 : (1#usize).val = 1 := rfl
  exact hu.mono fun i _ j _ => by split_ifs <;> omega

theorem deal_spec (hw : Words64) (a : adder.Adder) {n : ℕ} (h : Fit a n) (hn : n < 2 ^ 18) (y z lin : Std.Array Words 2#usize)
    (hy : Halves a.role a.words.val y) (hz : Halves a.role a.words.val z) (hl : Halves a.role a.words.val lin) :
    adder.Adder.deal a y z lin ⦃ m a' => m.val < a'.wires.val.length ∧ Fit a' (n + 2) ∧ Core a a' ∧
      a'.products = a.products ⦄ := by
  obtain ⟨h, hr⟩ := h
  have := h.words
  have := h.out
  unfold adder.Adder.deal
  simp only [holds_eq, bind_tc_ok, empty_eq, role_eq, clone_w, lift]
  refine spec_bind (first_half a h) ?_
  rintro ⟨_, x1⟩ ⟨s, rfl, hs, hx⟩
  simp only [Std.uncurry_apply_pair]
  split
  · rename_i c
    have c : a.role = .Dealer := of_decide_eq_true c
    have c' : decide (a.role = .Second) = false := by simp [c]
    step with zeros _ clone64 as ⟨o, eo⟩
    refine spec_bind (deal_loop_spec a.words a.out y z lin x1 o (c ▸ hy) (c ▸ hz) (c ▸ hl) (hx (c ▸ trivial)) (by simp [eo])
      (by omega)) ?_
    rintro ⟨v, x2⟩ ⟨lv, l2⟩
    simp only [Std.uncurry_apply_pair, c', Bool.false_eq_true, if_false, bind_tc_ok]
    exact deal_end { a with stream_a := s, out := v } ⟨h.words, ⟨hs, h.streams.2⟩, (h.mono (by omega)).wires,
      (h.mono (by omega)).products, by dsimp only at lv ⊢; omega, h.inbox⟩ hr hn y z lin hy hz hl x1 x2 hx fun _ => l2
  · refine spec_bind (Pₘ := fun p : adder.Adder × Words => (∃ t m, p.1 = { a with stream_a := s, «at» := t, malformed := m }) ∧
      Loose p.1 n ∧ (Has a.role 1 → p.2.val.length = a.words.val)) ?_ ?_
    · split
      · refine spec_bind (take_spec hw _ (h.streamA hs)) ?_
        rintro ⟨x2, b⟩ ⟨l2, hb, eb⟩
        exact (spec_ok _).2 ⟨⟨_, _, eb⟩, hb, fun _ => l2⟩
      · rename_i c c'
        refine (spec_ok _).2 ⟨⟨_, _, rfl⟩, h.streamA hs, fun k => ?_⟩
        revert c c' k; cases a.role <;> simp [Has]
    rintro ⟨_, x2⟩ ⟨⟨t, m, rfl⟩, hb, h2⟩
    exact deal_end _ (hb.mono (by omega)) hr hn y z lin hy hz hl x1 x2 hx h2

theorem product_spec (hw : Words64) (a : adder.Adder) {n : ℕ} (h : Fit a n) (hn : n < 2 ^ 18) (y z : Usize)
    (hy : y.val < a.wires.val.length) (hz : z.val < a.wires.val.length) :
    adder.Adder.product a y z ⦃ m a' => m.val < a'.wires.val.length ∧ Fit a' (n + 2) ∧ Core a a' ∧
      a'.products = a.products ⦄ := by
  have z0 : (0#usize).val < a.wires.val.length := h.1.wires.1
  unfold adder.Adder.product
  exact spec_bind (halves_spec a h.1 y _ hy z0) fun _ h1 => spec_bind (halves_spec a h.1 z _ hz z0) fun _ h2 =>
    spec_bind (halves_spec a h.1 _ _ z0 z0) fun _ h3 => deal_spec hw a h hn _ _ _ h1 h2 h3

end Refine.Stateless.Total
