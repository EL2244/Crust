import Refine.Stateless.Proof.Total.AdderCore
/-! # Products of masks, linear values and openings -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (vec_read slice_read vec_write set_at zeros clone32 clone64)

theorem sink_spec {m : ℕ} (s : Slice Usize) (i : Usize) (hi : i.val < s.val.length) (h : Under m s.val) :
    adder.sink s i ⦃ r => r.val.length = s.val.length ∧ Under m r.val ⦄ := by
  unfold adder.sink adder.sink_loop
  refine index_loop _ (fun _ (r : Slice Usize) => r.val.length = s.val.length ∧ Under m r.val) _ _ _ _ (by simp) ⟨rfl, h⟩ ?_ ?_
  · rintro k it it' r hk e ⟨lr, hr⟩
    simp only [adder.sink_loop.body, e, bind_tc_ok]
    step as ⟨j, ej⟩
    step as ⟨j1, ej1⟩
    step with slice_at r j1 (by omega) as ⟨x, hx⟩
    step with slice_at r j (by omega) as ⟨y, hy⟩
    split
    · step as ⟨j2, ej2⟩
      step as ⟨r1, e1⟩
      step as ⟨r2, e2⟩
      exact ⟨_, rfl, by simp [e2, e1, lr], by simpa [e2, e1] using (hr.set (hr y hy) _).set (hr x hx) _⟩
    · exact (spec_ok _).2 ⟨_, rfl, lr, hr⟩
  · intro it it' r e hr
    simp only [adder.sink_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem chosen_spec {m : ℕ} (l : Slice Usize) (s : Usize) (hl : l.val.length ≤ 3) (h : Under m l.val) (h1 : 1 ≤ s.val)
    (h2 : s.val < 2 ^ l.val.length) :
    adder.chosen l s ⦃ r => 1 ≤ r.val.length ∧ r.val.length ≤ 3 ∧ Under m r.val ⦄ := by
  unfold adder.chosen adder.chosen_loop0 adder.chosen_loop1
  refine spec_bind (index_loop _ (fun i (r : alloc.vec.Vec Usize) => r.val.length ≤ i ∧ Under m r.val ∧
    (s.val % 2 ^ i ≠ 0 → 1 ≤ r.val.length)) (fun r => 1 ≤ r.val.length ∧ r.val.length ≤ 3 ∧ Under m r.val) _ _ _ (by simp)
    ⟨by simp, by simpa using Under.nil, by simp [Nat.mod_one]⟩ ?_ ?_) ?_
  · rintro i it it' r hi e ⟨lr, hr, hs⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [adder.chosen_loop0.body, e, bind_tc_ok]
    step with shr_spec s i (by omega) as ⟨x, ex⟩
    step as ⟨y, ey⟩
    have ey : y.val = s.val / 2 ^ i.val % 2 := by simp [ey, ex]
    split
    · step with slice_at l i hi as ⟨z, hz⟩
      step with push_to r z (by omega) as ⟨r', er⟩
      exact ⟨_, rfl, by simp [er]; omega, er ▸ hr.concat (h z hz), fun _ => by simp [er]⟩
    · rename_i c
      have : y.val ≠ 1 := fun k => c (UScalar.eq_of_val_eq k)
      refine (spec_ok _).2 ⟨_, rfl, by omega, hr, fun k => hs ?_⟩
      rw [Nat.mod_pow_succ, show s.val / 2 ^ i.val % 2 = 0 by omega] at k
      simpa using k
  · rintro it it' r e ⟨lr, hr, hs⟩
    simp only [adder.chosen_loop0.body, e, bind_tc_ok]
    have e' : l.len.val = l.val.length := by simp
    rw [e'] at lr hs
    exact (spec_ok _).2 ⟨_, rfl, hs (by rw [Nat.mod_eq_of_lt h2]; omega), by omega, hr⟩
  rintro r ⟨l1, l3, hr⟩
  refine index_loop _ (fun _ (x : alloc.vec.Vec Usize) => x.val.length = r.val.length ∧ Under m x.val) _ _ _ _
    (by simpa using l1) ⟨rfl, hr⟩ ?_ ?_
  · rintro i it it' x hi e ⟨lx, hx⟩
    have hi : i.val < r.val.length := by simpa using hi
    simp only [adder.chosen_loop1.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (sink_spec (m := m) _ i (lx ▸ hi : i.val < x.val.length) hx) fun y ⟨ly, hy⟩ => ?_
    exact (spec_ok _).2 ⟨_, rfl, ly.trans lx, hy⟩
  · rintro it it' x e ⟨lx, hx⟩
    simp only [adder.chosen_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, by omega, hx⟩

theorem listEq_ends : ∀ a b : List Usize, core.cmp.listEq core.cmp.PartialEqUsize a b ⦃ _ => True ⦄ := by
  intro a
  induction a with
  | nil => intro b; cases b <;> simp [core.cmp.listEq]
  | cons x a ih =>
    intro b
    cases b with
    | nil => simp [core.cmp.listEq]
    | cons y b =>
      simp only [core.cmp.listEq, core.cmp.PartialEqUsize, liftFun2, bind_tc_ok]
      split
      exacts [ih b, (spec_ok _).2 trivial]
theorem product_place_spec (a : adder.Adder) (s : Slice Usize) : adder.Adder.product_place a s ⦃ _ => True ⦄ := by
  unfold adder.Adder.product_place adder.Adder.product_place_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' f hi e _
    simp only [adder.Adder.product_place_loop.body, e, bind_tc_ok]
    split
    · step with vec_at a.products i (by simpa using hi) as ⟨x, y, _⟩
      refine spec_bind (Pₘ := fun _ => True) ?_ fun b _ => ?_
      · unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
        split
        exacts [listEq_ends _ _, (spec_ok _).2 trivial]
      split <;> simp
    · exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  · intro it it' f e _
    simp only [adder.Adder.product_place_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩

theorem mask_product_spec (hw : Words64) (k : ℕ) : ∀ (a : adder.Adder) {n : ℕ} (_ : Fit a n) (_ : n + 2 * k < 2 ^ 17)
    (s : Slice Usize) (_ : s.val.length = k + 2) (_ : Under a.wires.val.length s.val),
    adder.Adder.mask_product a s ⦃ m a' => m.val < a'.wires.val.length ∧ Fit a' (n + 2 * (k + 1)) ∧ Core a a' ⦄ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a n h hn s ls hs
  rw [adder.Adder.mask_product]
  refine spec_bind (product_place_spec a s) fun f _ => ?_
  dsimp only
  split
  · rename_i c
    step with vec_at a.products f (by scalar_tac) as ⟨x, y, hx⟩
    exact ⟨h.1.products.2 _ hx, h.mono (by omega), .refl a⟩
  refine spec_bind (Pₘ := fun p : adder.Adder × Usize => p.2.val < p.1.wires.val.length ∧ Fit p.1 (n + 2 * k) ∧ Core a p.1) ?_ ?_
  · split
    · step with slice_at s 0#usize (by simp; omega) as ⟨x, hx⟩
      exact ⟨hs x hx, h.mono (by omega), .refl a⟩
    · rename_i c
      have c : k ≠ 0 := fun e => c (UScalar.eq_of_val_eq (by simp [ls, e]))
      step as ⟨i, ei⟩
      have ei : i.val = k + 1 := by simp [ls] at ei; omega
      step as ⟨t, et, lt⟩
      refine spec_bind (ih (k - 1) (by omega) a h (by omega) t (by have : t.val.length = i.val := lt; omega)
        (fun x hx => hs x (by rw [et] at hx; exact List.mem_of_mem_take hx))) ?_
      rintro ⟨m, b⟩ ⟨p1, p2, p3⟩
      exact (spec_ok _).2 ⟨p1, p2.mono (by omega), p3⟩
  rintro ⟨b, x⟩ ⟨hx, hb, cb⟩
  simp only [Std.uncurry_apply_pair]
  step as ⟨i, ei⟩
  step with slice_at s i (by simp at ei; omega) as ⟨y, hy⟩
  refine spec_bind (product_spec hw b hb (by omega) x y hx ((hs y hy).trans_le cb.2)) ?_
  rintro ⟨m, c⟩ ⟨p1, ⟨p2, p2'⟩, p3, p4⟩
  simp only [Std.uncurry_apply_pair, to_vecSize, bind_tc_ok]
  have := hb.1.products.1
  dsimp only at this p4
  step with push_to c.products _ (by rw [p4]; omega) as ⟨v, ev⟩
  refine ⟨p1, ⟨⟨p2.words, p2.streams, p2.wires, ⟨by simp [ev, p4]; omega, fun z hz => ?_⟩, p2.out, p2.inbox⟩, p2'⟩, cb.trans p3⟩
  rcases List.mem_append.1 (ev ▸ hz) with hz | hz
  exacts [p2.products.2 z hz, List.mem_singleton.1 hz ▸ p1]
theorem mask_product_le (hw : Words64) (a : adder.Adder) {n : ℕ} (h : Fit a n) (hn : n < 2 ^ 16) (s : Slice Usize)
    (h2 : 2 ≤ s.val.length) (h3 : s.val.length ≤ 3) (hs : Under a.wires.val.length s.val) :
    adder.Adder.mask_product a s ⦃ m a' => m.val < a'.wires.val.length ∧ Fit a' (n + 4) ∧ Core a a' ⦄ :=
  spec_mono (mask_product_spec hw (s.val.length - 2) a h (by omega) s (by omega) hs) fun ⟨_, _⟩ ⟨p1, p2, p3⟩ =>
    ⟨p1, p2.mono (by omega), p3⟩

theorem deal_sets_spec (hw : Words64) (a : adder.Adder) {n : ℕ} (h : Fit a n) (hn : n < 2 ^ 15) (l : Slice Usize)
    (hl : l.val.length ≤ 3) (hs : Under a.wires.val.length l.val) :
    adder.Adder.deal_sets a l ⦃ a' => Fit a' (n + 28) ∧ Core a a' ⦄ := by
  unfold adder.Adder.deal_sets adder.Adder.deal_sets_loop
  refine spec_bind (pow_spec l.len (by simp; omega)) fun b ⟨eb, b1⟩ => ?_
  have b8 : b.val ≤ 8 := eb ▸ pow_le (by simpa using hl)
  refine index_loop _ (fun s (x : adder.Adder) => 1 ≤ s ∧ Fit x (n + 4 * (s - 1)) ∧ Core a x) _ _ _ _ (by simpa using b1)
    ⟨le_rfl, h, .refl a⟩ ?_ ?_
  · rintro s it it' x hs' e ⟨s1, hx, cx⟩
    simp only [adder.Adder.deal_sets_loop.body, e, bind_tc_ok]
    step with chosen_spec l s hl hs s1 (by simpa [eb] using hs') as ⟨t, t1, t3, ht⟩
    split
    · rename_i c
      refine spec_bind (mask_product_le hw x hx (by omega) t.deref (by rw [deref_val]; scalar_tac) (by simpa using t3)
        (by simpa using ht.mono cx.2)) ?_
      rintro ⟨m, y⟩ ⟨-, p2, p3⟩
      exact (spec_ok _).2 ⟨_, rfl, by omega, p2.mono (by omega), cx.trans p3⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega, hx.mono (by omega), cx⟩
  · rintro it it' x e ⟨-, hx, cx⟩
    simp only [adder.Adder.deal_sets_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.mono (by omega), cx⟩

/-- Opened values with their masks. -/
def Opened (ρ : adder.Role) (W m : ℕ) (l : List (Words × Usize)) : Prop :=
  ∀ x ∈ l, x.2.val < m ∧ (ρ ≠ .Dealer → x.1.val.length = W)
/-- The wire of one set of masks. -/
theorem set_wire (hw : Words64) (x : adder.Adder) {n : ℕ} (hx : Fit x n) (hn : n < 2 ^ 16) (t : alloc.vec.Vec Usize)
    (t1 : 1 ≤ t.val.length) (t3 : t.val.length ≤ 3) (ht : Under x.wires.val.length t.val) :
    (if t.len = 1#usize then do
      let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) t 0#usize
      ok (x, w)
    else do
      let (w, y) ← adder.Adder.mask_product x t.deref
      ok (y, w)) ⦃ y w => w.val < y.wires.val.length ∧ Fit y (n + 4) ∧ Core x y ⦄ := by
  split
  · step with vec_at t 0#usize t1 as ⟨w, hw⟩
    exact ⟨ht w hw, hx.mono (by omega), .refl x⟩
  · rename_i c
    have c : t.val.length ≠ 1 := fun e => c (UScalar.eq_of_val_eq (by simpa using e))
    refine spec_bind (mask_product_le hw x hx hn t.deref (by simp; omega) (by simpa using t3) (by simpa using ht)) ?_
    rintro ⟨m, y⟩ p
    exact (spec_ok _).2 p
theorem masks_loop {m : ℕ} {ρ W} (ops : Slice (Words × Usize)) (h : Opened ρ W m ops.val) (hl : ops.val.length ≤ 3)
    (body : Span × alloc.vec.Vec Usize → Result (ControlFlow (Span × alloc.vec.Vec Usize) (alloc.vec.Vec Usize)))
    (hb : ∀ it x, body (it, x) = adder.Adder.expand_loop0.body ops it x) :
    loop body (⟨0#usize, ops.len⟩, alloc.vec.Vec.with_capacity Usize ops.len) ⦃ r =>
      r.val.length = ops.val.length ∧ Under m r.val ⦄ := by
  refine index_loop _ (fun i (r : alloc.vec.Vec Usize) => r.val.length = i ∧ Under m r.val) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simpa [alloc.vec.Vec.with_capacity] using Under.nil⟩ ?_ ?_
  · rintro i it it' r hi e ⟨lr, hr⟩
    have hi : i.val < ops.val.length := by simpa using hi
    simp only [hb, adder.Adder.expand_loop0.body, e, bind_tc_ok]
    step with slice_at ops i hi as ⟨u, k, hk⟩
    step with push_to r k (by omega) as ⟨r', er⟩
    exact ⟨_, rfl, by simp [er, lr], er ▸ hr.concat (h _ hk).1⟩
  · rintro it it' r e ⟨lr, hr⟩
    simp only [hb, adder.Adder.expand_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using lr, hr⟩

theorem ones_spec (W : Usize) : (do let i ← lift (~~~ 0#u64); alloc.vec.from_elem core.clone.CloneU64 i W) ⦃ v =>
    v.val.length = W.val ⦄ := by
  simp only [lift, bind_tc_ok]
  step with zeros _ clone64 as ⟨o, eo⟩
  simp [eo]

theorem expand_spec (hw : Words64) (a : adder.Adder) {n : ℕ} (h : Fit a n) (hn : n < 2 ^ 15) (ops : Slice (Words × Usize))
    (hl : ops.val.length ≤ 3) (ho : Opened a.role a.words.val a.wires.val.length ops.val) :
    adder.Adder.expand a ops ⦃ x a' => LinOk a.role a.words.val a'.wires.val.length 7 x ∧ Fit a' (n + 28) ∧ Core a a' ⦄ := by
  unfold adder.Adder.expand
  simp only [role_eq, bind_tc_ok]
  by_cases c : a.role = .Dealer
  · simp only [c, decide_true, if_true, bind_tc_ok]
    refine spec_bind (masks_loop ops ho hl _ fun _ _ => rfl) fun ms ⟨lm, hm⟩ => ?_
    refine spec_bind (pow_spec ops.len (by simp; omega)) fun b ⟨eb, b1⟩ => ?_
    have b8 : b.val ≤ 8 := eb ▸ pow_le (by simpa using hl)
    unfold adder.Adder.expand_loop1
    refine spec_bind (index_loop _ (fun s (x : adder.Adder × alloc.vec.Vec Usize) => 1 ≤ s ∧ Fit x.1 (n + 4 * (s - 1)) ∧
      Core a x.1 ∧ x.2.val.length ≤ s - 1 ∧ Under x.1.wires.val.length x.2.val) (fun x => Fit x.1 (n + 28) ∧ Core a x.1 ∧
      x.2.val.length ≤ 7 ∧ Under x.1.wires.val.length x.2.val) _ _ _ (by simpa using b1)
      ⟨le_rfl, h, .refl a, by simp, by simpa using Under.nil⟩ ?_ ?_) ?_
    · rintro s it it' ⟨x, ws⟩ hs e ⟨s1, hx, cx, lw, hw'⟩
      dsimp only at hx cx lw hw'
      simp only [adder.Adder.expand_loop1.body, e, bind_tc_ok]
      step with chosen_spec ms.deref s (by simpa [lm] using hl) (by rw [deref_val]; exact hm) s1 (by simpa [eb, lm] using hs) as ⟨t, t1, t3, ht⟩
      refine spec_bind (set_wire hw x hx (by omega) t t1 t3 (ht.mono cx.2)) ?_
      rintro ⟨y, w⟩ ⟨p1, p2, p3⟩
      simp only [Std.uncurry_apply_pair]
      step with push_to ws w (by omega) as ⟨v, ev⟩
      exact ⟨_, rfl, by omega, p2.mono (by omega), cx.trans p3, by simp [ev]; omega, ev ▸ (hw'.mono p3.2).concat p1⟩
    · rintro it it' ⟨x, ws⟩ e ⟨-, hx, cx, lw, hw'⟩
      simp only [adder.Adder.expand_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx.mono (by omega), cx, lw.trans (by omega), hw'⟩
    rintro ⟨x, ws⟩ ⟨hx, cx, lw, hw'⟩
    exact (spec_ok _).2 ⟨⟨lw, by simp, hw', fun k => absurd rfl k⟩, hx, cx⟩
  simp only [c, decide_false, Bool.false_eq_true, if_false]
  refine spec_bind (ones_spec a.words) fun k0 l0 => ?_
  unfold adder.Adder.expand_loop2
  refine spec_bind (index_loop _ (fun _ (v : Words) => v.val.length = a.words.val) (fun v : Words => v.val.length = a.words.val)
    _ _ _ (by simp) l0 ?_ ?_) fun k lk => ?_
  · intro i it it' v hi e lv
    simp only [adder.Adder.expand_loop2.body, e, bind_tc_ok]
    step with slice_at ops i (by simpa using hi) as ⟨u, m, hu⟩
    step with and_w v u lv ((ho _ hu).2 c) as ⟨r, lr⟩
    exact ⟨_, rfl, lr⟩
  · intro it it' v e lv
    simp only [adder.Adder.expand_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lv⟩
  refine spec_bind (masks_loop ops ho hl _ fun _ _ => rfl) fun ms ⟨lm, hm⟩ => ?_
  refine spec_bind (pow_spec ops.len (by simp; omega)) fun b ⟨eb, b1⟩ => ?_
  have b8 : b.val ≤ 8 := eb ▸ pow_le (by simpa using hl)
  unfold adder.Adder.expand_loop4
  let P (s : ℕ) (x : adder.Adder) (ws : alloc.vec.Vec Usize) (cs : alloc.vec.Vec Words) : Prop :=
    Fit x (n + 4 * (s - 1)) ∧ Core a x ∧ ws.val.length = s - 1 ∧ Under x.wires.val.length ws.val ∧ cs.val.length = s - 1 ∧
      All a.words.val cs.val
  refine spec_bind (index_loop _ (fun s y => 1 ≤ s ∧ ∃ (x : adder.Adder), ∃ ws cs, y = (x.plan, x.role, x.words, x.seed_a, x.seed_b, x.stream_a, x.stream_b, x.wires, x.index_a, x.index_b, 
      x.r, x.a, x.mono, x.pre, x.g, x.p, x.products, x.pending, x.opened, x.carry_mask, x.top_products, 
      x.eta, x.top_open, x.out, x.inbox, x.at, x.rel, x.malformed, ws, cs) ∧ P s x ws cs)
    (fun y => ∃ (x : adder.Adder), ∃ ws cs, y = (x.plan, x.role, x.words, x.seed_a, x.seed_b, x.stream_a, x.stream_b, x.wires, x.index_a, x.index_b, 
      x.r, x.a, x.mono, x.pre, x.g, x.p, x.products, x.pending, x.opened, x.carry_mask, x.top_products, 
      x.eta, x.top_open, x.out, x.inbox, x.at, x.rel, x.malformed, ws, cs) ∧ P b.val x ws cs) _ _ _ (by simpa using b1)
    ⟨le_rfl, a, _, _, rfl, h, .refl a, by simp, by simpa using Under.nil, by simp, by simpa using All.nil⟩ ?_ ?_) ?_
  · rintro s it it' _ hs e ⟨s1, x, ws, cs, rfl, hx, cx, lw, hw', lc, hc⟩
    simp only [adder.Adder.expand_loop4.body, e, bind_tc_ok]
    step with chosen_spec ms.deref s (by simpa [lm] using hl) (by rw [deref_val]; exact hm) s1 (by simpa [eb, lm] using hs) as ⟨t, t1, t3, ht⟩
    refine spec_bind (set_wire hw x hx (by omega) t t1 t3 (ht.mono cx.2)) ?_
    rintro ⟨y, w⟩ ⟨p1, p2, p3⟩
    simp only [Std.uncurry_apply_pair]
    have cy := cx.trans p3
    step with push_to ws w (by omega) as ⟨v, ev⟩
    step as ⟨z⟩
    step with zeros _ clone64 as ⟨o, eo⟩
    unfold adder.Adder.expand_loop4_loop0
    refine spec_bind (index_loop _ (fun _ (v : Words) => v.val.length = a.words.val) (fun v : Words => v.val.length = a.words.val)
      _ _ _ (by simp) (by simp [eo, cy.words]) ?_ ?_) fun u lu => ?_
    · intro i jt jt' v hi e' lv
      have hi : i.val < ops.val.length := by simpa using hi
      simp only [adder.Adder.expand_loop4_loop0.body, e', bind_tc_ok]
      step with shr_spec s i (by omega) as ⟨_⟩
      step as ⟨_⟩
      split
      · step with slice_at ops i hi as ⟨u, m, hu⟩
        step with and_w v u lv ((ho _ hu).2 c) as ⟨r, lr⟩
        exact ⟨_, rfl, lr⟩
      · exact (spec_ok _).2 ⟨_, rfl, lv⟩
    · intro jt jt' v e' lv
      simp only [adder.Adder.expand_loop4_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, lv⟩
    step with push_to cs u (by omega) as ⟨cs', ec⟩
    exact ⟨_, rfl, by omega, y, v, cs', rfl, p2.mono (by omega), cy, by simp [ev]; omega, ev ▸ (hw'.mono p3.2).concat p1,
      by simp [ec]; omega, ec ▸ hc.concat lu⟩
  · rintro it it' _ e ⟨-, x, ws, cs, rfl, hp⟩
    simp only [adder.Adder.expand_loop4.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, x, ws, cs, rfl, hp⟩
  rintro _ ⟨x, ws, cs, rfl, hx, cx, lw, hw', lc, hc⟩
  exact (spec_ok _).2 ⟨⟨by dsimp only; omega, by dsimp only; omega, hw', fun _ => ⟨lc.trans lw.symm, hc, lk⟩⟩,
    hx.mono (by omega), cx⟩

theorem sum_spec (a : adder.Adder) {m L L' : ℕ} (x y : adder.Lin) (hx : LinOk a.role a.words.val m L x)
    (hy : LinOk a.role a.words.val m L' y) (hL : L + L' < 2 ^ 10) :
    adder.Adder.sum a x y ⦃ z => LinOk a.role a.words.val m (L + L') z ⦄ := by
  have := usize_big
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  unfold adder.Adder.sum adder.Adder.sum_loop
  simp only [clone_u, clone_ws, bind_tc_ok, role_eq]
  step with extend_spec' core.clone.CloneUsize (fun _ => rfl) x.wires y.wires.deref (by simp; omega) as ⟨ws, ew⟩
  refine spec_bind (index_loop _ (fun i (v : alloc.vec.Vec Words) => v.val = x.coefs.val ++ y.coefs.val.take i)
    (fun v => v.val = x.coefs.val ++ y.coefs.val) _ _ _ (by simp) (by simp) ?_ ?_) fun cs ec => ?_
  · intro i it it' v hi e ev
    have hi : i.val < y.coefs.val.length := by simpa using hi
    simp only [adder.Adder.sum_loop.body, e, bind_tc_ok, clone_w]
    step as ⟨u, eu⟩
    step with push_to v u (by simp [ev]; omega) as ⟨v', ev'⟩
    exact ⟨_, rfl, by rw [ev', ev, eu, List.append_assoc, List.take_succ_eq_append_getElem hi]⟩
  · intro it it' v e ev
    simp only [adder.Adder.sum_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ev⟩
  have a1 : ws.val.length ≤ L + L' := by simp [ew]; omega
  have a2 : cs.val.length ≤ L + L' := by simp [ec]; omega
  have a3 : Under m ws.val := ew ▸ x3.append (by rw [deref_val]; exact y3)
  split
  · rename_i c
    exact (spec_ok _).2 ⟨a1, a2, a3, fun k => absurd (of_decide_eq_true c) k⟩
  · rename_i c
    have c : a.role ≠ .Dealer := fun k => c (decide_eq_true k)
    step with xor_w _ _ (x4 c).2.2 (y4 c).2.2 as ⟨k, lk⟩
    exact ⟨a1, a2, a3, fun _ => ⟨by simp [ew, ec, (x4 c).1, (y4 c).1], ec ▸ (x4 c).2.1.append (y4 c).2.1, lk⟩⟩

end Refine.Stateless.Total
