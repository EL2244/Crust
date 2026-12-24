import Refine.Stateless.Proof.Total.AdderDeal
/-! # The exchanges of the adder -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (vec_read slice_read vec_write set_at zeros clone32 clone64)

variable {a : adder.Adder} {w : ℕ} {D : PD}
theorem budget_le (w : ℕ) (st : Stage) (h : ∀ e, st = .heard e ∨ st = .opened e ∨ st = .dealt e → e ≤ PD.E (planData w))
    (h1 : ∀ e, st = .opened e ∨ st = .dealt e → 1 ≤ e) : budget (planData w) st ≤ 2501 := by
  have g := good w
  have u := g.upTo.2
  have := g.sizes
  cases st <;> simp only [budget] <;> try omega
  all_goals (rename_i e; have he := h e (by simp); have := u e (by omega); split <;> try omega)
  all_goals (have := h1 e (by simp); omega)
theorem At.budget {st : Stage} (h : At a w st) : budget (planData w) st ≤ 2501 := budget_le w st
  (by rintro e (rfl | rfl | rfl); exacts [h.2.2.1, h.2.2.2.1, h.2.2.2.1]) (by rintro e (rfl | rfl); exacts [h.2.2.1, h.2.2.1])
theorem PD.off_succ (D : PD) (e k : ℕ) : D.off e (k + 1) = D.off e k + if D.exs[k]! = e then (D.opens k).length else 0 := by
  simp [PD.off, List.range_succ]
theorem PD.cnt_succ (D : PD) (e k : ℕ) : D.cnt e (k + 1) = D.cnt e k + if D.exs[k]! = e then 1 else 0 := by
  simp [PD.cnt, List.range_succ]
theorem PD.off_mono (D : PD) (e : ℕ) : Monotone (D.off e) := monotone_nat_of_le_succ fun k => by rw [D.off_succ]; omega
theorem PD.cnt_mono (D : PD) (e : ℕ) : Monotone (D.cnt e) := monotone_nat_of_le_succ fun k => by rw [D.cnt_succ]; omega
theorem PD.Good.off_le (g : D.Good) (e : ℕ) : ∀ k ≤ D.nn, D.off e k ≤ 4 * k
  | 0, _ => by simp [PD.off]
  | k + 1, h => by
    have := g.off_le e k (by omega)
    have := (g.opens k (by omega)).1
    rw [D.off_succ]; split <;> omega
theorem PD.Good.root (g : D.Good) : D.Done (D.E - 1) (D.nd + D.nn - 1) := by
  have := g.sizes
  exact .inr (by rw [show D.nd + D.nn - 1 - D.nd = D.nn - 1 by omega]; unfold PD.E; omega)
theorem Said.base {b : adder.Adder} (h : Said a b) (hb : Base (still a) w) : Base (still b) w := by
  rw [h.1]; exact ⟨hb.plan, hb.ia, hb.ib, hb.r, hb.top_open⟩
theorem Said.same {b : adder.Adder} (h : Said a b) : Same a b := Core.same (a := { a with pending := b.pending }) h
theorem Said.opened {b : adder.Adder} (h : Said a b) : b.opened = a.opened := congrArg Still.opened h.1
theorem Fit.clear {n : ℕ} (h : Fit a n) (p) : Fit { a with pending := p } n :=
  ⟨⟨h.1.words, h.1.streams, h.1.wires, h.1.products, h.1.out, h.1.inbox⟩, h.2⟩
theorem ex_at {ex : alloc.vec.Vec Usize} (g : D.Good) (e : nats ex.val = D.exs) (k : Usize) (hk : k.val < D.nn) :
    alloc.vec.Vec.index_usize ex k ⦃ x => x.val = D.exs[k.val]! ⦄ :=
  spec_mono (vec_read ex k (by have := congrArg List.length e; simp [nats, g.sizes.2.2.2.2.2.2.2.1] at this; omega))
    fun x ex => by rw [ex, ← nats_at, e]

theorem open_spec [nunatak_stateless.Ext] (K : Keyed) (e : Usize) (he : 1 ≤ e.val) (hE : e.val ≤ PD.E (planData w))
    (h : At a w (.heard (e.val - 1))) (v : Std.Array U8 64#usize) :
    adder.Adder.open a e v ⦃ o a' => o.val.length ≤ 2 ^ 16 ∧ At a' w (.opened e.val) ∧ Same a a' ⦄ := by
  have bud := h.budget
  obtain ⟨hb, hf, -, bb, lo, -⟩ := h
  have g := good w
  have rd : PlanIs a.plan _ := plan_words hb.plan
  have sz := g.sizes
  have u := g.upTo.2 e.val (by omega)
  have u' := g.upTo.2 (e.val - 1) (by omega)
  have := usize_big
  rw [budget, if_neg (by omega)] at hf bud
  unfold adder.Adder.open
  refine spec_bind (key_spec K a v) ?_
  rintro _ ⟨s, t, hs, ht, rfl⟩
  refine spec_bind (room_spec _ _ opened_le (hf.1.words.trans (by norm_num))) fun _ _ => ?_
  simp only [cap_new]
  step with needs_p_spec rd g as ⟨need, en⟩
  step with exchanges_at rd g as ⟨E, eE⟩
  let b : adder.Adder := { a with stream_a := s, stream_b := t, pending := alloc.vec.Vec.new _ }
  have fb : Fit b _ := (hf.keyed hs ht).clear _
  have sb : Said a b := ⟨rfl, le_rfl⟩
  have pb : Pending (still b) b.wires.val.length 0 35 := ⟨rfl, by simp [still, b]⟩
  split
  · rename_i c
    have c : e.val = PD.E (planData w) := eE ▸ congrArg UScalar.val c
    have big := usize_big
    have nd : a.plan.digits.len.val = PD.nd (planData w) := by simpa using rd.nd
    have nn : a.plan.nodes.len.val = PD.nn (planData w) := by simpa using rd.nn
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have lg : a.g.val.length = _ := bb.lens.1
    step with vec_read a.g i3 (by omega) as ⟨x, ex⟩
    have hx := (bb.lins i3.val (by omega) (by rw [e3, e2, nd, nn, c]; exact g.root)).1.mono le_rfl (PD.cap_le _ _).2
    rw [clone_lin, bind_tc_ok]
    refine spec_bind (say_spec b fb (by omega) x le_rfl (by omega) (ex ▸ hx) pb (by omega)) ?_
    rintro ⟨o, y⟩ ⟨p1, p2, p3, p4⟩
    have sy := sb.trans p3
    have lp : y.pending.val.length = 1 := p4.1
    simp only [Std.uncurry_apply_pair]
    step with vec_at y.pending 0#usize (by simp [lp]) as ⟨q1, q2, q3, hq⟩
    have p1 : o.val.length ≤ 1536 := p1
    step with extend_spec' core.clone.CloneU64 (fun _ => rfl) (alloc.vec.Vec.new U64) o.deref (by simp) as ⟨o', eo⟩
    have by' := sy.built bb
    have bs := sy.base hb
    refine ⟨by simp [eo]; omega, ⟨⟨bs.plan, bs.ia, bs.ib, bs.r, bs.top_open⟩, ?_, he, hE, ⟨by'.a, by'.pre, by'.lens, by'.lins⟩,
      (show y.opened.val.length < _ by rw [sy.opened]; exact lt_of_le_of_lt lo (by omega)), by rw [if_pos c]; exact p4,
      fun _ => (p4.2 _ hq).1⟩, sy.same⟩
    rw [budget, if_pos c]
    exact ⟨⟨p2.1.words, p2.1.streams, (p2.1.mono (by omega)).wires, (p2.1.mono (by omega)).products,
      p2.1.out.trans (by omega), p2.1.inbox⟩, p2.2.mono fun _ _ _ _ => by omega⟩
  rename_i c
  have c : e.val ≠ PD.E (planData w) := fun k => c (UScalar.eq_of_val_eq (k.trans eE.symm))
  generalize hD : planData w = D0 at *
  obtain ⟨D, rfl⟩ : ∃ D : PD, D = D0 := ⟨D0, rfl⟩
  step with node_exchanges_spec rd g as ⟨ex, eex⟩
  unfold adder.Adder.open_loop
  refine index_loop _ (fun k (x : adder.Adder × Words) => x.2.val.length ≤ 1536 * D.off e.val k ∧
    Fit x.1 (111 + 456 * D.upTo (e.val - 1) + 144 * D.cnt e.val k) ∧ Said a x.1 ∧
    Pending (still x.1) x.1.wires.val.length (D.off e.val k) 35) _ _ _ _ (by simp) ⟨by simp, fb, sb, pb⟩ ?_ ?_
  · rintro k it it' ⟨x, o⟩ hk e' ⟨l1, hx, sx, px⟩
    have hk : k.val < D.nn := by simpa [rd.nn] using hk
    have o4 := g.off_le e.val k.val (by omega)
    have c5 := D.cnt_mono e.val hk.le
    dsimp only at l1 hx sx px
    simp only [adder.Adder.open_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    step with ex_at g eex k hk as ⟨i, ei⟩
    rw [D.off_succ, D.cnt_succ, ← ei]
    split
    · rename_i d
      subst d
      refine spec_bind (open_node_spec x hx (by omega) (sx.same.1.symm ▸ rd) g k hk ei.symm (sx.built bb) px (by omega) need.deref
        (by simpa using en) o l1) ?_
      rintro ⟨y, o'⟩ ⟨p1, p2, p3, p4⟩
      exact (spec_ok _).2 ⟨_, rfl, by simpa using p1, by simpa [mul_add, ← add_assoc] using p2, sx.trans p3, by simpa using p4⟩
    · rename_i d
      have d : i.val ≠ e.val := fun k => d (UScalar.eq_of_val_eq k)
      exact (spec_ok _).2 ⟨_, rfl, by simpa [d] using l1, by simpa [d] using hx, sx, by simpa [d] using px⟩
  · rintro it it' ⟨x, o⟩ e' ⟨l1, hx, sx, px⟩
    have nn : a.plan.nodes.len.val = D.nn := by simpa using rd.nn
    have o4 := g.off_le e.val D.nn le_rfl
    rw [nn] at l1 hx px
    simp only [adder.Adder.open_loop.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by dsimp only at l1 ⊢; omega, ⟨sx.base hb, by rw [hD, budget, if_neg c]; exact hx, ?_⟩, sx.same⟩
    rw [hD]
    exact ⟨he, hE, sx.built bb, (show x.opened.val.length < _ by rw [sx.opened]; exact lt_of_le_of_lt lo (by omega)),
      by rw [if_neg c]; exact px, fun k => absurd k c⟩

theorem Core.at {b : adder.Adder} (h : Core a b) (hb : Base (still a) w) {e c} (bb : Built (still a) D a.wires.val.length e)
    (hp : Pending (still a) a.wires.val.length c 35) :
    Base (still b) w ∧ Built (still b) D b.wires.val.length e ∧ Pending (still b) b.wires.val.length c 35 := by
  rw [h.1]; exact ⟨hb, bb.mono h.2, hp.mono h.2⟩
theorem deal_products_spec (hw : Words64) (e : Usize) (h : At a w (.opened e.val)) :
    adder.Adder.deal_products a e ⦃ a' => At a' w (.dealt e.val) ∧ Same a a' ⦄ := by
  have bud := h.budget
  obtain ⟨hb, hf, he, hE, bb, lo, hp, hc⟩ := h
  have g := good w
  have rd : PlanIs a.plan _ := plan_words hb.plan
  have sz := g.sizes
  have u := g.upTo.2 e.val (by omega)
  have := usize_big
  unfold adder.Adder.deal_products
  step with exchanges_at rd g as ⟨E, eE⟩
  split
  · rename_i c
    have c : e.val = PD.E (planData w) := eE ▸ congrArg UScalar.val c
    rw [budget, if_pos c] at hf
    have tp := rd.top
    have cm : a.carry_mask.val < a.wires.val.length := hc c
    simp only [lift, bind_tc_ok]
    unfold adder.Adder.deal_products_loop0
    generalize ez : alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [0#usize])) = z
    have ez : z.val = [0#usize] := ez ▸ rfl
    let I (k : ℕ) (x : adder.Adder) : Prop := Fit x (2425 + 2 * k) ∧ Core { a with top_products := x.top_products } x ∧
      x.top_products.val.length = k ∧ Under x.wires.val.length x.top_products.val
    refine spec_bind (index_loop _ (fun k y => ∃ x : adder.Adder, y = (x.plan, x.role, x.words, x.seed_a, x.seed_b, x.stream_a, x.stream_b, x.wires, x.index_a, x.index_b, 
      x.r, x.a, x.mono, x.pre, x.g, x.p, x.products, x.pending, x.opened, x.carry_mask, x.top_products, 
      x.eta, x.top_open, x.out, x.inbox, x.at, x.rel, x.malformed) ∧ I k x)
      (fun y => ∃ x : adder.Adder, y = (x.plan, x.role, x.words, x.seed_a, x.seed_b, x.stream_a, x.stream_b, x.wires, x.index_a, x.index_b, 
      x.r, x.a, x.mono, x.pre, x.g, x.p, x.products, x.pending, x.opened, x.carry_mask, x.top_products, 
      x.eta, x.top_open, x.out, x.inbox, x.at, x.rel, x.malformed) ∧ I (PD.top (planData w)) x) _ _ _ (by simp; omega)
      ⟨{ a with top_products := z }, rfl,
        ⟨⟨hf.1.words, hf.1.streams, hf.1.wires, hf.1.products, hf.1.out, hf.1.inbox⟩, hf.2⟩, .refl _, congrArg List.length ez,
        fun y hy => List.mem_singleton.1 (ez ▸ hy : y ∈ [0#usize]) ▸ hf.1.wires.1⟩ ?_ ?_) ?_
    · rintro i it it' _ hi e' ⟨x, rfl, hx, cx, lx, ux⟩
      have ep : x.pre = a.pre := cx.pre
      simp only [adder.Adder.deal_products_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
      step with vec_at x.pre i (by rw [ep, show a.pre.val.length = _ from bb.pre.1]; omega) as ⟨q, hq⟩
      refine spec_bind (product_spec hw x hx (by omega) q a.carry_mask ((bb.pre.2 q (show q ∈ a.pre.val from ep ▸ hq)).trans_le cx.2)
        (cm.trans_le cx.2)) ?_
      rintro ⟨m, y⟩ ⟨p1, p2, p3, -⟩
      have et : y.top_products = x.top_products := congrArg Still.tops p3.1
      simp only [Std.uncurry_apply_pair]
      step with push_to y.top_products m (by rw [et]; omega) as ⟨r, er⟩
      refine ⟨_, rfl, { y with top_products := r }, rfl, Fit.mono ⟨⟨p2.1.words, p2.1.streams, p2.1.wires, p2.1.products, p2.1.out,
        p2.1.inbox⟩, p2.2⟩ (by omega), ⟨?_, cx.2.trans p3.2⟩, by simp [er, et, lx], er ▸ (et ▸ ux.mono p3.2).concat p1⟩
      have h1 := cx.1; have h2 := p3.1
      simp only [still, Still.mk.injEq] at h1 h2 ⊢
      simp [h1, h2]
    · rintro it it' _ e' ⟨x, rfl, hx⟩
      simp only [adder.Adder.deal_products_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, x, rfl, tp ▸ hx⟩
    rintro _ ⟨x, rfl, hx, cx, lx, ux⟩
    obtain ⟨q1, q2, q3⟩ := cx.at (w := w) ⟨hb.plan, hb.ia, hb.ib, hb.r, hb.top_open⟩ ⟨bb.a, bb.pre, bb.lens, bb.lins⟩ hp
    exact (spec_ok _).2 ⟨⟨q1, by rw [budget, if_pos c]; exact hx.mono (by omega), he, hE, q2, cx.1 ▸ lo, q3,
      fun _ => ⟨by rw [cx.1]; exact cm.trans_le cx.2, lx, ux⟩⟩, cx.same⟩
  rename_i c
  have c : e.val ≠ PD.E (planData w) := fun k => c (UScalar.eq_of_val_eq (k.trans eE.symm))
  rw [budget, if_neg c] at hf bud
  rw [if_neg c] at hp
  generalize hD : planData w = D0 at *
  obtain ⟨D, rfl⟩ : ∃ D : PD, D = D0 := ⟨D0, rfl⟩
  have o4 := g.off_le e.val D.nn le_rfl
  step with pending_masks_spec a hp (by omega) as ⟨ms, lm, um⟩
  step with node_exchanges_spec rd g as ⟨ex, eex⟩
  unfold adder.Adder.deal_products_loop1
  refine index_loop _ (fun k (x : adder.Adder × Usize) => x.2.val = D.off e.val k ∧
    Fit x.1 (111 + 456 * D.upTo (e.val - 1) + 144 * D.cnt e.val D.nn + 84 * D.cnt e.val k) ∧ Core a x.1) _ _ _ _ (by simp)
    ⟨rfl, hf, .refl a⟩ ?_ ?_
  · rintro k it it' ⟨x, t⟩ hk e' ⟨et, hx, cx⟩
    have hk : k.val < D.nn := by simpa [rd.nn] using hk
    have c5 := D.cnt_mono e.val hk.le
    have o5 := D.off_mono e.val (show k.val + 1 ≤ _ from hk)
    dsimp only at et hx cx
    simp only [adder.Adder.deal_products_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    step with ex_at g eex k hk as ⟨i, ei⟩
    rw [D.off_succ, ← ei] at o5 ⊢
    rw [D.cnt_succ, ← ei]
    split
    · rename_i d
      subst d
      rw [if_pos rfl] at o5
      refine spec_bind (deal_node_spec hw x hx (by omega) (cx.plan.symm ▸ rd) g k hk ms.deref t (by simp; omega)
        (by simpa using um.mono cx.2)) ?_
      rintro ⟨j, y⟩ ⟨p1, p2, p3⟩
      simp only [Std.uncurry_apply_pair]
      step as ⟨t', et'⟩
      exact ⟨_, rfl, by simp; omega, by simpa [mul_add, ← add_assoc] using p2, cx.trans p3⟩
    · rename_i d
      have d : i.val ≠ e.val := fun k => d (UScalar.eq_of_val_eq k)
      exact (spec_ok _).2 ⟨_, rfl, by simpa [d] using et, by simpa [d] using hx, cx⟩
  · rintro it it' ⟨x, t⟩ e' ⟨-, hx, cx⟩
    have nn : a.plan.nodes.len.val = D.nn := by simpa using rd.nn
    rw [nn] at hx
    obtain ⟨q1, q2, q3⟩ := cx.at hb bb hp
    simp only [adder.Adder.deal_products_loop1.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ⟨q1, by rw [hD, budget, if_neg c]; exact hx.mono (by omega), ?_⟩, cx.same⟩
    rw [hD]
    exact ⟨he, hE, q2, cx.1 ▸ lo, by rw [if_neg c]; exact q3, fun k => absurd k c⟩

end Refine.Stateless.Total
