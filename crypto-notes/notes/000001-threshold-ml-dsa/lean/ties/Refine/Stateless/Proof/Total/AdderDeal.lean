import Refine.Stateless.Proof.Total.AdderNodes
/-! # Round 0 of the adder -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (vec_read slice_read vec_write set_at zeros clone32 clone64)

variable {D : PD}

theorem normal_form_spec (w : Usize) (b : Bool) (hw : w.val ≤ 3) : adder.normal_form w b ⦃ _ => True ⦄ := by
  have := usize_big
  unfold adder.normal_form adder.normal_form_loop0
  refine spec_bind (pow_spec w (by omega)) fun s ⟨es, s1⟩ => ?_
  have s8 : s.val ≤ 8 := es ▸ pow_le hw
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro r it it' t hr e _
    simp only [adder.normal_form_loop0.body, e, bind_tc_ok]
    unfold adder.normal_form_loop0_loop0 adder.normal_form_loop0_loop1
    refine spec_bind (index_loop _ (fun _ _ => True) (fun _ => True) _ _ _ (by simp) trivial ?_ ?_) fun t1 _ => ?_
    · intro x jt jt' u hx e' _
      simp only [adder.normal_form_loop0_loop0.body, e', bind_tc_ok]
      step as ⟨i, ei⟩
      refine spec_bind (Pₘ := fun _ => True) ?_ fun y _ => ?_
      · unfold adder.digit_test
        split
        · step as ⟨_⟩
          split <;> simp
        · split <;> simp
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨u'⟩
      simp
    · intro jt jt' u e' _
      simp [adder.normal_form_loop0_loop0.body, e']
    refine spec_bind (index_loop _ (fun _ _ => True) (fun _ => True) _ _ _ (by simp) trivial ?_ ?_) fun t2 _ => by simp
    · intro i jt jt' u hi e' _
      simp only [adder.normal_form_loop0_loop1.body, e', bind_tc_ok]
      unfold adder.normal_form_loop0_loop1_loop0
      refine spec_bind (index_loop _ (fun _ _ => True) (fun _ => True) _ _ _ (by simp) trivial ?_ ?_) fun t2 _ => by simp
      · intro x kt kt' v hx e'' _
        simp only [adder.normal_form_loop0_loop1_loop0.body, e'', bind_tc_ok]
        step with shr_spec x i (by omega) as ⟨_⟩
        step as ⟨_⟩
        split
        · step as ⟨i3, e3⟩
          step with pow_spec i (by omega) as ⟨i4, e4⟩
          step as ⟨i5, e5⟩
          have : i5.val < 2 ^ 3 := by
            rw [e5, UScalar.val_xor, e4]
            exact Nat.xor_lt_two_pow (by omega) (Nat.pow_lt_pow_right (by norm_num) (by omega))
          step as ⟨i6, e6⟩
          step as ⟨_⟩
          step as ⟨i8, e8⟩
          step as ⟨i9, e9⟩
          step as ⟨_⟩
          step as ⟨_⟩
          step as ⟨_⟩
          simp
        · simp
      · intro kt kt' v e'' _
        simp [adder.normal_form_loop0_loop1_loop0.body, e'']
    · intro jt jt' u e' _
      simp [adder.normal_form_loop0_loop1.body, e']
  · intro it it' t e _
    simp [adder.normal_form_loop0.body, e]

theorem digit_value_spec (a : adder.Adder) {m R : ℕ} (d place width : Usize) (b : Bool) (hw : width.val ≤ 3)
    (hd : d.val < a.mono.val.length) (lm : (a.mono.val[d.val]!).val.length = 2 ^ width.val) (hm : Under m (a.mono.val[d.val]!).val)
    (hr : a.role ≠ .Dealer → Planes a.r.val R a.words.val) (hp : place.val + width.val ≤ R) (hR : R ≤ 20) :
    adder.Adder.digit_value a d place width b ⦃ x => LinOk a.role a.words.val m 7 x ⦄ := by
  have := usize_big
  unfold adder.Adder.digit_value adder.Adder.digit_value_loop0
  refine spec_bind (pow_spec width (by omega)) fun s ⟨es, s1⟩ => ?_
  have s8 : s.val ≤ 8 := es ▸ pow_le hw
  step as ⟨i, ei⟩
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec Usize) => v.val.length + 1 = k ∧ Under m v.val)
    (fun p : adder.Adder × alloc.vec.Vec Usize => p.1 = a ∧ p.2.val.length + 1 = s.val ∧ Under m p.2.val) _ _ _ s1
    ⟨by simp [alloc.vec.Vec.with_capacity], by simpa [alloc.vec.Vec.with_capacity] using Under.nil⟩ ?_ ?_) ?_
  · rintro k it it' v hk e ⟨lv, hv⟩
    simp only [adder.Adder.digit_value_loop0.body, e, bind_tc_ok]
    step with vec_read a.mono d hd as ⟨u, eu⟩
    step with vec_at u k (by rw [eu, lm]; omega) as ⟨x, hx⟩
    step with push_to v x (by omega) as ⟨v', ev⟩
    exact ⟨_, rfl, by simp [ev, lv], ev ▸ hv.concat (hm x (eu ▸ hx))⟩
  · rintro it it' v e hv
    simp only [adder.Adder.digit_value_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hv⟩
  rintro ⟨a1, ws⟩ ⟨e1, lw, hws⟩
  obtain rfl : a1 = a := e1
  dsimp only at lw hws
  simp only [Std.uncurry_apply_pair, role_eq, bind_tc_ok, clone_w]
  split
  · rename_i c
    exact (spec_ok _).2 ⟨by dsimp only; omega, by simp, hws, fun k => absurd (of_decide_eq_true c) k⟩
  rename_i c
  obtain ⟨lr, hr⟩ := hr fun k => c (decide_eq_true k)
  refine spec_bind (normal_form_spec width b hw) fun tb _ => ?_
  step with zeros _ clone64 as ⟨o, eo⟩
  step with alloc.vec.from_elem_spec _ o s (clone_words o) as ⟨P, eP, lP⟩
  let I (v : alloc.vec.Vec Words) : Prop := v.val.length = s.val ∧ All a1.words.val v.val
  unfold adder.Adder.digit_value_loop1
  refine spec_bind (index_loop _ (fun _ v => I v) I _ _ _ (by simp)
    ⟨by simp [eP], fun v hv => by rw [eP] at hv; simp [List.eq_of_mem_replicate hv, eo]⟩ ?_ ?_) ?_
  · intro w it it' v hw' e hv
    simp only [adder.Adder.digit_value_loop1.body, e, bind_tc_ok]
    unfold adder.Adder.digit_value_loop1_loop0
    refine spec_bind (index_loop _ (fun _ v => I v) I _ _ _ (by simp) hv ?_ ?_) fun v' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
    · intro rho jt jt' u hrho e' hu
      simp only [adder.Adder.digit_value_loop1_loop0.body, e', bind_tc_ok, lift]
      unfold adder.Adder.digit_value_loop1_loop0_loop0 adder.Adder.digit_value_loop1_loop0_loop1
      refine spec_bind (index_loop _ (fun _ _ => True) (fun _ => True) _ _ _ (by simp) trivial ?_ ?_) fun eq _ => ?_
      · intro j kt kt' z hj e'' _
        simp only [adder.Adder.digit_value_loop1_loop0_loop0.body, e'', bind_tc_ok]
        step as ⟨i1, e1⟩
        step with vec_read a1.r i1 (by omega) as ⟨y, ey⟩
        step with vec_read y w (by rw [ey, hr _ (by omega)]; exact hw') as ⟨_⟩
        step with shr_spec rho j (by omega) as ⟨_⟩
        step as ⟨_⟩
        split <;> simp [lift]
      · intro kt kt' z e'' _
        simp [adder.Adder.digit_value_loop1_loop0_loop0.body, e'']
      refine spec_bind (index_loop _ (fun _ v => I v) I _ _ _ (by simp) hu ?_ ?_) fun v' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
      · rintro j kt kt' z hj e'' ⟨lz, hz⟩
        simp only [adder.Adder.digit_value_loop1_loop0_loop1.body, e'', bind_tc_ok]
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨_⟩
        split
        · step with vec_write z j (by omega) as ⟨y, back, ey, hb⟩
          have ly : y.val.length = a1.words.val := hz y (by rw [ey, getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
          step with vec_write y w (by omega) as ⟨_, back1, _, hb1⟩
          step as ⟨_⟩
          exact ⟨_, rfl, by simp [hb, lz], hb _ ▸ hz.set (by simp [hb1, ly]) _⟩
        · exact (spec_ok _).2 ⟨_, rfl, lz, hz⟩
      · intro kt kt' z e'' hz
        simp only [adder.Adder.digit_value_loop1_loop0_loop1.body, e'', bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hz⟩
    · intro jt jt' u e' hu
      simp only [adder.Adder.digit_value_loop1_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hu⟩
  · intro it it' v e hv
    simp only [adder.Adder.digit_value_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
  rintro cs ⟨lc, hc⟩
  step with vec_at cs 0#usize (by simp; omega) as ⟨k, hk⟩
  step as ⟨i1, e1⟩
  unfold adder.Adder.digit_value_loop2
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec Words) => v.val.length + 1 = k ∧ All a1.words.val v.val)
    (fun v => v.val.length + 1 = s.val ∧ All a1.words.val v.val) _ _ _ s1
    ⟨by simp [alloc.vec.Vec.with_capacity], by simpa [alloc.vec.Vec.with_capacity] using All.nil⟩ ?_ ?_) ?_
  · rintro j it it' v hj e ⟨lv, hv⟩
    simp only [adder.Adder.digit_value_loop2.body, e, bind_tc_ok, clone_w]
    step with vec_at cs j (by omega) as ⟨x, hx⟩
    step with push_to v x (by omega) as ⟨v', ev⟩
    exact ⟨_, rfl, by simp [ev, lv], ev ▸ hv.concat (hc x hx)⟩
  · rintro it it' v e hv
    simp only [adder.Adder.digit_value_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
  rintro v ⟨lv, hv⟩
  exact (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega, hws, fun _ => ⟨by dsimp only; omega, hv, hc k hk⟩⟩

theorem bang_concat {T : Type} [Inhabited T] (l : List T) (x : T) (i : ℕ) (h : i ≤ l.length) :
    (l ++ [x])[i]! = if i = l.length then x else l[i]! := by
  split
  · subst i; simp
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show i < l.length by omega)]

/-- The monomials of each digit. -/
def Monos (D : PD) (m k : ℕ) (l : List (alloc.vec.Vec Usize)) : Prop :=
  l.length = k ∧ ∀ d < k, (l[d]!).val.length = 2 ^ D.digit d ∧ Under m (l[d]!).val
theorem digit_values_spec (a : adder.Adder) (h : PlanIs a.plan D) (g : D.Good) {m : ℕ} (hm : Monos D m D.nd a.mono.val)
    (hr : a.role ≠ .Dealer → Planes a.r.val (D.low + D.top) a.words.val) (eg : a.g.val = []) (ep : a.p.val = []) :
    adder.Adder.digit_values a ⦃ a' => ∃ u v, a' = { a with g := u, p := v } ∧ u.val.length = D.nd + D.nn ∧
      v.val.length = D.nd + D.nn ∧ ∀ c < D.nd, LinOk a.role a.words.val m 7 u.val[c]! ∧ LinOk a.role a.words.val m 7 v.val[c]! ⦄ := by
  have := g.sizes
  unfold adder.Adder.digit_values adder.Adder.digit_values_loop0 adder.Adder.digit_values_loop1
  step with places_spec h g as ⟨pl, lp, hp⟩
  let I (k j : ℕ) (x : alloc.vec.Vec adder.Lin × alloc.vec.Vec adder.Lin) : Prop := x.1.val.length = k ∧ x.2.val.length = k ∧
    ∀ c < j, LinOk a.role a.words.val m 7 x.1.val[c]! ∧ LinOk a.role a.words.val m 7 x.2.val[c]!
  refine spec_bind (index_loop _ (fun k x => I k k x) (I D.nd D.nd) _ _ _ (by simp) ⟨by simp [eg], by simp [ep], by simp⟩ ?_ ?_) ?_
  · rintro d it it' ⟨u, v⟩ hd e ⟨lu, lv, hc⟩
    have hd : d.val < D.nd := by simpa [h.nd] using hd
    have dg := g.digits _ hd
    dsimp only at lu lv hc
    simp only [adder.Adder.digit_values_loop0.body, e, bind_tc_ok]
    step with vec_read a.plan.digits d (by rw [h.nd]; exact hd) as ⟨w, ew⟩
    have ew : w.val = D.digit d.val := ew ▸ h.digit _
    step with vec_read pl d (by omega) as ⟨q, eq⟩
    refine spec_bind (digit_value_spec { a with g := u, p := v } d q w false (by omega) (hm.1 ▸ hd) (ew ▸ (hm.2 _ hd).1)
      (hm.2 _ hd).2 hr (by rw [eq, hp _ hd]; omega) (by omega)) fun x hx => ?_
    step with vec_read pl d (by omega) as ⟨q', eq'⟩
    refine spec_bind (digit_value_spec { a with g := u, p := v } d q' w true (by omega) (hm.1 ▸ hd) (ew ▸ (hm.2 _ hd).1)
      (hm.2 _ hd).2 hr (by rw [eq', hp _ hd]; omega) (by omega)) fun y hy => ?_
    step with push_to u x (by omega) as ⟨u', eu⟩
    step with push_to v y (by omega) as ⟨v', ev⟩
    refine ⟨_, rfl, by simp [eu, lu], by simp [ev, lv], fun c hc' => ?_⟩
    dsimp only
    rw [eu, ev, bang_concat _ _ _ (by omega), bang_concat _ _ _ (by omega), lu, lv]
    split
    exacts [⟨hx, hy⟩, hc c (by omega)]
  · rintro it it' ⟨u, v⟩ e hc
    simp only [adder.Adder.digit_values_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h.nd] using hc⟩
  rintro ⟨u, v⟩ hc
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun k x => I (D.nd + k) D.nd x) (I (D.nd + D.nn) D.nd) _ _ _ (by simp) hc ?_ ?_) ?_
  · rintro k it it' ⟨u, v⟩ hk e ⟨lu, lv, hc⟩
    have hk : k.val < D.nn := by simpa [h.nn] using hk
    dsimp only at lu lv hc
    simp only [adder.Adder.digit_values_loop1.body, e, bind_tc_ok]
    step with push_to u _ (by omega) as ⟨u', eu⟩
    step with push_to v _ (by omega) as ⟨v', ev⟩
    refine ⟨_, rfl, by simp [eu, lu]; omega, by simp [ev, lv]; omega, fun c hc' => ?_⟩
    dsimp only
    rw [eu, ev, bang_concat _ _ _ (by omega), bang_concat _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]
    exact hc c hc'
  · rintro it it' ⟨u, v⟩ e hc
    simp only [adder.Adder.digit_values_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h.nn] using hc⟩
  rintro ⟨u, v⟩ hc
  exact (spec_ok _).2 ⟨u, v, rfl, hc⟩

/-- Round 0 changes the bits of a, the monomials and the prefixes beside what dealing changes. -/
def Grown (a b : adder.Adder) : Prop := Core { a with a := b.a, mono := b.mono, pre := b.pre } b
theorem Grown.step {a b c d : adder.Adder} (h : Grown a b) (h' : Core b c)
    (e : d = { c with a := d.a, mono := d.mono, pre := d.pre }) : Grown a d := by
  have h1 := h.1; have h2 := h'.1
  rw [e]
  refine ⟨?_, h.2.trans h'.2⟩
  simp only [still, Still.mk.injEq] at h1 h2 ⊢
  simp [h1, h2]
theorem Grown.same {a b : adder.Adder} (h : Grown a b) : Same a b := Core.same (a := { a with a := b.a, mono := b.mono, pre := b.pre }) h
theorem Fit.grown {c : adder.Adder} {n : ℕ} (h : Fit c n) (x y z) : Fit { c with a := x, mono := y, pre := z } n :=
  ⟨⟨h.1.words, h.1.streams, h.1.wires, h.1.products, h.1.out, h.1.inbox⟩, h.2⟩
/-- An index plane plus a half of a wire, where the role holds that half. -/
theorem index_half (a : adder.Adder) {n R : ℕ} (h : Loose a n) (v : alloc.vec.Vec Words) (i x k : Usize) (hk : k.val < 2)
    (c : Has a.role k.val) (hv : Planes v.val R a.words.val) (hi : i.val < R) (hx : x.val < a.wires.val.length) {β : Type}
    (f : Words → Result β) {post : β → Prop} (hf : ∀ v : Words, v.val.length = a.words.val → f v ⦃ post ⦄) :
    (do let u ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Words) v i
        let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire) a.wires x
        let y ← Array.index_usize w.half k
        let z ← adder.xor u.deref y.deref
        f z) ⦃ post ⦄ := by
  step with vec_read v i (hv.1 ▸ hi) as ⟨u, eu⟩
  refine wire_half a h x k hx hk c _ fun y ly => ?_
  exact spec_bind (xor_w u y (eu ▸ hv.2 _ hi) ly) hf
theorem halves_of {ρ W} {x y : Words} (hx : Has ρ 0 → x.val.length = W) (hy : Has ρ 1 → y.val.length = W) :
    Halves ρ W (Array.make 2#usize [x, y]) := by
  intro k hk; interval_cases k
  exacts [by simpa using hx, by simpa using hy]

theorem carries_spec (hw : Words64) (a : adder.Adder) {R : ℕ} (h : Fit a 1) (W : Usize) (hW : W.val = R) (hR : R ≤ 20)
    (ha : Has a.role 0 → Planes a.index_a.val R a.words.val) (hb : Has a.role 1 → Planes a.index_b.val R a.words.val)
    (e0 : a.a.val = []) : adder.Adder.deal_round_loop0 ⟨0#usize, W⟩ a W 0#usize ⦃ b => Fit b 59 ∧ Grown a b ∧
      b.mono = a.mono ∧ b.a.val.length = R ∧ Under b.wires.val.length b.a.val ⦄ := by
  have := usize_big
  unfold adder.Adder.deal_round_loop0
  refine index_loop _ (fun i (x : adder.Adder × Usize) => Fit x.1 (min (1 + 3 * i) 59) ∧ Grown a x.1 ∧ x.1.mono = a.mono ∧
    x.1.a.val.length = i ∧ Under x.1.wires.val.length x.1.a.val ∧ x.2.val < x.1.wires.val.length) _ _ _ _ (by simp)
    ⟨h, Core.refl a, rfl, by simp [e0], e0 ▸ Under.nil, h.1.wires.1⟩ ?_ ?_
  · rintro i it it' ⟨x, c⟩ hi e ⟨hx, gx, em, la, ua, hc⟩
    dsimp only at hx gx em la ua hc
    have r1 : x.role = a.role := gx.same.2.1
    have r2 : x.words = a.words := gx.same.2.2
    have ia : Has x.role 0 → Planes x.index_a.val R x.words.val := by
      rw [r1, r2, show x.index_a = a.index_a from congrArg Still.index_a gx.1]; exact ha
    have ib : Has x.role 1 → Planes x.index_b.val R x.words.val := by
      rw [r1, r2, show x.index_b = a.index_b from congrArg Still.index_b gx.1]; exact hb
    simp only [adder.Adder.deal_round_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, holds_eq, empty_eq, clone_w]
    refine spec_bind (Pₘ := fun p : adder.Adder × Words => p.1 = x ∧ (Has x.role 0 → p.2.val.length = x.words.val)) ?_ ?_
    · split
      · rename_i d
        exact index_half x hx.1 _ i c 0#usize (by simp) (of_decide_eq_true d) (ia (of_decide_eq_true d)) (by omega) hc _
          fun v lv => (spec_ok _).2 ⟨rfl, fun _ => lv⟩
      · rename_i d; exact (spec_ok _).2 ⟨rfl, fun k => absurd (decide_eq_true k) d⟩
    rintro ⟨x1, h0⟩ ⟨e1, l0⟩
    obtain rfl : x1 = x := e1
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun p : adder.Adder × Words => p.1 = x1 ∧ (Has x1.role 1 → p.2.val.length = x1.words.val)) ?_ ?_
    · split
      · rename_i d
        exact index_half x1 hx.1 _ i c 1#usize (by simp) (of_decide_eq_true d) (ib (of_decide_eq_true d)) (by omega) hc _
          fun v lv => (spec_ok _).2 ⟨rfl, fun _ => lv⟩
      · rename_i d; exact (spec_ok _).2 ⟨rfl, fun k => absurd (decide_eq_true k) d⟩
    rintro ⟨x2, h1⟩ ⟨e2, l1⟩
    obtain rfl : x2 = x1 := e2
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (push_wire_spec x2 h0 h1 hx.1 (by omega) l0 l1) ?_
    rintro ⟨m, y⟩ ⟨p1, p2, p3, p4⟩
    obtain ⟨ws, rfl⟩ : ∃ ws, y = { x2 with wires := ws } := ⟨_, p4⟩
    dsimp only at p1 p3
    simp only [Std.uncurry_apply_pair]
    step with push_to x2.a m (by omega) as ⟨v, ev⟩
    have uv : Under ws.val.length v.val := ev ▸ (ua.mono (by omega)).concat p1
    have fy : Fit { x2 with wires := ws, a := v } (min (1 + 3 * i.val) 59 + 1) :=
      Fit.grown (c := { x2 with wires := ws }) ⟨p2, hx.2.mono fun _ _ _ _ => by omega⟩ v _ _
    have gy : Grown a { x2 with wires := ws, a := v } := gx.step (c := { x2 with wires := ws }) ⟨rfl, by dsimp only; omega⟩ rfl
    have hc' : c.val < ws.val.length := by omega
    step as ⟨j, ej⟩
    split
    · rename_i d
      have d : j.val < W.val := d
      have one : ∀ (k : Usize) (_ : k.val < 2) (u : alloc.vec.Vec Words) (_ : Has x2.role k.val → Planes u.val R x2.words.val),
          (if decide (Has x2.role k.val) = true then do
            let u ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Words) u i
            let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire) ws c
            let y ← Array.index_usize w.half k
            adder.xor u.deref y.deref
          else ok (alloc.vec.Vec.new U64)) ⦃ z => Has x2.role k.val → z.val.length = x2.words.val ⦄ := by
        intro k hk u hu
        split
        · rename_i d
          have d := of_decide_eq_true d
          step with vec_read u i ((hu d).1 ▸ (by omega)) as ⟨p, ep⟩
          exact wire_half _ fy.1 c k hc' hk d _ fun y ly =>
            spec_mono (xor_w p y (ep ▸ (hu d).2 _ (by omega)) ly) fun _ l _ => l
        · rename_i d; exact (spec_ok _).2 fun k => absurd (decide_eq_true k) d
      have two : ∀ (k : Usize) (_ : k.val < 2), (if decide (Has x2.role k.val) = true then do
            let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire) ws c
            let y ← Array.index_usize w.half k
            ok y
          else ok (alloc.vec.Vec.new U64)) ⦃ z => Has x2.role k.val → z.val.length = x2.words.val ⦄ := by
        intro k hk
        split
        · rename_i d
          exact wire_half _ fy.1 c k hc' hk (of_decide_eq_true d) _ fun v lv => (spec_ok _).2 fun _ => lv
        · rename_i d; exact (spec_ok _).2 fun k => absurd (decide_eq_true k) d
      refine spec_bind (one 0#usize (by simp) _ ia) fun y0 b0 => spec_bind (two 1#usize (by simp)) fun y1 b1 =>
        spec_bind (two 0#usize (by simp)) fun z0 c0 => spec_bind (one 1#usize (by simp) _ ib) fun z1 c1 =>
        spec_bind (halves_spec _ fy.1 c 0#usize hc' fy.1.wires.1) fun lin hl => ?_
      refine spec_bind (deal_spec hw _ fy (by omega) _ _ lin (halves_of b0 b1) (halves_of c0 c1) hl) ?_
      rintro ⟨c', z⟩ ⟨q1, q2, q3, -⟩
      have ea : z.a = v := Core.a q3
      exact (spec_ok _).2 ⟨_, rfl, q2.mono (by omega), gy.step q3 rfl, (congrArg Still.mono q3.1).trans em, by simp [ea, ev, la],
        ea ▸ uv.mono q3.2, q1⟩
    · exact (spec_ok _).2 ⟨_, rfl, fy.mono (by omega), gy, em, by simp [ev, la], uv, hc'⟩
  · rintro it it' ⟨x, c⟩ e ⟨hx, gx, em, la, ua, -⟩
    simp only [adder.Adder.deal_round_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.mono (by omega), gx, em, la.trans hW, ua⟩

theorem low_bit : ∀ k ≤ 3, ∀ s < 2 ^ k, 1 ≤ s → let low := s &&& (2 ^ 64 - s) % 2 ^ 64
    if s = low then (List.range 64).findIdx s.testBit < k else low < 2 ^ k ∧ s ^^^ low < 2 ^ k ∧
      (List.range s).countP (fun s => decide (s ≠ s &&& (2 ^ 64 - s) % 2 ^ 64)) < 4 := by decide
theorem monomials_spec (hw : Words64) (a : adder.Adder) {n R P k : ℕ} (h : Fit a n) (hn : n < 2 ^ 10) (pl : alloc.vec.Vec Usize)
    (d size : Usize) (hd : d.val < pl.val.length) (hP : (pl.val[d.val]!).val = P) (hk : k ≤ 3) (hs : size.val = 2 ^ k)
    (hR : P + k ≤ R) (hR' : R ≤ 20) (la : a.a.val.length = R) (ua : Under a.wires.val.length a.a.val) (m : alloc.vec.Vec Usize)
    (lm : m.val.length = 2 ^ k) (um : Under a.wires.val.length m.val) :
    adder.Adder.deal_round_loop1_loop0 ⟨1#usize, size⟩ a pl d m ⦃ b u => Fit b (n + 8) ∧ Core a b ∧ u.val.length = 2 ^ k ∧
      Under b.wires.val.length u.val ⦄ := by
  have := usize_big
  have nb : UScalarTy.Usize.numBits = 64 := hw
  let C (s : ℕ) := (List.range s).countP fun s => decide (s ≠ s &&& (2 ^ 64 - s) % 2 ^ 64)
  unfold adder.Adder.deal_round_loop1_loop0
  refine index_loop _ (fun s (x : adder.Adder × alloc.vec.Vec Usize) => 1 ≤ s ∧ C s ≤ 4 ∧ Fit x.1 (n + 2 * C s) ∧ Core a x.1 ∧
    x.2.val.length = 2 ^ k ∧ Under x.1.wires.val.length x.2.val) _ _ _ _ (by rw [hs]; exact Nat.one_le_two_pow)
    ⟨le_rfl, by decide, h, .refl a, lm, um⟩ ?_ ?_
  · rintro s it it' ⟨x, u⟩ hs' e ⟨s1, c4, hx, cx, lu, uu⟩
    dsimp only at hx cx lu uu
    have lb := low_bit k hk s.val (hs ▸ hs') s1
    simp only [adder.Adder.deal_round_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, ei⟩
    step as ⟨low, el⟩
    have el : low.val = s.val &&& (2 ^ 64 - s.val) % 2 ^ 64 := by rw [el, UScalar.val_and, ei, nb]
    simp only [← el] at lb
    have cs : C (s.val + 1) = C s.val + if s.val = low.val then 0 else 1 := by
      simp only [C, List.range_succ, List.countP_append, List.countP_singleton, ← el]
      by_cases c : s.val = low.val
      · rw [if_pos c, if_neg (by simpa using c)]
      · rw [if_neg c, if_pos (by simpa using c)]
    split
    · rename_i c
      subst c
      rw [if_pos rfl] at lb cs
      step with vec_read pl d hd as ⟨p, ep⟩
      step as ⟨i2, e2⟩
      have e2 : i2.val = s.val := by rw [e2]; simp
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      have e4 : i4.val < k := by rw [e4]; simp; rw [e3, e2]; exact lb
      step as ⟨i5, e5⟩
      rw [ep, hP] at e5
      step with vec_at x.a i5 (by rw [cx.a]; omega) as ⟨y, hy⟩
      step with vec_write u s (by omega) as ⟨_, back, _, hb⟩
      exact ⟨_, rfl, by omega, by omega, hx.mono (by omega), cx, by simp [hb, lu],
        hb _ ▸ uu.set ((ua y (cx.a ▸ hy)).trans_le cx.2) _⟩
    · rename_i c
      have c : s.val ≠ low.val := fun k => c (UScalar.eq_of_val_eq k)
      rw [if_neg c] at lb cs
      step with vec_at u low (by omega) as ⟨y, hy⟩
      step as ⟨i2, e2⟩
      step with vec_at u i2 (by rw [e2, UScalar.val_xor]; omega) as ⟨z, hz⟩
      refine spec_bind (product_spec hw x hx (by omega) y z (uu y hy) (uu z hz)) ?_
      rintro ⟨w, x'⟩ ⟨p1, p2, p3, -⟩
      simp only [Std.uncurry_apply_pair]
      step with vec_write u s (by omega) as ⟨_, back, _, hb⟩
      have : C s.val < 4 := lb.2.2
      exact ⟨_, rfl, by omega, by omega, p2.mono (by omega), cx.trans p3, by simp [hb, lu], hb _ ▸ (uu.mono p3.2).set p1 _⟩
  · rintro it it' ⟨x, u⟩ e ⟨-, c4, hx, cx, lu, uu⟩
    simp only [adder.Adder.deal_round_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.mono (by omega), cx, lu, uu⟩

theorem key_spec [nunatak_stateless.Ext] (K : Keyed) (a : adder.Adder) (v : Std.Array U8 64#usize) :
    adder.Adder.key a v ⦃ b => ∃ s t, Live s ∧ Live t ∧ b = { a with stream_a := s, stream_b := t } ⦄ := by
  have lv : v.val.length = 64 := v.property
  unfold adder.Adder.key
  simp only [lift, bind_tc_ok]
  refine spec_bind (K _ _ _ (by simp) (by simp [lv])) fun s hs => spec_bind (K _ _ _ (by simp) (by simp [lv])) fun t ht => ?_
  exact (spec_ok _).2 ⟨s, t, hs, ht, rfl⟩
theorem Fit.keyed {a : adder.Adder} {n : ℕ} (h : Fit a n) {s t} (hs : Live s) (ht : Live t) :
    Fit { a with stream_a := s, stream_b := t } n := ⟨(h.1.streamA hs).streamB ht, h.2⟩

theorem deal_round_spec [nunatak_stateless.Ext] (hw : Words64) (K : Keyed) {a : adder.Adder} {w : ℕ} (h : At a w .fresh)
    (v : Std.Array U8 64#usize) : adder.Adder.deal_round a v ⦃ a' => At a' w (.heard 0) ∧ Same a a' ⦄ := by
  obtain ⟨hb, hf, e1, e2, e3, e4, e5⟩ := h
  have g := good w
  have rd := plan_words hb.plan
  have sz := g.sizes
  have := usize_big
  generalize hD : planData w = D at g rd sz
  unfold adder.Adder.deal_round adder.Plan.width
  refine spec_bind (key_spec K a v) ?_
  rintro _ ⟨s, t, hs, ht, rfl⟩
  have l1 : a.plan.low.val = PD.low D := rd.low
  have l2 : a.plan.top.val = PD.top D := rd.top
  step as ⟨W, eW⟩
  refine spec_bind (carries_spec hw _ (Fit.keyed hf hs ht) W (R := PD.low D + PD.top D) (by omega) (by omega) (hD ▸ hb.ia)
    (hD ▸ hb.ib) e1) ?_
  rintro b ⟨fb, gb, em, la, ua⟩
  have gb : Grown a b := gb
  have rb : PlanIs b.plan D := gb.same.1.symm ▸ rd
  step with places_spec rb g as ⟨pl, lp, hp⟩
  unfold adder.Adder.deal_round_loop1 adder.Adder.deal_round_loop2
  let I (k : ℕ) (x : adder.Adder) : Prop := Fit x (59 + 8 * k) ∧ Grown a x ∧ x.a.val.length = PD.low D + PD.top D ∧
    Under x.wires.val.length x.a.val ∧ Monos D x.wires.val.length k x.mono.val
  refine spec_bind (index_loop _ (fun k y => ∃ x : adder.Adder, y = (x.plan, x.role, x.words, x.seed_a, x.seed_b, x.stream_a, x.stream_b, x.wires, x.index_a, x.index_b, 
      x.r, x.a, x.mono, x.pre, x.g, x.p, x.products, x.pending, x.opened, x.carry_mask, x.top_products, 
      x.eta, x.top_open, x.out, x.inbox, x.at, x.rel, x.malformed) ∧ I k x)
    (fun y => ∃ x : adder.Adder, y = (x.plan, x.role, x.words, x.seed_a, x.seed_b, x.stream_a, x.stream_b, x.wires, x.index_a, x.index_b, 
      x.r, x.a, x.mono, x.g, x.p, x.products, x.pending, x.opened, x.carry_mask, x.top_products, x.eta, 
      x.top_open, x.out, x.inbox, x.at, x.rel, x.malformed) ∧ I (PD.nd D) x) _ _ _ (by simp)
    ⟨b, rfl, fb, gb, la, ua, by rw [em]; exact congrArg List.length e2, by simp⟩ ?_ ?_) ?_
  · rintro d it it' _ hd e ⟨x, rfl, hx, gx, lx, ux, mx⟩
    have hd : d.val < PD.nd D := by simpa [rb.nd] using hd
    have dg := g.digits _ hd
    have rx : PlanIs x.plan D := gx.same.1.symm ▸ rd
    simp only [adder.Adder.deal_round_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_read x.plan.digits d (by rw [rx.nd]; exact hd) as ⟨k, ek⟩
    have ek : k.val = PD.digit D d.val := ek ▸ rx.digit _
    step with pow_spec k (by omega) as ⟨sz, esz⟩
    step with zeros core.clone.CloneUsize (fun _ => rfl) as ⟨o, eo⟩
    refine spec_bind (monomials_spec hw x hx (by omega) pl d sz (by omega) (hp _ hd) (k := k.val) (by omega) esz (by omega)
      (by omega) lx ux o (by simp [eo, esz]) fun y hy => by
        rw [eo] at hy; rw [List.eq_of_mem_replicate hy]; exact hx.1.wires.1) ?_
    rintro ⟨y, u⟩ ⟨p1, p2, p3, p4⟩
    have em : y.mono = x.mono := congrArg Still.mono p2.1
    simp only [Std.uncurry_apply_pair]
    step with push_to y.mono u (by rw [em, mx.1]; omega) as ⟨q, eq⟩
    refine ⟨_, rfl, { y with mono := q }, rfl, (p1.grown _ _ _).mono (by omega), gx.step p2 rfl, p2.a ▸ lx,
      p2.a ▸ ux.mono p2.2, by simp [eq, em, mx.1], fun c hc => ?_⟩
    dsimp only
    rw [eq, em, bang_concat _ _ _ (by rw [mx.1]; omega), mx.1]
    split
    · subst c; exact ⟨ek ▸ p3, p4⟩
    · exact ⟨(mx.2 c (by omega)).1, (mx.2 c (by omega)).2.mono p2.2⟩
  · rintro it it' _ e ⟨x, rfl, hx⟩
    simp only [adder.Adder.deal_round_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, x, rfl, by simpa [rb.nd] using hx⟩
  rintro _ ⟨x, rfl, hx, gx, lx, ux, mx⟩
  have rx : PlanIs x.plan D := gx.same.1.symm ▸ rd
  have x1 := rx.low
  have x2 := rx.top
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok]
  step with vec_at x.a x.plan.low (by omega) as ⟨q, hq⟩
  let J (k : ℕ) (x : adder.Adder) : Prop := Fit x (103 + 2 * k) ∧ Grown a x ∧ x.a.val.length = PD.low D + PD.top D ∧
    Under x.wires.val.length x.a.val ∧ Monos D x.wires.val.length (PD.nd D) x.mono.val ∧ x.pre.val.length = k ∧
    Under x.wires.val.length x.pre.val
  refine spec_bind (index_loop _ (fun k y => 2 ≤ k ∧ ∃ x : adder.Adder, y = (x.plan, x.role, x.words, x.seed_a, x.seed_b, x.stream_a, x.stream_b, x.wires, x.index_a, x.index_b, 
      x.r, x.a, x.mono, x.pre, x.g, x.p, x.products, x.pending, x.opened, x.carry_mask, x.top_products, 
      x.eta, x.top_open, x.out, x.inbox, x.at, x.rel, x.malformed) ∧ J k x)
    (fun y => ∃ x : adder.Adder, y = (x.plan, x.role, x.words, x.seed_a, x.seed_b, x.stream_a, x.stream_b, x.wires, x.index_a, x.index_b, 
      x.r, x.a, x.mono, x.pre, x.g, x.p, x.products, x.pending, x.opened, x.carry_mask, x.top_products, 
      x.eta, x.top_open, x.out, x.inbox, x.at, x.rel, x.malformed) ∧ J (PD.top D) x) _ _ _ (by simp; omega)
    ⟨le_rfl, { x with pre := alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [0#usize, q])) }, rfl, (hx.grown _ _ _).mono (by simp; omega), gx.step (.refl x) rfl, lx, ux, mx, rfl, ?_⟩ ?_ ?_) ?_
  · dsimp only
    rw [two_val]
    intro y hy
    rcases List.mem_pair.1 hy with rfl | rfl
    exacts [hx.1.wires.1, ux _ hq]
  · rintro i it it' _ hi e ⟨i2, y, rfl, hy, gy, ly, uy, my, lq, uq⟩
    simp only [adder.Adder.deal_round_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step with vec_at y.a i5 (by omega) as ⟨u1, h1⟩
    step as ⟨i7, e7⟩
    step with vec_at y.pre i7 (by omega) as ⟨u2, h2⟩
    refine spec_bind (product_spec hw y hy (by omega) u1 u2 (uy _ h1) (uq _ h2)) ?_
    rintro ⟨m, z⟩ ⟨p1, p2, p3, -⟩
    have em : z.mono = y.mono := congrArg Still.mono p3.1
    simp only [Std.uncurry_apply_pair]
    step with push_to z.pre m (by rw [p3.pre]; omega) as ⟨r, er⟩
    exact ⟨_, rfl, by omega, { z with pre := r }, rfl, (p2.grown _ _ _).mono (by omega), gy.step p3 rfl, p3.a ▸ ly,
      p3.a ▸ uy.mono p3.2, ⟨em ▸ my.1, fun c hc => em ▸ ⟨(my.2 c hc).1, (my.2 c hc).2.mono p3.2⟩⟩, by simp [er, p3.pre, lq],
      er ▸ (p3.pre ▸ uq.mono p3.2).concat p1⟩
  · rintro it it' _ e ⟨-, y, rfl, hy⟩
    simp only [adder.Adder.deal_round_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, y, rfl, x2 ▸ hy⟩
  rintro _ ⟨y, rfl, hy, gy, ly, uy, my, lq, uq⟩
  have s := gy.1
  simp only [still, Still.mk.injEq] at s
  obtain ⟨s1, s2, s3, s4, s5, s6, -, -, -, s7, s8, -, s9, -, -, -, s10⟩ := s
  simp only [Std.uncurry_apply_pair]
  refine spec_mono (digit_values_spec y (s1 ▸ rd) g my (by rw [s2, s3, s6, ← hD]; exact hb.r) (s7 ▸ e3) (s8 ▸ e4)) ?_
  rintro _ ⟨u, u', rfl, lu, lu', hu⟩
  refine ⟨⟨⟨s1 ▸ hb.plan, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, s1, s2, s3⟩
  · simpa only [still, s2, s3, s4] using hb.ia
  · simpa only [still, s2, s3, s5] using hb.ib
  · simpa only [still, s2, s3, s6] using hb.r
  · simpa only [still, s3, s10] using hb.top_open
  · have : PD.E D ≠ 0 := by unfold PD.E; omega
    rw [hD, budget, if_neg this.symm, g.upTo.1]
    exact ⟨⟨hy.1.words, hy.1.streams, (hy.1.mono (by omega)).wires, (hy.1.mono (by omega)).products,
      hy.1.out.trans (by omega), hy.1.inbox⟩, hy.2.mono fun _ _ _ _ => by omega⟩
  · rw [hD]
    refine ⟨by omega, ⟨⟨ly, uy⟩, ⟨lq, uq⟩, ⟨lu, lu'⟩, fun c hc hd => ?_⟩, by simp only [still, s9]; simp [show a.opened.val = [] from e5],
      fun k => absurd k (by unfold PD.E; omega)⟩
    have c1 : c < PD.nd D := hd.resolve_right (by have := (g.kids (c - PD.nd D) (by omega)).2.2.1; omega)
    exact ⟨by rw [PD.cap, if_pos c1]; exact (hu c c1).1, fun _ => (hu c c1).2⟩

end Refine.Stateless.Total
