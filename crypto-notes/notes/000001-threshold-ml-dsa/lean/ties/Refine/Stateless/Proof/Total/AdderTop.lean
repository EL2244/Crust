import Refine.Stateless.Proof.Total.AdderExchange
/-! # Hearing the other evaluator, the top bits and the output -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (vec_read slice_read vec_write set_at zeros clone32 clone64)

variable {a : adder.Adder} {w : ℕ} {D : PD}

/-- Plane j of a message of planes. -/
theorem plane_at (x : Slice U64) (j W : Usize) {c : ℕ} (hj : j.val < c) (hc : c < 2 ^ 10) (hW : W.val ≤ 1536)
    (hx : x.val.length = c * W.val) {β : Type} (f : Slice U64 → Result β) {post : β → Prop}
    (hf : ∀ s : Slice U64, s.val.length = W.val → f s ⦃ post ⦄) :
    (do let i1 ← j * W
        let i2 ← j + 1#usize
        let i3 ← i2 * W
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U64) x { start := i1, «end» := i3 }
        f s) ⦃ post ⦄ := by
  have := usize_big
  have h1 : (j.val + 1) * W.val ≤ c * W.val := Nat.mul_le_mul_right _ hj
  have h2 : c * W.val ≤ 2 ^ 10 * 1536 := Nat.mul_le_mul hc.le hW
  have h3 : (j.val + 1) * W.val = j.val * W.val + W.val := Nat.succ_mul _ _
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [e2] at e3
  step as ⟨s, es, ls⟩
  exact hf s (by have : s.val.length = i3.val - i1.val := ls; omega)
/-- The relation on the other's message s at a pending opening. -/
theorem heard_rel {W m L k : ℕ} {ρ} (t : Table) (ht : Rels W (fun _ _ => k) t) (v : alloc.vec.Vec (adder.Lin × Usize × Words))
    (j h : Usize) (hj : j.val < v.val.length) (hh : h.val < 2) (s : Slice U64) (ls : s.val.length = W) (hρ : ρ ≠ .Dealer)
    (hv : LinOk ρ W m L v.val[j.val].1) (hk : k + (L + 1) ≤ 2 ^ 20) {β : Type} (f : Table → Result β) {post : β → Prop}
    (hf : ∀ t', Rels W (fun _ _ => k + (L + 1)) t' → f t' ⦃ post ⦄) :
    (do let linear ← (if h = 0#usize then adder.xor s v.val[j.val].1.constant.deref
          else alloc.slice.Slice.to_vec core.clone.CloneU64 s)
        let i4 ← adder.FIRST + h
        let (a1, back) ← Array.index_mut_usize t i4
        let (r1, back1) ← Array.index_mut_usize a1 1#usize
        let r2 ← adder.Rel.push r1 v.val[j.val].1.coefs linear
        f (back (back1 r2))) ⦃ post ⦄ := by
  have := first_val
  have := usize_big
  obtain ⟨-, l2, -, l4⟩ := hv
  obtain ⟨-, l5, l6⟩ := l4 hρ
  refine spec_bind (Pₘ := fun y : Words => y.val.length = W) ?_ fun y ly => ?_
  · split
    · exact spec_mono (xor_len _ _ (by simp [ls, l6])) fun _ e => e.trans ls
    · exact spec_mono (to_vec_w s) fun _ e => e ▸ ls
  step as ⟨i, ei⟩
  exact table_push (c := L + 1) t ht i 1#usize (by omega) (by simp) _ y l5 ly (by omega) (by omega) hk f fun t' h' =>
    hf t' (h'.mono fun _ _ _ _ => by split <;> omega)
theorem side_spec (ρ : adder.Role) (x y : Usize) (hx : x.val < 2) (hy : y.val < 2) :
    (if decide (ρ = .First) = true then ok x else ok y : Result Usize) ⦃ h => h.val < 2 ∧ (h = if ρ = .First then x else y) ⦄ := by
  by_cases c : ρ = .First <;> simp [c] <;> omega

theorem Joined.trans {b c : adder.Adder} (h : Joined a b) (h' : Joined b c) : Joined a c := by
  refine ⟨?_, h.2.trans h'.2⟩
  have h1 := h.1; have h2 := h'.1
  simp only [still, Still.mk.injEq] at h1 h2 ⊢
  simp [h1, h2]
theorem Joined.same {b : adder.Adder} (h : Joined a b) : Same a b := Core.same (a := { a with g := b.g, p := b.p }) h
theorem join_loop (hw : Words64) (b : adder.Adder) {n : ℕ} (hf : Fit b n) (hn : n < 2 ^ 13) (rd : PlanIs b.plan D) (g : D.Good)
    (e : Usize) (vs : alloc.vec.Vec (Words × Usize)) (need : alloc.vec.Vec Bool) (ex : alloc.vec.Vec Usize)
    (en : need.val = D.needs) (eex : nats ex.val = D.exs) (lv : vs.val.length = D.off e.val D.nn)
    (hv : Opened b.role b.words.val b.wires.val.length vs.val) (hk : Known b D (D.Done (e.val - 1)))
    (body : Span × adder.Adder × Usize → Result (ControlFlow (Span × adder.Adder × Usize) adder.Adder))
    (hb : ∀ it x t, body (it, x, t) = adder.Adder.hear_loop1.body e vs need ex it x t) :
    loop body (⟨0#usize, b.plan.nodes.len⟩, b, 0#usize) ⦃ x => Fit x (n + 84 * D.cnt e.val D.nn) ∧ Joined b x ∧
      Known x D (D.Done e.val) ⦄ := by
  have sz := g.sizes
  have := usize_big
  have o4 := g.off_le e.val D.nn le_rfl
  have c5 : D.cnt e.val D.nn ≤ 5 := by
    have : ∀ k, D.cnt e.val k ≤ k := fun k => by induction k with
      | zero => simp [PD.cnt]
      | succ k ih => rw [D.cnt_succ]; split <;> omega
    exact (this _).trans sz.2.2.1
  let P (k c : ℕ) : Prop := D.Done (e.val - 1) c ∨ (D.nd ≤ c ∧ c < D.nd + k ∧ D.exs[c - D.nd]! = e.val)
  refine index_loop _ (fun k (x : adder.Adder × Usize) => x.2.val = D.off e.val k ∧ Fit x.1 (n + 84 * D.cnt e.val k) ∧
    Joined b x.1 ∧ Known x.1 D (P k)) _ _ _ _ (by simp)
    ⟨rfl, hf, Core.refl b, hk.1, hk.2.1, fun c hc h => hk.2.2 c hc (h.resolve_right fun q => Nat.not_lt.2 q.1 q.2.1)⟩ ?_ ?_
  · rintro k it it' ⟨x, t⟩ hk' e' ⟨et, hx, jx, kx⟩
    have hk' : k.val < D.nn := by simpa [rd.nn] using hk'
    have c6 := D.cnt_mono e.val hk'.le
    have o5 := D.off_mono e.val (show k.val + 1 ≤ _ from hk')
    dsimp only at et hx jx kx
    simp only [hb, adder.Adder.hear_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    step with ex_at g eex k hk' as ⟨i, ei⟩
    rw [D.off_succ, ← ei] at o5 ⊢
    rw [D.cnt_succ, ← ei]
    split
    · rename_i d
      subst d
      rw [if_pos rfl] at o5
      refine spec_bind (combine_node_spec hw x hx (by omega) (jx.same.1.symm ▸ rd) g k hk' (fun c h => .inl (ei ▸ h)) kx need.deref
        (by simpa using en) vs.deref t (by simp; omega) fun y hy => ?_) ?_
      · rw [jx.same.2.1, jx.same.2.2]
        have := hv y (by simpa using hy)
        exact ⟨this.1.trans_le jx.2, this.2⟩
      rintro ⟨j, y⟩ ⟨p1, p2, p3, p4⟩
      simp only [Std.uncurry_apply_pair]
      step as ⟨t', et'⟩
      refine ⟨_, rfl, by simp; omega, by simpa [mul_add, ← add_assoc] using p2, jx.trans p3, p4.1, p4.2.1,
        fun c hc h => p4.2.2 c hc ?_⟩
      rcases h with h | h
      · exact .inl (.inl h)
      · by_cases q : c = D.nd + k.val
        exacts [.inr q, .inl (.inr ⟨h.1, by omega, h.2.2⟩)]
    · rename_i d
      have d : i.val ≠ e.val := fun k => d (UScalar.eq_of_val_eq k)
      refine (spec_ok _).2 ⟨_, rfl, by simpa [d] using et, by simpa [d] using hx, jx, kx.1, kx.2.1, fun c hc h => kx.2.2 c hc ?_⟩
      rcases h with h | h
      · exact .inl h
      · refine .inr ⟨h.1, ?_, h.2.2⟩
        by_contra q
        exact d (by rw [ei, ← h.2.2]; congr 1; omega)
  · rintro it it' ⟨x, t⟩ e' ⟨-, hx, jx, kx⟩
    have nn : b.plan.nodes.len.val = D.nn := by simpa using rd.nn
    rw [nn] at hx kx
    simp only [hb, adder.Adder.hear_loop1.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hx, jx, kx.1, kx.2.1, fun c hc h => kx.2.2 c hc ?_⟩
    simp only [P, PD.Done] at h ⊢; omega

/-- The end of hear, after the values vs are known and the relations t are recorded. -/
theorem hear_end (hw : Words64) (e : Usize) (h : At a w (.dealt e.val)) (vs : alloc.vec.Vec (Words × Usize)) (t : Table)
    (lv : vs.val.length = a.pending.val.length) (hv : Opened a.role a.words.val a.wires.val.length vs.val)
    (ht : Rels a.words.val (fun _ _ => budget (planData w) (.dealt e.val) + 36 * vs.val.length) t)
    (L : alloc.vec.Vec Bool → alloc.vec.Vec Usize → adder.Adder → Result adder.Adder)
    (hL : ∀ need ex x, L need ex x = loop (fun (it, y, s) => adder.Adder.hear_loop1.body e vs need ex it y s)
      (⟨0#usize, a.plan.nodes.len⟩, x, 0#usize)) :
    (do let v ← a.opened.push vs
        let i ← adder.Plan.exchanges a.plan
        if e = i then ok (true, { a with opened := v, rel := t }) else do
          let need ← adder.Plan.needs_p a.plan
          let ex ← adder.Plan.node_exchanges a.plan
          let x ← L need ex { a with opened := v, rel := t }
          ok (true, x)) ⦃ b a' => b = true ∧ Same a a' ∧ At a' w (.heard e.val) ⦄ := by
  have bud := h.budget
  obtain ⟨hb, hf, he, hE, bb, lo, hp, hc⟩ := h
  have g := good w
  have rd : PlanIs a.plan _ := plan_words hb.plan
  have sz := g.sizes
  have u := g.upTo.2 e.val (by omega)
  have lo : a.opened.val.length < e.val := lo
  have lp : a.pending.val.length = _ := hp.1
  step with push_to a.opened vs (by omega) as ⟨v, ev⟩
  step with exchanges_at rd g as ⟨E, eE⟩
  have fb : Fit { a with opened := v, rel := t } (budget (planData w) (.dealt e.val) + 36 * vs.val.length) :=
    have l := hf.1.mono (Nat.le_add_right _ (36 * vs.val.length))
    ⟨⟨l.words, l.streams, l.wires, l.products, l.out, l.inbox⟩, ht⟩
  have lv' : v.val.length ≤ e.val := by simp [ev]; omega
  split
  · rename_i c
    have c : e.val = PD.E (planData w) := eE ▸ congrArg UScalar.val c
    rw [if_pos c] at lp
    rw [budget, if_pos c, lv, lp] at fb
    refine (spec_ok _).2 ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨hb.plan, hb.ia, hb.ib, hb.r, hb.top_open⟩, by rw [budget, if_pos c]; exact fb, hE,
      ⟨bb.a, bb.pre, bb.lens, fun k hk _ => bb.lins k hk ?_⟩, lv', fun _ => ⟨(hc c).1, (hc c).2, by simp [still, ev], fun r => ?_⟩⟩
    · by_cases q : k < PD.nd (planData w)
      · exact .inl q
      · have := (g.kids (k - PD.nd (planData w)) (by omega)).2.2.2.1
        exact .inr (by omega)
    · have : v.val[v.val.length - 1]! = vs := by simp [ev]
      simp only [still, this]
      refine ⟨by omega, (hv _ ?_).2 r⟩
      rw [getElem!_pos _ 0 (by omega)]; exact List.getElem_mem _
  rename_i c
  have c : e.val ≠ PD.E (planData w) := fun k => c (UScalar.eq_of_val_eq (k.trans eE.symm))
  rw [if_neg c] at lp
  have o4 : PD.off (planData w) e.val (PD.nn (planData w)) ≤ 4 * PD.cnt (planData w) e.val (PD.nn (planData w)) := by
    have : ∀ k ≤ PD.nn (planData w), PD.off (planData w) e.val k ≤ 4 * PD.cnt (planData w) e.val k := fun k hk => by
      induction k with
      | zero => simp [PD.off]
      | succ k ih =>
        have := ih (by omega); have := (g.opens k (by omega)).1
        rw [PD.off_succ, PD.cnt_succ]; split <;> omega
    exact this _ le_rfl
  rw [budget, if_neg c] at fb bud
  step with needs_p_spec rd g as ⟨need, en⟩
  step with node_exchanges_spec rd g as ⟨ex, eex⟩
  rw [hL]
  refine spec_bind (join_loop hw { a with opened := v, rel := t } fb (by omega) rd g e vs need ex en eex (lv.trans lp) hv
    ⟨bb.lens.1, bb.lens.2, bb.lins⟩ _ fun _ _ _ => rfl) ?_
  rintro x ⟨hx, jx, kx⟩
  have s := jx.1
  refine (spec_ok _).2 ⟨rfl, jx.same, by rw [s]; exact ⟨hb.plan, hb.ia, hb.ib, hb.r, hb.top_open⟩,
    by rw [budget, if_neg c]; exact hx.mono (by omega), hE, ⟨?_, ?_, ⟨kx.1, kx.2.1⟩, kx.2.2⟩, by rw [s]; exact lv',
    fun k => absurd k c⟩
  · rw [s]; exact ⟨bb.a.1, bb.a.2.mono jx.2⟩
  · rw [s]; exact ⟨bb.pre.1, bb.pre.2.mono jx.2⟩

theorem hear_spec (hw : Words64) (e : Usize) (h : At a w (.dealt e.val)) (x : Slice U64) : adder.Adder.hear a e x ⦃ b a' =>
    Same a a' ∧ (a.role = .Dealer → b = true) ∧ if b then At a' w (.heard e.val) else a' = a ⦄ := by
  have bud := h.budget
  have hp := h.2.2.2.2.2.2.1
  have hf := h.2.1
  have := hf.1.words
  have := usize_big
  have lp : a.pending.val.length ≤ 20 := by
    have := (good w).off_le e.val _ le_rfl
    have := (good w).sizes
    rw [show a.pending.val.length = _ from hp.1]; split <;> omega
  have fin : ∀ y : Bool × adder.Adder, y.1 = true ∧ Same a y.2 ∧ At y.2 w (.heard e.val) →
      Same a y.2 ∧ (a.role = .Dealer → y.1 = true) ∧ if y.1 then At y.2 w (.heard e.val) else y.2 = a :=
    fun y h => ⟨h.2.1, fun _ => h.1, by rw [if_pos h.1]; exact h.2.2⟩
  unfold adder.Adder.hear
  simp only [role_eq, bind_tc_ok, clone_vec (BuiltinClone _) fun _ => rfl]
  split
  · rename_i c
    have c := of_decide_eq_true c
    unfold adder.Adder.hear_loop0
    refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec (Words × Usize)) => v.val.length = j ∧
      Opened a.role a.words.val a.wires.val.length v.val) (fun v => v.val.length = a.pending.val.length ∧
      Opened a.role a.words.val a.wires.val.length v.val) _ _ _ (by simp)
      ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity, Opened]⟩ ?_ ?_) ?_
    · rintro j it it' v hj e' ⟨lv, hv⟩
      have hj : j.val < a.pending.val.length := by simpa using hj
      simp only [adder.Adder.hear_loop0.body, e', bind_tc_ok]
      step with vec_at a.pending j hj as ⟨q1, q2, q3, hq⟩
      step with push_to v _ (by omega) as ⟨v', ev⟩
      refine ⟨_, rfl, by simp [ev, lv], fun y hy => ?_⟩
      rcases List.mem_append.1 (ev ▸ hy) with hy | hy
      exacts [hv y hy, List.mem_singleton.1 hy ▸ ⟨(hp.2 _ hq).1, fun k => absurd c k⟩]
    · rintro it it' v e' hv
      simp only [adder.Adder.hear_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩
    rintro vs ⟨lv, hv⟩
    exact spec_mono (hear_end hw e h vs a.rel lv hv (hf.2.mono fun _ _ _ _ => by omega)
      (fun need ex y => adder.Adder.hear_loop1 ⟨0#usize, a.plan.nodes.len⟩ y e vs need ex 0#usize) fun _ _ _ => rfl) fin
  rename_i c
  have c : a.role ≠ .Dealer := fun k => c (decide_eq_true k)
  have : a.pending.val.length * a.words.val ≤ 20 * 1536 := Nat.mul_le_mul lp hf.1.words
  step as ⟨n, en⟩
  split
  · exact (spec_ok _).2 ⟨⟨rfl, rfl, rfl⟩, fun k => absurd k c, by simp⟩
  rename_i d
  have d : x.val.length = a.pending.val.length * a.words.val := by simp at d en; scalar_tac
  unfold adder.Adder.hear_loop2
  refine spec_bind (index_loop _ (fun j (y : Table × alloc.vec.Vec (Words × Usize)) => y.2.val.length = j ∧
    Opened a.role a.words.val a.wires.val.length y.2.val ∧
    Rels a.words.val (fun _ _ => budget (planData w) (.dealt e.val) + 36 * j) y.1) (fun y => y.2.val.length = a.pending.val.length ∧
    Opened a.role a.words.val a.wires.val.length y.2.val ∧
    Rels a.words.val (fun _ _ => budget (planData w) (.dealt e.val) + 36 * y.2.val.length) y.1) _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity, Opened], hf.2⟩ ?_ ?_) ?_
  · rintro j it it' ⟨t, v⟩ hj e' ⟨lv, hv, ht⟩
    have hj : j.val < a.pending.val.length := by simpa using hj
    have q := hp.2 _ (List.getElem_mem (l := a.pending.val) hj)
    dsimp only at lv hv ht
    simp only [adder.Adder.hear_loop2.body, e', bind_tc_ok, Std.uncurry_apply_pair, index_eq a.pending j hj, role_eq, clone_ws]
    refine plane_at x j a.words hj (by omega) hf.1.words d _ fun s ls => ?_
    refine spec_bind (xor_len _ s (by rw [deref_val, ls]; exact (q.2.2 c).le)) fun y ly => ?_
    refine spec_bind (side_spec a.role _ _ (by simp) (by simp)) fun k hk => ?_
    refine heard_rel t ht a.pending j k hj hk.1 s ls c q.2.1 (by omega) (fun t' => do
      let v' ← v.push (y, a.pending.val[j.val].2.1); ok (cont (it', t', v'))) fun t' h' => ?_
    step with push_to v _ (by omega) as ⟨v', ev⟩
    refine ⟨_, rfl, by simp [ev, lv], fun z hz => ?_, h'⟩
    rcases List.mem_append.1 (ev ▸ hz) with hz | hz
    exacts [hv z hz, List.mem_singleton.1 hz ▸ ⟨q.1, fun _ => by rw [ly, deref_val]; exact q.2.2 c⟩]
  · rintro it it' ⟨t, v⟩ e' ⟨lv, hv, ht⟩
    simp only [adder.Adder.hear_loop2.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using lv, hv, lv ▸ ht⟩
  rintro ⟨t, vs⟩ ⟨lv, hv, ht⟩
  exact spec_mono (hear_end hw e h vs t lv hv ht
    (fun need ex y => adder.Adder.hear_loop3 ⟨0#usize, a.plan.nodes.len⟩ y e vs need ex 0#usize) fun _ _ _ => rfl) fin

theorem top_spec [nunatak_stateless.Ext] (K : Keyed) (h : At a w (.heard (PD.E (planData w)))) (v : Std.Array U8 64#usize) :
    adder.Adder.top a v ⦃ o a' => o.val.length ≤ 2 ^ 13 ∧ At a' w .topped ∧ Same a a' ⦄ := by
  obtain ⟨hb, hf, -, bb, -, hc⟩ := h
  obtain ⟨cm, tp, c1, c2⟩ := hc rfl
  have g := good w
  have rd : PlanIs a.plan _ := plan_words hb.plan
  have sz := g.sizes
  have big := usize_big
  have l1 := rd.low
  have l2 := rd.top
  have c1 : 0 < a.opened.val.length := c1
  rw [budget, if_pos rfl] at hf
  unfold adder.Adder.top
  refine spec_bind (key_spec K a v) ?_
  rintro _ ⟨s, t, hs, ht, rfl⟩
  simp only [role_eq, clone_w, bind_tc_ok]
  step as ⟨z⟩
  step with zeros _ clone64 as ⟨ones, eo⟩
  have lo : ones.val.length = a.words.val := by simp [eo]
  step as ⟨last, el⟩
  refine spec_bind (Pₘ := fun e : Words => a.role ≠ .Dealer → e.val.length = a.words.val) ?_ fun e le => ?_
  · split
    · rename_i c; exact (spec_ok _).2 fun k => absurd (of_decide_eq_true c) k
    · rename_i c
      obtain ⟨c2, c3⟩ := c2 fun k => c (decide_eq_true k)
      have el : last.val = a.opened.val.length - 1 := by simpa using el
      step with vec_read a.opened last (by omega) as ⟨l, e1⟩
      rw [el] at e1
      step with vec_read l 0#usize (e1 ▸ c2) as ⟨p, q, e2⟩
      exact fun _ => by have := congrArg Prod.fst e2; dsimp only at this; rw [this, e1]; exact c3
  refine spec_bind (room_spec _ _ opened_le (hf.1.words.trans (by norm_num))) fun _ _ => ?_
  simp only [cap_new]
  let b : adder.Adder := { a with stream_a := s, stream_b := t, pending := alloc.vec.Vec.new _ }
  unfold adder.Adder.top_loop
  refine spec_bind (index_loop _ (fun i (x : adder.Adder × Bool × Words) => x.2.1 = decide (a.role = .Dealer) ∧
      x.2.2.val.length ≤ 1536 * i ∧ Fit x.1 (2469 + 4 * i) ∧ Said a x.1 ∧ Pending (still x.1) x.1.wires.val.length i 3)
    (fun x : adder.Adder × Words => x.2.val.length ≤ 2 ^ 13 ∧ Fit x.1 2485 ∧ Said a x.1 ∧
      Pending (still x.1) x.1.wires.val.length (PD.top (planData w)) 3) _ _ (b, _, _) (by simp)
    ⟨rfl, by simp, (hf.keyed hs ht).clear _, ⟨rfl, le_rfl⟩, rfl, by simp [still, b]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨x, _, o⟩ hi e' ⟨rfl, l0, hx, sx, px⟩
    dsimp only at hi l0 hx sx px
    have bx := sx.built bb
    have r1 := sx.same.2.1
    have r2 := sx.same.2.2
    have la : x.a.val.length = _ := bx.a.1
    have lq : x.pre.val.length = _ := bx.pre.1
    have et : x.top_products = a.top_products := congrArg Still.tops sx.1
    have ec : x.carry_mask = a.carry_mask := congrArg Still.carry sx.1
    have lt : x.top_products.val.length = PD.top (planData w) := by rw [et]; exact tp.1
    simp only [adder.Adder.top_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair, clone_w, lift]
    refine spec_bind (Pₘ := fun y => ∃ l : adder.Lin, y = (x.plan, x.role, x.words, x.seed_a, x.seed_b, x.stream_a, x.stream_b, x.wires, x.index_a, x.index_b, 
      x.r, x.a, x.mono, x.pre, x.g, x.p, x.products, x.pending, x.opened, x.carry_mask, x.top_products, 
      x.eta, x.top_open, x.out, x.inbox, x.at, x.rel, x.malformed, decide (a.role = .Dealer), it', l.wires, l.coefs, l.constant) ∧
      LinOk x.role x.words.val x.wires.val.length 3 l) ?_ ?_
    · by_cases d : a.role = .Dealer
      · simp only [d, decide_true, if_true, bind_tc_ok, Std.uncurry_apply_pair]
        split
        · refine spec_bind (vec_at x.a a.plan.low (by omega)) fun p hp => (spec_ok _).2
            ⟨⟨_, _, _⟩, rfl, (by decide : 2 ≤ 3), Nat.zero_le 3, ?_, fun k => absurd (r1.trans d) k⟩
          exact (Under.nil.concat (bx.a.2 p hp)).concat (ec ▸ cm.trans_le sx.2)
        · step as ⟨i4, e4⟩
          step with vec_at x.a i4 (by omega) as ⟨p, hp⟩
          step with vec_at x.pre i (by omega) as ⟨q, hq⟩
          refine spec_bind (vec_at x.top_products i (by omega)) fun r hr => (spec_ok _).2
            ⟨⟨_, _, _⟩, rfl, le_refl 3, Nat.zero_le 3, ?_, fun k => absurd (r1.trans d) k⟩
          exact ((Under.nil.concat (bx.a.2 p hp)).concat (bx.pre.2 q hq)).concat ((tp.2 r (et ▸ hr :)).trans_le sx.2)
      · simp only [d, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, Std.uncurry_apply_pair]
        split
        · refine spec_bind (vec_at x.a a.plan.low (by omega)) fun p hp => (spec_ok _).2
            ⟨⟨_, _, _⟩, rfl, (by decide : 2 ≤ 3), (by decide : 2 ≤ 3), ?_, fun _ => ⟨rfl, ?_, r2 ▸ le d⟩⟩
          · exact (Under.nil.concat (bx.a.2 p hp)).concat (ec ▸ cm.trans_le sx.2)
          · rw [r2]; exact (All.nil.concat lo).concat lo
        · step with zeros _ clone64 as ⟨k, ek⟩
          step as ⟨i4, e4⟩
          step with vec_at x.a i4 (by omega) as ⟨p, hp⟩
          step with vec_at x.pre i (by omega) as ⟨q, hq⟩
          refine spec_bind (vec_at x.top_products i (by omega)) fun r hr => (spec_ok _).2
            ⟨⟨_, _, _⟩, rfl, le_refl 3, le_refl 3, ?_, fun _ => ⟨rfl, ?_, by simp [ek]⟩⟩
          · exact ((Under.nil.concat (bx.a.2 p hp)).concat (bx.pre.2 q hq)).concat ((tp.2 r (et ▸ hr :)).trans_le sx.2)
          · rw [r2]; exact ((All.nil.concat lo).concat (le d)).concat lo
    rintro _ ⟨l, rfl, hl⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (say_spec x hx (by omega) l le_rfl (by omega) hl px (by omega)) ?_
    rintro ⟨m, y⟩ ⟨p1, p2, p3, p4⟩
    have p1 : m.val.length ≤ 1536 := p1
    simp only [Std.uncurry_apply_pair]
    step with extend_spec' core.clone.CloneU64 (fun _ => rfl) o m.deref (by simp; omega) as ⟨o', eo'⟩
    exact ⟨_, rfl, rfl, by simp [eo']; omega, p2.mono (by omega), sx.trans p3, p4⟩
  · rintro it it' ⟨x, _, o⟩ e' ⟨rfl, l0, hx, sx, px⟩
    dsimp only at l0 hx sx px
    simp only [adder.Adder.top_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, hx.mono (by omega), sx, l2 ▸ px⟩
  rintro ⟨x, o⟩ ⟨l0, hx, sx, px⟩
  simp only [Std.uncurry_apply_pair]
  step with pending_masks_spec x px (by omega) as ⟨ms, lm, um⟩
  have bs := sx.base hb
  exact ⟨l0, ⟨⟨bs.plan, bs.ia, bs.ib, bs.r, bs.top_open⟩, ⟨⟨hx.1.words, hx.1.streams, hx.1.wires, hx.1.products, hx.1.out,
    hx.1.inbox⟩, hx.2⟩, px, lm, um⟩, sx.same⟩

theorem hear_top_spec (h : At a w .topped) (hr : a.role ≠ .Dealer) (x : Slice U64) : adder.Adder.hear_top a x ⦃ b a' =>
    Same a a' ∧ if b then At a' w .last else a' = a ⦄ := by
  obtain ⟨hb, hf, hp, he⟩ := h
  have := hf.1.words
  have := usize_big
  have sz := (good w).sizes
  have lp : a.pending.val.length = _ := hp.1
  have : a.pending.val.length * a.words.val ≤ 20 * 1536 := Nat.mul_le_mul (by omega) hf.1.words
  unfold adder.Adder.hear_top adder.Adder.hear_top_loop
  step as ⟨n, en⟩
  split
  · exact (spec_ok _).2 ⟨⟨rfl, rfl, rfl⟩, by simp⟩
  rename_i d
  have d : x.val.length = a.pending.val.length * a.words.val := by simp at d en; scalar_tac
  simp only [role_eq, bind_tc_ok]
  refine spec_bind (side_spec a.role _ _ (by simp) (by simp)) fun k hk => ?_
  refine spec_bind (index_loop _ (fun j (y : alloc.vec.Vec Words × Table) => y.1.val.length = j ∧ All a.words.val y.1.val ∧
    Rels a.words.val (fun _ _ => 2485 + 4 * j) y.2) (fun y => All a.words.val y.1.val ∧ Rels a.words.val (fun _ _ => 2501) y.2)
    _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simpa [alloc.vec.Vec.with_capacity] using All.nil, hf.2⟩ ?_ ?_) ?_
  · rintro j it it' ⟨v, t⟩ hj e' ⟨lv, hv, ht⟩
    have hj : j.val < a.pending.val.length := by simpa using hj
    have q := hp.2 _ (List.getElem_mem (l := a.pending.val) hj)
    dsimp only at lv hv ht
    simp only [adder.Adder.hear_top_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair, index_eq a.pending j hj, clone_ws]
    refine plane_at x j a.words hj (by omega) hf.1.words d _ fun s ls => ?_
    refine spec_bind (xor_len _ s (by rw [deref_val, ls]; exact (q.2.2 hr).le)) fun y ly => ?_
    refine spec_bind (push_to v y (by omega)) fun v' ev => ?_
    refine heard_rel t ht a.pending j k hj hk.1 s ls hr q.2.1 (by omega) (fun t' => ok (cont (it', v', t'))) fun t' h' => ?_
    exact (spec_ok _).2 ⟨_, rfl, by simp [ev, lv], ev ▸ hv.concat (by rw [ly, deref_val]; exact q.2.2 hr), h'⟩
  · rintro it it' ⟨v, t⟩ e' ⟨lv, hv, ht⟩
    simp only [adder.Adder.hear_top_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv, ht.mono fun _ _ _ _ => by simp; omega⟩
  rintro ⟨v, t⟩ ⟨hv, ht⟩
  have l := hf.1.mono (show budget (planData w) .topped ≤ 2501 by simp [budget])
  exact (spec_ok _).2 ⟨⟨rfl, rfl, rfl⟩, by
    rw [if_pos rfl]
    exact ⟨⟨hb.plan, hb.ia, hb.ib, hb.r, hv⟩, ⟨⟨l.words, l.streams, l.wires, l.products, l.out, l.inbox⟩, ht⟩, he⟩⟩

theorem eta_loop (h : At a w .last) (k : Usize) (hk : k.val < 2) (c : Has a.role k.val)
    (body : Span × Words → Result (ControlFlow (Span × Words) Words))
    (hb : ∀ it o, body (it, o) = adder.Adder.eta_of_loop.body a.wires a.eta k it o) :
    loop body (⟨0#usize, a.eta.len⟩, alloc.vec.Vec.new U64) ⦃ o => o.val.length ≤ 2 ^ 13 ⦄ := by
  obtain ⟨-, hf, le, ue⟩ := h
  have := hf.1.words
  have := usize_big
  have sz := (good w).sizes
  have le : a.eta.val.length = _ := le
  refine index_loop _ (fun i (o : Words) => o.val.length ≤ 1536 * i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e lo
    have hi : i.val < a.eta.val.length := by simpa using hi
    simp only [hb, adder.Adder.eta_of_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_at a.eta i hi as ⟨m, hm⟩
    refine wire_half a hf.1 m k (ue m hm) hk c _ fun v lv => ?_
    step with extend_spec' core.clone.CloneU64 (fun _ => rfl) o v.deref (by simp; omega) as ⟨o', eo⟩
    exact ⟨_, rfl, by simp [eo]; omega⟩
  · intro it it' o e lo
    simp only [hb, adder.Adder.eta_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp at lo; omega⟩
theorem own_half {ρ : adder.Role} (hr : ρ ≠ .Dealer) {k : Usize} (h : k = if ρ = .First then 0#usize else 1#usize) : Has ρ k.val := by
  subst h; cases ρ <;> simp_all [Has]
theorem eta_halves_spec (h : At a w .last) (hr : a.role ≠ .Dealer) :
    adder.Adder.eta_halves a ⦃ o => o.val.length ≤ 2 ^ 13 ⦄ := by
  unfold adder.Adder.eta_halves adder.Adder.eta_halves_loop
  simp only [role_eq, bind_tc_ok]
  exact spec_bind (side_spec a.role _ _ (by simp) (by simp)) fun k hk =>
    spec_bind (room_spec _ _ opened_le (h.2.1.1.words.trans (by norm_num))) fun _ _ =>
      eta_loop h k hk.1 (own_half hr hk.2) _ fun _ _ => rfl
theorem eta_of_spec (h : At a w .last) (hr : a.role = .Dealer) (i : Usize) (hi : i.val < 2) :
    adder.Adder.eta_of a i ⦃ o => o.val.length ≤ 2 ^ 13 ⦄ := by
  unfold adder.Adder.eta_of adder.Adder.eta_of_loop
  exact spec_bind (room_spec _ _ opened_le (h.2.1.1.words.trans (by norm_num))) fun _ _ =>
    eta_loop h i hi (hr ▸ trivial) _ fun _ _ => rfl

/-- One bit moved to a place below 4. -/
theorem bit_at (b : U64) (i : Usize) (hi : i.val < 4) {β : Type} (f : U32 → Result β) {post : β → Prop}
    (hf : ∀ y : U32, y.val < 2 ^ 4 → f y ⦃ post ⦄) :
    (do let i2 ← lift (b &&& 1#u64)
        let i3 ← lift (UScalar.cast .U32 i2)
        let i4 ← i3 <<< i
        f i4) ⦃ post ⦄ := by
  step as ⟨x, ex⟩
  step as ⟨y, ey⟩
  step as ⟨z, ez⟩
  refine hf z ?_
  have : y.val ≤ 1 := by rw [ey]; simp [ex]; omega
  have h8 : 2 ^ i.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [ez, Nat.shiftLeft_eq]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by nlinarith)
theorem or_lt (x y : U32) (hx : x.val < 2 ^ 4) (hy : y.val < 2 ^ 4) : (x ||| y).val < 2 ^ 4 := by
  rw [UScalar.val_or]; exact Nat.or_lt_two_pow hx hy

theorem output_spec (h : At a w .last) (hr : a.role ≠ .Dealer) (x : Slice U64) : adder.Adder.output a x ⦃ o =>
    ∀ v ∈ o, v.val.length = 64 * a.words.val ∧ ∀ y ∈ v.val, y.val < 2 ^ PD.top (planData w) ⦄ := by
  obtain ⟨hb, hf, le, ue⟩ := h
  have rd : PlanIs a.plan _ := plan_words hb.plan
  have := hf.1.words
  have := usize_big
  have sz := (good w).sizes
  have l1 := rd.low
  have l2 := rd.top
  have le : a.eta.val.length = _ := le
  obtain ⟨lr, pr⟩ : Planes a.r.val _ a.words.val := hb.r hr
  have : a.plan.top.val * a.words.val ≤ 4 * 1536 := Nat.mul_le_mul (by omega) hf.1.words
  unfold adder.Adder.output
  step as ⟨n, en⟩
  split
  · simp
  rename_i d
  have d : x.val.length = a.plan.top.val * a.words.val := by simp at d en; scalar_tac
  split
  · simp
  rename_i d'
  have d' : a.top_open.val.length = a.plan.top.val := by simp at d'; scalar_tac
  simp only [role_eq, bind_tc_ok]
  refine spec_bind (side_spec a.role _ _ (by simp) (by simp)) fun k hk => ?_
  step as ⟨m, em⟩
  step with zeros _ clone32 as ⟨o, eo⟩
  let I (v : alloc.vec.Vec U32) : Prop := v.val.length = 64 * a.words.val ∧ ∀ y ∈ v.val, y.val < 2 ^ 4
  unfold adder.Adder.output_loop0
  refine spec_bind (index_loop _ (fun _ v => I v) I _ _ _ (by simp)
    ⟨by simp [eo, em], fun y hy => by rw [eo] at hy; simp [List.eq_of_mem_replicate hy]⟩ ?_ ?_) ?_
  · intro i it it' v hi e hv
    simp only [adder.Adder.output_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_at a.eta i (by omega) as ⟨q, hq⟩
    refine wire_half a hf.1 q k (ue q hq) hk.1 (own_half hr hk.2) _ fun own lo => ?_
    unfold adder.Adder.output_loop0_loop0
    refine spec_bind (index_loop _ (fun _ v => I v) I _ _ _ (by simp) hv ?_ ?_) fun v' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
    · intro j jt jt' u hj e' hu
      have h1 : (i.val + 1) * a.words.val ≤ a.plan.top.val * a.words.val := Nat.mul_le_mul_right _ hi
      have h3 : (i.val + 1) * a.words.val = i.val * a.words.val + a.words.val := Nat.succ_mul _ _
      simp only [adder.Adder.output_loop0_loop0.body, e', bind_tc_ok]
      step with vec_at a.top_open i (by omega) as ⟨p, hp⟩
      step with vec_read p j (by rw [hb.top_open p hp]; exact hj) as ⟨_⟩
      step with vec_read own j (by omega) as ⟨_⟩
      step as ⟨_⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step with slice_read x i6 (by omega) as ⟨_⟩
      step as ⟨bits⟩
      unfold adder.Adder.output_loop0_loop0_loop0
      refine spec_bind (index_loop _ (fun _ v => I v) I _ _ _ (by simp) hu ?_ ?_) fun v' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
      · rintro c kt kt' z hc e'' ⟨lz, hz⟩
        have hc : c.val < 64 := hc
        simp only [adder.Adder.output_loop0_loop0_loop0.body, e'', bind_tc_ok]
        step as ⟨b1⟩
        refine bit_at b1 i (by omega) _ fun y hy => ?_
        step as ⟨i7, e7⟩
        step as ⟨i8, e8⟩
        step with vec_write z i8 (by omega) as ⟨old, back, eo', hb'⟩
        simp only [lift, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, by simp [hb', lz], fun r hr' => ?_⟩
        rcases List.mem_or_eq_of_mem_set (hb' _ ▸ hr') with hr' | rfl
        exacts [hz r hr', or_lt _ _ (hz _ (by rw [eo', getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)) hy]
      · intro kt kt' z e'' hz
        simp only [adder.Adder.output_loop0_loop0_loop0.body, e'', bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hz⟩
    · intro jt jt' u e' hu
      simp only [adder.Adder.output_loop0_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hu⟩
  · intro it it' v e hv
    simp only [adder.Adder.output_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
  rintro o1 ⟨lo, ho⟩
  have h16 : 2 ^ a.plan.top.val ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ a.plan.top.val := Nat.one_le_two_pow
  step as ⟨p, ep⟩
  have ep : p.val = 2 ^ a.plan.top.val := by
    rw [ep, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
  step as ⟨mask, emask⟩
  unfold adder.Adder.output_loop1
  refine spec_bind (index_loop _ (fun c (v : alloc.vec.Vec U32) => v.val.length = 64 * a.words.val ∧
      ∀ j < 64 * a.words.val, (v.val[j]!).val < if j < c then 2 ^ a.plan.top.val else 2 ^ 4)
    (fun v => v.val.length = 64 * a.words.val ∧ ∀ y ∈ v.val, y.val < 2 ^ a.plan.top.val) _ _ _ (by simp)
    ⟨lo, fun j hj => by
      rw [if_neg (by simp), getElem!_pos o1.val j (by omega)]; exact ho _ (List.getElem_mem _)⟩ ?_ ?_)
    fun v hv => (spec_ok _).2 (by rintro _ ⟨⟩; exact l2 ▸ hv)
  · rintro c it it' v hc e ⟨lv, hv⟩
    have hc : c.val < 64 * a.words.val := by simpa [lo] using hc
    simp only [adder.Adder.output_loop1.body, e, bind_tc_ok]
    unfold adder.Adder.output_loop1_loop0
    refine spec_bind (index_loop _ (fun _ (y : U32) => y.val < 2 ^ 4) (fun y : U32 => y.val < 2 ^ 4) _ _ _ (by simp) (by simp)
      ?_ ?_) fun hi hh => ?_
    · intro i jt jt' y hi e' hy
      simp only [adder.Adder.output_loop1_loop0.body, e', bind_tc_ok]
      step as ⟨i1, e1⟩
      step with vec_read a.r i1 (by omega) as ⟨u, eu⟩
      step as ⟨i2, e2⟩
      step with vec_read u i2 (by rw [eu, pr _ (by omega)]; omega) as ⟨_⟩
      step as ⟨i4, e4⟩
      step as ⟨b1⟩
      refine bit_at b1 i (by omega) _ fun z hz => ?_
      simp only [lift, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, or_lt _ _ hy hz⟩
    · intro jt jt' y e' hy
      simp only [adder.Adder.output_loop1_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hy⟩
    step with vec_read v c (by omega) as ⟨y, ey⟩
    have := hv _ hc
    rw [if_neg (by omega), ← ey] at this
    step as ⟨z, ez⟩
    step with vec_write v c (by omega) as ⟨_, back, _, hb'⟩
    step as ⟨r, er⟩
    refine ⟨_, rfl, by simp [hb', lv], fun j hj => ?_⟩
    rw [hb', set_at _ _ _ _ (by omega)]
    by_cases q : j = c.val
    · rw [if_pos q, if_pos (by omega), er, UScalar.val_and]
      exact lt_of_le_of_lt Nat.and_le_right (by omega)
    · rw [if_neg q]
      have := hv j hj
      split_ifs at this ⊢ <;> omega
  · rintro it it' v e ⟨lv, hv⟩
    simp only [adder.Adder.output_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lv, fun y hy => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have := hv j (by omega)
    rwa [if_pos (by simp; omega), getElem!_pos v.val j hj] at this

end Refine.Stateless.Total
