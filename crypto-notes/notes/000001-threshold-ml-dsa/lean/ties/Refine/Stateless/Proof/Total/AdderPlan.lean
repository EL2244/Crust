import Refine.Stateless.Proof.Total.AdderBase
/-! # What a plan gives -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (vec_read slice_read vec_write set_at zeros clone32 clone64)

/-- The words of a plan are those of D. -/
structure PlanIs (p : adder.Plan) (D : PD) : Prop where
  (low : p.low.val = D.low) (top : p.top.val = D.top) (nd : p.digits.val.length = D.nd) (nn : p.nodes.val.length = D.nn)
  (digits : nats p.digits.val = D.2.2.1) (digit : ∀ d, (p.digits.val[d]!).val = D.digit d)
  (kids : ∀ k < D.nn, nats (p.nodes.val[k]!).val = D.kids k)
theorem nats_at {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) : (nats l)[i]! = (l[i]!).val := by
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp
theorem plan_words {p : adder.Plan} {w : ℕ} (h : IsPlan p w) : PlanIs p (planData w) := by
  rw [← h]
  refine ⟨rfl, rfl, by simp [PD.nd, nats], by simp [PD.nn], rfl, fun d => (nats_at _ d).symm, fun k hk => ?_⟩
  have hk : k < p.nodes.val.length := by simpa [PD.nn] using hk
  simp [PD.kids, hk]
theorem PlanIs.len {p D} (h : PlanIs p D) {k} (hk : k < D.nn) : (p.nodes.val[k]!).val.length = (D.kids k).length := by
  rw [← h.kids k hk]; simp [nats]
theorem PlanIs.at {p D} (h : PlanIs p D) {k} (hk : k < D.nn) (i : ℕ) : ((p.nodes.val[k]!).val[i]!).val = (D.kids k)[i]! := by
  rw [← h.kids k hk, nats_at]
theorem PD.Good.kid {D : PD} (g : D.Good) {k i} (hk : k < D.nn) (hi : i < (D.kids k).length) :
    (D.kids k)[i]! < D.nd + k ∧ D.Done (D.exs[k]! - 1) (D.kids k)[i]! :=
  (g.kids k hk).2.2.2.2.1 _ (by rw [getElem!_pos _ i hi]; exact List.getElem_mem _)
variable {p : adder.Plan} {D : PD}

theorem node_exchanges_spec (h : PlanIs p D) (g : D.Good) : adder.Plan.node_exchanges p ⦃ r => nats r.val = D.exs ⦄ := by
  have := usize_big
  have := g.sizes
  unfold adder.Plan.node_exchanges adder.Plan.node_exchanges_loop0
  step with zeros core.clone.CloneUsize (fun _ => rfl) as ⟨o, eo⟩
  refine spec_mono (fold_loop _ (fun r : alloc.vec.Vec Usize => nats r.val) D.exStep
    (fun k r => r.val.length = D.nn ∧ ∀ j : ℕ, (r.val[j]!).val ≤ k) _ _ o (by simp) ⟨by simp [eo, h.nn], fun j => ?_⟩ ?_ ?_) ?_
  · rw [eo, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
  · rintro k it it' ex - hk e ⟨lx, hx⟩
    have hk : k.val < D.nn := by simpa [h.nn] using hk
    simp only [adder.Plan.node_exchanges_loop0.body, e, bind_tc_ok]
    step with vec_read p.nodes k (by rw [h.nn]; exact hk) as ⟨v, ev⟩
    have lv : v.val.length = (D.kids k.val).length := ev ▸ h.len hk
    unfold adder.Plan.node_exchanges_loop0_loop0
    refine spec_bind (fold_loop _ (fun l : Usize => l.val) (D.latStep (nats ex.val) k.val) (fun _ l => l.val ≤ k.val) _ _ _
      (by simp) (by simp) ?_ ?_) ?_
    · intro i jt jt' l _ hi e' hl
      have hi : i.val < (D.kids k.val).length := by rw [← lv]; simpa using hi
      have kid := (g.kid hk hi).1
      simp only [adder.Plan.node_exchanges_loop0_loop0.body, e', bind_tc_ok]
      step with vec_read p.nodes k (by rw [h.nn]; exact hk) as ⟨v1, ev1⟩
      step with vec_read v1 i (by rw [ev1, h.len hk]; exact hi) as ⟨c, ec⟩
      have ec : c.val = (D.kids k.val)[i.val]! := by rw [ec, ev1, h.at hk]
      have nd : p.digits.len.val = D.nd := by simpa using h.nd
      unfold PD.latStep
      rw [← ec, nats_at]
      split
      · rename_i c1
        have c1 : D.nd ≤ c.val := by scalar_tac
        step as ⟨i1, e1⟩
        step with vec_read ex i1 (by omega) as ⟨i2, e2⟩
        rw [e1, nd] at e2
        split
        · rename_i c2
          step as ⟨i3, e3⟩
          step with vec_read ex i3 (by omega) as ⟨i4, e4⟩
          rw [e3, nd] at e4
          exact ⟨_, rfl, by rw [if_pos ⟨c1, by rw [← e2]; scalar_tac⟩, e4], e4 ▸ hx _⟩
        · rename_i c2
          exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (fun x => c2 (by have := x.2; rw [← e2] at this; scalar_tac))], hl⟩
      · rename_i c1
        exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (fun x => c1 (by have := x.1; scalar_tac))], hl⟩
    · intro jt jt' l e'
      simp [adder.Plan.node_exchanges_loop0_loop0.body, e']
    rintro l ⟨el, hl⟩
    step as ⟨n, en⟩
    step with vec_write ex k (by omega) as ⟨c, back, _, hb⟩
    refine ⟨_, rfl, ?_, by simp [hb, lx], fun j => ?_⟩
    · simp only [PD.exStep, hb, nats, List.map_set] at el ⊢
      rw [en, el]; simp [lv]
    · rw [hb, set_at _ _ _ _ (by omega)]
      split
      · omega
      · exact (hx j).trans (by omega)
  · intro it it' ex e
    simp [adder.Plan.node_exchanges_loop0.body, e]
  · rintro r ⟨er, -⟩
    rw [er, eo]; simp [PD.exs, h.nn, nats]

theorem exchanges_at (h : PlanIs p D) (g : D.Good) : adder.Plan.exchanges p ⦃ x => x.val = D.E ⦄ := by
  have := usize_big
  have := g.sizes
  unfold adder.Plan.exchanges
  step with node_exchanges_spec h g as ⟨ex, e⟩
  have l : ex.val.length = D.nn := by rw [← this.2.2.2.2.2.2.2.1, ← e]; simp [nats]
  step as ⟨i, ei⟩
  have ei : i.val = D.nn - 1 := by simpa [l] using ei
  step with vec_read ex i (by omega) as ⟨x, ex'⟩
  have : x.val + 1 = D.E := by rw [ex', ← nats_at, e, ei]; rfl
  step as ⟨y, ey⟩
  omega

theorem needs_p_spec (h : PlanIs p D) (g : D.Good) : adder.Plan.needs_p p ⦃ r => r.val = D.needs ⦄ := by
  have := usize_big
  have := g.sizes
  have nd : p.digits.len.val = D.nd := by simpa using h.nd
  have nn : p.nodes.len.val = D.nn := by simpa using h.nn
  unfold adder.Plan.needs_p adder.Plan.needs_p_loop0
  step as ⟨n, en⟩
  step as ⟨o, eo⟩
  refine spec_mono (fold_loop _ (fun r : alloc.vec.Vec Bool => r.val) D.needStep
    (fun _ r => r.val.length = D.nd + D.nn) _ _ o (by simp) (by simp [eo]; omega) ?_ ?_) ?_
  · rintro s it it' need - hs e ln
    simp only [adder.Plan.needs_p_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨k, ek⟩
    have ek : k.val = D.nn - 1 - s.val := by omega
    have hk : k.val < D.nn := by omega
    step with vec_read p.nodes k (by rw [h.nn]; exact hk) as ⟨v, ev⟩
    have lv : v.val.length = (D.kids k.val).length := ev ▸ h.len hk
    unfold adder.Plan.needs_p_loop0_loop0
    refine spec_bind (fold_loop _ (fun r : alloc.vec.Vec Bool => r.val) (D.needIn k.val)
      (fun _ r => r.val.length = D.nd + D.nn) _ _ need (by simp) ln ?_ ?_) ?_
    · intro i jt jt' r _ hi e' lr
      have hi : i.val < (D.kids k.val).length := by rw [← lv]; simpa using hi
      have kid := (g.kid hk hi).1
      simp only [adder.Plan.needs_p_loop0_loop0.body, e', bind_tc_ok]
      refine spec_bind (Pₘ := fun b => b = (decide (0 < i.val) || r.val[D.nd + k.val]!)) ?_ fun b eb => ?_
      · split
        · rename_i c; exact (spec_ok _).2 (by simp [show 0 < i.val from c])
        · rename_i c
          step as ⟨j, ej⟩
          step with vec_read r j (by omega) as ⟨b, eb⟩
          simp [eb, ej, nd, show ¬ 0 < i.val from c]
      step with vec_read p.nodes k (by rw [h.nn]; exact hk) as ⟨v1, ev1⟩
      step with vec_read v1 i (by rw [ev1, h.len hk]; exact hi) as ⟨c, ec⟩
      have ec : c.val = (D.kids k.val)[i.val]! := by rw [ec, ev1, h.at hk]
      step with vec_write r c (by omega) as ⟨_, back, _, hb⟩
      exact ⟨_, rfl, by rw [hb, ec, eb]; rfl, by simp [hb, lr]⟩
    · intro jt jt' l e'
      simp [adder.Plan.needs_p_loop0_loop0.body, e']
    rintro r ⟨er, lr⟩
    exact (spec_ok _).2 ⟨_, rfl, by rw [er, PD.needStep, ← ek]; simp [lv], lr⟩
  · intro it it' ex e
    simp [adder.Plan.needs_p_loop0.body, e]
  · rintro r ⟨er, -⟩
    rw [er, eo]; simp [PD.needs, h.nn, en, h.nd]

theorem places_spec (h : PlanIs p D) (g : D.Good) :
    adder.Plan.places p ⦃ r => r.val.length = D.nd ∧ ∀ d < D.nd, (r.val[d]!).val = D.place d ⦄ := by
  have := usize_big
  have := g.sizes
  unfold adder.Plan.places adder.Plan.places_loop
  refine index_loop _ (fun d (x : alloc.vec.Vec Usize × Usize) => x.1.val.length = d ∧ x.2.val = D.place d ∧
    ∀ j < d, (x.1.val[j]!).val = D.place j) _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp [PD.place], by simp⟩ ?_ ?_
  · rintro d it it' ⟨o, s⟩ hd e ⟨lo, es, ho⟩
    have hd : d.val < D.nd := by simpa [h.nd] using hd
    have dg := g.digits _ hd
    dsimp only at lo es ho
    simp only [adder.Plan.places_loop.body, e, bind_tc_ok]
    step with push_to o s (by omega) as ⟨o', eo⟩
    step with vec_read p.digits d (by rw [h.nd]; exact hd) as ⟨x, ex⟩
    have ex : x.val = D.digit d.val := ex ▸ h.digit _
    step as ⟨s', es'⟩
    refine ⟨_, rfl, by simp [eo, lo], ?_, fun j hj => ?_⟩
    · rw [es', es, ex, PD.place, PD.place, PD.digit, getElem!_pos D.2.2.1 _ hd, List.sum_take_succ _ _ hd]
    · rw [eo, List.getElem!_eq_getElem?_getD]
      by_cases c : j < d.val
      · rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; exact ho j c
      · obtain rfl : j = d.val := by omega
        rw [List.getElem?_append_right (by omega)]; simp [lo, es]
  · rintro it it' ⟨o, s⟩ e ⟨lo, -, ho⟩
    simp only [adder.Plan.places_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h.nd] using lo, fun d hd => ho d (by simpa [h.nd] using hd)⟩

/-- The openings as pairs of numbers and flags. -/
def pairs (l : List (Usize × Bool)) : List (ℕ × Bool) := l.map fun x => (x.1.val, x.2)
theorem openings_spec (a : adder.Adder) (h : PlanIs a.plan D) (g : D.Good) (k : Usize) (hk : k.val < D.nn) (need : Slice Bool)
    (hn : need.val = D.needs) : adder.Adder.openings_of a k need ⦃ r => pairs r.val = D.opens k.val ⦄ := by
  have := usize_big
  have := g.sizes
  have := g.kids _ hk
  have nd : a.plan.digits.len.val = D.nd := by simpa using h.nd
  unfold adder.Adder.openings_of adder.Adder.openings_of_loop0 adder.Adder.openings_of_loop1
  step with vec_read a.plan.nodes k (by rw [h.nn]; exact hk) as ⟨v, ev⟩
  have lv : v.len.val = (D.kids k.val).length := by simpa [ev] using h.len hk
  rw [clone_u, bind_tc_ok]
  step as ⟨l, el⟩
  refine spec_bind (index_loop _ (fun i (o : alloc.vec.Vec (Usize × Bool)) => pairs o.val = (List.range i).map (·, false))
    (fun o => pairs o.val = (List.range l.val).map (·, false)) _ _ _ (by simp) (by simp [pairs]) ?_ ?_) fun o eo => ?_
  · intro i it it' o hi e ho
    have lo : o.val.length = i.val := by simpa [pairs] using congrArg List.length ho
    simp only [adder.Adder.openings_of_loop0.body, e, bind_tc_ok]
    step with push_to o _ (by omega) as ⟨o', eo⟩
    exact ⟨_, rfl, by simp only [pairs] at ho ⊢; simp [eo, ho, List.range_succ]⟩
  · intro it it' o e ho
    simp only [adder.Adder.openings_of_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
  refine index_loop _ (fun i (r : alloc.vec.Vec (Usize × Bool)) => r.val.length ≤ 3 + i ∧ pairs r.val = pairs o.val ++
    ((List.range i).filter fun i => decide (0 < i) || D.needs[D.nd + k.val]!).map (·, true)) _ _ _ _ (by simp)
    ⟨by have := congrArg List.length eo; simp [pairs] at this ⊢; omega, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨lr, hr⟩
    simp only [adder.Adder.openings_of_loop1.body, e, bind_tc_ok]
    have put : (decide (0 < i.val) || D.needs[D.nd + k.val]!) = true → (do
        let out1 ← r.push (i, true); ok (cont (it', out1)) : Result (ControlFlow _ (alloc.vec.Vec (Usize × Bool)))) ⦃ x =>
        ∃ s', x = cont (it', s') ∧ s'.val.length ≤ 3 + (i.val + 1) ∧ pairs s'.val = pairs o.val ++
        ((List.range (i.val + 1)).filter fun i => decide (0 < i) || D.needs[D.nd + k.val]!).map (·, true) ⦄ := fun c => by
      step with push_to r _ (by omega) as ⟨r', er⟩
      refine ⟨_, rfl, by simp [er]; omega, ?_⟩
      rw [List.range_succ, List.filter_append, List.filter_singleton, c]
      simp only [pairs] at hr ⊢; simp [er, hr]
    simp only [Std.uncurry_apply_pair]
    split
    · rename_i c; exact put (by simp [show 0 < i.val from c])
    · rename_i c
      step as ⟨j, ej⟩
      step with slice_read need j (by rw [hn]; omega) as ⟨b, eb⟩
      rw [hn, ej, nd] at eb
      split
      · rename_i c'; exact put (by simp [← eb, c'])
      · rename_i c'
        refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
        rw [List.range_succ, List.filter_append, List.filter_singleton, hr]
        simp [← eb, c', show ¬ 0 < i.val from c]
  · rintro it it' r e ⟨-, hr⟩
    simp only [adder.Adder.openings_of_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hr, eo, el, lv]; rfl⟩

end Refine.Stateless.Total
