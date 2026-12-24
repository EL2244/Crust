import Refine.Yedoma.Proof.Builder.Follow
/-! # The digits of w₁, run by run -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Builder
open _root_.seed_engine.program (Wire Public)
variable [X : Engine]
omit X in
theorem form_of (l : alloc.vec.Vec (Wire × Wire)) (a) : form l.val a = ⟨l, a, none⟩ := by simp [form]
theorem cut_follows (c : gates.Builder) (a : Wire) (r : Usize × Usize) (w t) (h : Builder.cut (r.1.val, r.2.val) a (.of c) = some (w, t)) :
    gates.Builder.cut c a r ⦃ y c' => y = w ∧ IsBuilder c' t ∧ c'.runs = c.runs ⦄ := by
  obtain ⟨n, b, e0, h⟩ := run_bind.1 h
  obtain ⟨k, e, rfl, -, rfl⟩ := on_reads e0
  obtain ⟨i, j⟩ := r
  simp only [gates.Builder.cut, yedoma.seed_engine.program.Program.count, e, bind_tc_ok]
  rw [run_ite] at h
  split at h
  · next q => cases h; simp [show j = k from UScalar.eq_of_val_eq q]
  · next q =>
    obtain ⟨p, e1, h1⟩ := concat_call (l := Array.to_slice (Array.make 1#usize [(a, i, j)])) (by simpa [runs] using h)
    have : ¬ j = k := fun x => q (congrArg UScalar.val x)
    simpa [this, yedoma.seed_engine.program.Program.concat, e1, lift] using h1
theorem cutForm_follows (c : gates.Builder) (l : Slice (Wire × Wire)) (a : Option Wire) (r : Usize × Usize) {l' a' b b'}
    (h1 : (l.val.mapM (fun p => do pure (← Builder.cut (r.1.val, r.2.val) p.1, ← Builder.cut (r.1.val, r.2.val) p.2)) : Makes _) (.of c) =
      some (l', b))
    (h2 : a.mapM (Builder.cut (r.1.val, r.2.val)) b = some (a', b')) :
    gates.Builder.cut_form c l a r ⦃ f c' => f = form l' a' ∧ IsBuilder c' b' ∧ c'.runs = c.runs ⦄ := by
  unfold gates.Builder.cut_form gates.Builder.cut_form_loop
  apply spec_bind (Pₘ := fun x => x.2.val = l' ∧ IsBuilder x.1 b ∧ x.1.runs = c.runs)
  · refine map_follows _ _ l.val (fun x y t => x.2.val = y ∧ IsBuilder x.1 t ∧ x.1.runs = c.runs) _ _ _ (by simp) h1 ⟨rfl, rfl, rfl⟩ ?_ ?_
    · rintro i it it' ⟨c, v⟩ y t z u hi e hy ⟨rfl, rfl, r0⟩ h
      obtain ⟨x1, t1, e1, h⟩ := run_bind.1 h
      obtain ⟨x2, t2, e2, h⟩ := run_bind.1 h
      cases h
      simp only [gates.Builder.cut_form_loop.body, e, bind_tc_ok]
      step as ⟨w, w0, hw⟩
      have f1 := cut_follows c w r x1 t1 (by rw [← hw] at e1; exact e1)
      step with f1 as ⟨y1, c1, a1, a2, r1⟩
      subst a1 a2
      step as ⟨w', w1, hw'⟩
      have f2 := cut_follows c1 w1 r x2 u (by rw [← hw'] at e2; exact e2)
      step with f2 as ⟨y2, c2, a1, k, r2⟩
      subst a1
      have := l.property
      step as ⟨v', hv⟩
      exact ⟨_, rfl, hv, k, r2.trans (r1.trans r0)⟩
    · rintro it it' ⟨c, v⟩ e h
      simpa [gates.Builder.cut_form_loop.body, e] using h
  · rintro ⟨c1, v⟩ ⟨rfl, rfl, r1⟩
    cases a with
    | none => cases h2; simpa [form_of] using r1
    | some a =>
      obtain ⟨w, t, e, h⟩ := run_bind.1 (show (Builder.cut (r.1.val, r.2.val) a >>= fun x => pure (some x)) _ = _ from h2)
      cases h
      have f := cut_follows c1 a r w _ e
      simp only []
      step with f as ⟨y, c2, hy, k, r2⟩
      exact ⟨hy ▸ (form_of _ _).symm, k, r2.trans r1⟩
theorem keepRun_follows (c : gates.Builder) (l : Slice (Wire × Wire)) (a : Option Wire) (r : Usize × Usize) (s : Usize) {x b}
    (h : keepRun l.val a (r.1.val, r.2.val) s.val (.of c) = some (x, b)) :
    gates.Builder.cut_form c l a r ⦃ f c' => gates.Builder.keep_run c' f s ⦃ y c'' => y = x ∧ IsBuilder c'' b ∧ c''.runs = c.runs ⦄ ⦄ := by
  obtain ⟨l', b1, e1, h⟩ := run_bind.1 h
  obtain ⟨a', b2, e2, h⟩ := run_bind.1 h
  obtain ⟨_, _, e3, h⟩ := run_bind.1 h
  cases e3
  refine spec_mono (cutForm_follows c l a r e1 e2) ?_
  rintro ⟨f, c⟩ ⟨rfl, rfl, r1⟩
  show gates.Builder.keep_run c _ s ⦃ _ ⦄
  rw [run_ite] at h
  unfold gates.Builder.keep_run
  split at h
  · next q =>
    obtain ⟨w, t, e4, h⟩ := run_map.1 h
    cases h
    obtain ⟨-, p, e, k⟩ := on_answers e4
    simp only [of_preparers] at e
    rcases q with q | q
    · simpa [show s = c.slot from UScalar.eq_of_val_eq q, yedoma.seed_engine.program.Program.keep, e] using ⟨k, r1⟩
    · have : s ≥ c.slots := q
      simpa [this, yedoma.seed_engine.program.Program.keep, e] using ⟨k, r1⟩
  · next q =>
    obtain ⟨_, _, e4, h⟩ := run_bind.1 h
    obtain ⟨hs, e4⟩ := run_need.1 e4
    cases e4
    obtain ⟨ws, t, e5, h⟩ := run_bind.1 h
    obtain ⟨p, e6, rfl⟩ := run_on.1 e5
    obtain ⟨v, p', e7, e8⟩ := run_map.1 e6
    cases e8
    obtain ⟨-, e⟩ := run_answers.1 e7
    obtain ⟨w0, _, e9, h⟩ := run_bind.1 h
    obtain ⟨h0, e9⟩ := run_entry.1 e9
    cases e9
    obtain ⟨w1, _, e10, h⟩ := run_bind.1 h
    obtain ⟨h1, e10⟩ := run_entry.1 e10
    cases e10; cases h
    have q1 : ¬ s = c.slot := fun x => q (.inl (congrArg UScalar.val x))
    have q2 : ¬ s ≥ c.slots := fun x => q (.inr x)
    simp only [q1, q2, if_false]
    step as ⟨i, hi⟩
    have : i = word32 (2 ^ s.val) := by
      rw [← word32_of_val i, hi, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]
      simpa [U32.size, U32.numBits] using Nat.pow_lt_pow_right (by decide : 1 < 2) hs
    subst this
    simp only [of_preparers, of_program] at e
    simp only [yedoma.seed_engine.program.Program.keep_in, e, bind_tc_ok]
    have h0 : 0 < v.val.length := h0
    step as ⟨y0, g0⟩
    step as ⟨j, hj⟩
    step as ⟨y1, g1⟩
    simp [g0, g1, hj, IsBuilder, Builder.of, r1]
    exact ⟨rfl, rfl⟩
theorem keepTop_follows (c : gates.Builder) (l : alloc.vec.Vec (Wire × Wire)) (a : Option Wire) :
    Follows (gates.Builder.Insts.YedomaGatesGatesWirePublic.keep_top c l a) (keepTop l.val a (.of c)) Eq IsBuilder := by
  intro w t h
  obtain ⟨_, _, e0, h⟩ := run_bind.1 h
  cases e0
  obtain ⟨all, b1, e1, h⟩ := run_bind.1 h
  obtain ⟨_, _, e2, h⟩ := run_bind.1 h
  cases e2
  obtain ⟨_, _, e3, h⟩ := run_bind.1 h
  obtain ⟨ht, e3⟩ := run_need.1 e3
  cases e3
  obtain ⟨_, _, e4, h⟩ := run_bind.1 h
  cases e4
  unfold gates.Builder.Insts.YedomaGatesGatesWirePublic.keep_top gates.Builder.Insts.YedomaGatesGatesWirePublic.keep_top_loop
  apply spec_bind (Pₘ := fun (p, i, i1, i2, v, i3, i4, v1, v2, g, here, there) =>
    IsBuilder ⟨p, i, i1, i2, v, i3, i4, v1, v2, g⟩ b1 ∧ runs here.val = all.map (·.1) ∧ there.val = all.map (·.2))
  · refine map_follows _ _ _ (fun (p, i, i1, i2, v, i3, i4, v1, v2, g, here, there) y t =>
      v1 = c.runs ∧ IsBuilder ⟨p, i, i1, i2, v, i3, i4, v1, v2, g⟩ t ∧ runs here.val = y.map (·.1) ∧ there.val = y.map (·.2)) _ _ _
      (by simp [Builder.of]) e1 ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_
    · rintro s it it' ⟨p, i, i1, i2, v, i3, i4, _, v2, g, here, there⟩ y t z u hs e hy ⟨rfl, rfl, h1, h2⟩ h
      obtain ⟨⟨x1, x2⟩, t1, e5, h⟩ := run_bind.1 h
      obtain ⟨_, t2, e6, h⟩ := run_bind.1 h
      cases h
      have hs' : s.val < c.runs.val.length := by simpa [Builder.of] using hs
      simp only [gates.Builder.Insts.YedomaGatesGatesWirePublic.keep_top_loop.body, e, bind_tc_ok]
      step as ⟨r, hr⟩
      have f := keepRun_follows ⟨p, i, i1, i2, v, i3, i4, c.runs, v2, g⟩ (alloc.vec.Vec.deref l) a r s (x := (x1, x2)) (b := t1)
        (by simpa [Builder.of, hr] using e5)
      step with f as ⟨f1, c1, f2⟩
      step with f2 as ⟨y1, y2, c2, g1, g0, g2⟩
      cases g1; subst g0
      obtain ⟨-, p2, e7, k⟩ := on_changes e6
      have b1 : here.val.length = s.val := by rw [← hy]; simpa [runs] using congrArg List.length h1
      have b2 : there.val.length = s.val := by rw [← hy, h2]; simp
      have := c.runs.property
      obtain ⟨r1, r2⟩ := r
      step as ⟨here', g3⟩
      step as ⟨there', g4⟩
      simp only [yedoma.seed_engine.program.Program.output, e7, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, g2, k, ?_, by simp [g4, h2]⟩
      simp only [g3, runs, List.map_append] at h1 ⊢
      simp [h1, Builder.of, ← hr]
    · rintro it it' ⟨p, i, i1, i2, v, i3, i4, _, v2, g, here, there⟩ e ⟨rfl, h⟩
      simpa [gates.Builder.Insts.YedomaGatesGatesWirePublic.keep_top_loop.body, e] using h
  · rintro ⟨p, i, i1, i2, v, i3, i4, v1, v2, g, here, there⟩ ⟨rfl, h1, h2⟩
    have := lanes_le
    simp [Builder.of, columnsOf] at ht
    step as ⟨v3, hv⟩
    have k : IsBuilder ⟨p, i, i1, i2, v, i3, i4, v1, v3, g⟩ { Builder.of ⟨p, i, i1, i2, v, i3, i4, v1, v2, g⟩ with
        tops := (Builder.of ⟨p, i, i1, i2, v, i3, i4, v1, v2, g⟩).tops ++ [all.map (·.2)] } := by simp [IsBuilder, Builder.of, hv, columnsOf, h2]
    have hl : here.val.length = all.length := by simpa [runs] using congrArg List.length h1
    split at h
    · next x =>
      cases h
      have : here.len = 1#usize := UScalar.eq_of_val_eq (by simpa using hl)
      simp only [this, if_true]
      step as ⟨y, y1, y2, hy⟩
      refine ⟨?_, k⟩
      obtain ⟨z, e⟩ := List.length_eq_one_iff.1 hl
      simp [e, runs] at h1 hy
      simp [← h1, ← hy]
    · next q =>
      have : ¬ here.len = 1#usize := fun e => by
        obtain ⟨z, e⟩ := List.length_eq_one_iff.1 (hl ▸ (by simpa using congrArg UScalar.val e) : all.length = 1)
        exact q z e
      obtain ⟨p', e, k'⟩ := concat_call (l := alloc.vec.Vec.deref here) (a := w) (b := t) (by
        rw [k, show (alloc.vec.Vec.deref here).val = here.val from by simp, h1]; exact h)
      simpa [this, yedoma.seed_engine.program.Program.concat, e] using k'
end Refine.Yedoma
