import Small.LowR
/-! Simple statements. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe}

theorem Known.left {a b : Stmt} (h : Known G (.seq a b)) : Known G a := by
  exact ⟨fun q p => h.calls q (List.mem_append_left _ p), fun q p => h.hooks q (List.mem_append_left _ p),
    fun q p => h.tabs q (List.mem_append_left _ p), fun p => h.outs (by simp [Stmt.speaks, p])⟩
theorem Known.right {a b : Stmt} (h : Known G (.seq a b)) : Known G b := by
  exact ⟨fun q p => h.calls q (List.mem_append_right _ p), fun q p => h.hooks q (List.mem_append_right _ p),
    fun q p => h.tabs q (List.mem_append_right _ p), fun p => h.outs (by simp [Stmt.speaks, p])⟩
theorem claim_skip  : Claim G (.skip) := by
  intro x n code f h hk dep d bl ρ m s t r hf hr hs hb
  cases h
  obtain ⟨rfl, rfl⟩ := hb
  exact .last exec_skip rfl rfl hr .refl fun _ => .refl _
theorem claim_stop  : Claim G (.stop) := by
  intro x n code f h hk dep d bl ρ m s t r hf hr hs hb
  simp only [lowC] at h
  split at h <;> cases h
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨[], true, s, by rw [Ir.exec], rfl, rfl, ‹_›, fun _ => .refl _⟩
theorem claim_seq {a b : Stmt} (ha : Claim G a) (hc : Claim G b) : Claim G (.seq a b) := by
  intro x n code f h hk dep d bl ρ m s t r hf hr hs hb
  simp only [lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨p, f1, h1, q, f2, h2, rfl, rfl⟩ := h
  obtain ⟨t1, r1, b1, b2⟩ := hb
  obtain ⟨u, b, s1, e1, nl, k⟩ := ha x n p f1 h1 hk.left dep d bl ρ m s t1 r1 hf.left hr (fun p => hs (by simp [scalars, p])) b1
  cases r1 with
  | none =>
    obtain ⟨rfl, rfl⟩ := b2
    obtain ⟨rfl, k2, k3⟩ := k
    exact ⟨u, true, s1, exec_exit e1, nl, rfl, k2, fun κ => k3 _⟩
  | some z =>
    obtain ⟨m1, k1⟩ := z
    obtain ⟨t2, b2, rfl⟩ := b2
    obtain ⟨rfl, rfl, k3, k4, k5⟩ := k
    exact (hc x n q f2 h2 hk.right dep d bl ρ m1 s1 t2 r hf.right k3 (fun p => (hs (by simp [scalars, p])).keeps k4.write) b2).after
      e1 nl k4 fun κ => k5 _
theorem claim_set (hG : G.Ok) (y : Nat) (e : Expr) : Claim G (.set y e) := by
  intro x n code f h hk dep d bl ρ m s t r hf hr hs hb
  simp only [lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨p, o, n1, f1, h1, q, h2, rfl, rfl⟩ := h
  obtain ⟨v, ev, rfl, rfl⟩ := hb
  obtain ⟨-, -, x1, u, s1, e1, k1, v1, w1⟩ := lowE_sound (enter := run G.E dep) (frame := x.frame) hr.dyn.1 e h1 (Nat.le_refl _) (hr.view hG)
    (only_true _) (hr.tabs hG hk (by simp [Stmt.exprs])) ev
  simp only [Bool.false_eq_true, if_false, Nat.add_zero] at v1
  subst v1
  obtain ⟨s2, e2, d2, r2, k2⟩ := assign_sound (fp := d.fp) (hr.same k1 (Nat.le_refl _)) h2 x1
  exact (Follows.plain e1 rfl k1 (Nat.le_refl _) (fun κ => Words.run_turns w1 _) (g := fun k => pure k)
    (.last e2 rfl (d2.trans k1.done) r2 k2 fun _ => k1.done ▸ .refl _)).cast (List.append_nil _)
theorem claim_put (hG : G.Ok) (a : Nat) (i e : Expr) : Claim G (.put a i e) := by
  intro x n code f h hk dep d bl ρ m s t r hf hr hs hb
  simp only [lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨c, hc, _, hg, p, o, n1, f1, h1, q, o2, n2, f2, h2, rfl, rfl⟩ := h
  have hg := guard_some hg
  obtain ⟨j, v, t1, ⟨ej, rfl⟩, ev, hj, rfl, rfl⟩ := hb
  obtain ⟨l1, b1, -, u1, s1, e1, k1, v1, w1⟩ := lowE_sound (enter := run G.E dep) (frame := x.frame) hr.dyn.1 i h1 (Nat.le_refl _) (hr.view hG)
    (only_true _) (hr.tabs hG hk (by simp [Stmt.exprs])) ej
  have r1 := hr.same k1 (Nat.le_refl _)
  obtain ⟨l2, b2, x2, u2, s2, e2, k2, v2, w2⟩ := lowE_sound (enter := run G.E dep) (frame := x.frame) hr.dyn.1 e h2 l1 (r1.view hG)
    (only_true _) (r1.tabs hG hk (by simp [Stmt.exprs])) ev
  simp only [if_true, Bool.false_eq_true, if_false, Nat.add_zero] at v1 v2
  have r2 := r1.same k2 l1
  obtain ⟨a1, -, a2, -⟩ := r2.arr a c hc
  rw [hg.1] at a2
  have x2 := Nat.lt_of_lt_of_le x2 (fits_lim hg.2)
  rw [← k2.opd b1] at v1
  have lt := (r2.mem.ends hG)
  have i0 := (r2.mem.put (fp := d.fp) hG a2 hj x2).1
  obtain ⟨z, hz, -, z2⟩ := inside_iff.1 i0
  have z3 := lt z (List.mem_append_right _ hz)
  rcases hp : place G.C.both (c.base) (c.disp) (sh (x.h.arr a).w) o (split i) (n2) with ⟨pp, pr, pn⟩
  dsimp only
  obtain ⟨l3, q1, -, -, s3, e3, k3, q3⟩ := place_sound (E := G.E) (enter := run G.E dep) (frame := x.frame) (fp := d.fp) (s := s2) hp
    (fun y hy => by have := a1.low.1 y hy; omega) (b1.mono l2) (by rw [a1.at_, v1]; omega)
  rw [a1.at_, v1] at q3
  have r3 := r2.same k3 (by omega)
  obtain ⟨i1, m1, fr⟩ := r3.mem.put (fp := d.fp) hG a2 hj x2
  have e4 := exec_put (E := G.E) (enter := run G.E dep) (frame := x.frame) (o := o2) (q3 ▸ i1)
  rw [q3, k3.opd b2, v2] at e4
  have dn := k3.done.trans (k2.done.trans k1.done)
  refine Follows.plain e1 rfl k1 (Nat.le_refl _) (fun κ => Words.shown_turns w1 j _) (g := fun k κ => f2.run d fun _ => .put [_] (κ k)) ?_
  refine (Follows.plain e2 rfl k2 l1 (fun κ => Words.run_turns w2 _) (g := fun k κ => .put [_] (κ k)) ?_).cast (List.append_nil _)
  refine Follows.plain (u0 := []) (t0 := []) (g := fun k κ => .put [_] (κ k)) e3 rfl k3 (by omega) (fun κ => .refl _) ?_
  exact .last e4 rfl dn (r3.update m1 (fun _ _ => rfl) rfl r3.vars) ⟨fr, rfl, fun _ _ => rfl⟩ fun κ => dn ▸ Turns.put_one _ _
theorem claim_ite (hG : G.Ok) (c : Expr) {a b : Stmt} (ha : Claim G a) (hc : Claim G b) : Claim G (.ite c a b) := by
  intro x n code f h hk dep d bl ρ m s t r hf hr hs hb
  simp only [lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨pa, fa, h1, pb, fb, h2, p, k, o1, o2, w, h3, rfl, rfl⟩ := h
  obtain ⟨v, t1, t2, ⟨ev, rfl⟩, hb, rfl⟩ := hb
  obtain ⟨u, s1, e1, k1, x1, x2, ho, w1⟩ := lowT_sound (enter := run G.E dep) (frame := x.frame) hr.dyn.1 h3 (Nat.le_refl _) (hr.view hG)
    (only_true _) (hr.tabs hG hk (by simp [Stmt.exprs])) ev
  have r1 := hr.same k1 (Nat.le_refl _)
  have ks : Known G (.seq a b) := ⟨hk.calls, hk.hooks, fun e he => hk.tabs e (List.mem_cons_of_mem _ he), hk.outs⟩
  have fs : Fit G dep (d.fp + x.frame) (.seq pa pb) := hf.right
  have br : ∀ {y : Code} {g : Nat → K Nat} (z : Bool), z = decide (v ≠ 0) → (y = if z then pa else pb) → Follows G x n dep d bl ρ y g s1 t2 r →
      Follows G x n dep d bl ρ (.ite k o1 o2 pa pb) (fun k κ => .put [bit z] (g k κ)) s1 t2 r := fun z hz hy ⟨u2, b, s2, e2, nl, k⟩ => by
    refine ⟨.leak [bit z] :: u2, b, s2, ?_, nl, ?_⟩
    · rw [Ir.exec, if_pos ⟨x1, x2⟩]
      simp only [ho, ← hz]
      cases z <;> simp only [hy, Bool.false_eq_true, if_false, if_true] at e2 ⊢ <;> rw [e2] <;> rfl
    · match r, k with
      | some _, ⟨k1, k2, k3, k4, k5⟩ => exact ⟨k1, k2, k3, k4, fun κ => (k5 κ).put _⟩
      | none, ⟨k1, k2, k3⟩ => exact ⟨k1, k2, fun κ => (k3 κ).put _⟩
  rw [← k1.done] at hb
  by_cases z : v = 0
  · rw [if_pos z] at hb
    refine Follows.plain e1 rfl k1 (Nat.le_refl _) (fun κ => ?_) (br false (by simp [z]) rfl
      (hc x n pb fb h2 ks.right dep d bl ρ m s1 t2 r fs.right r1 (fun p => (hs (by simp [scalars, p])).keeps k1.write) hb))
    have := Words.shown_turns w1 v fun a => (if a = 0 then do K.put [0]; fb d s.done else do K.put [1]; fa d s.done : K Nat) κ
    rw [if_pos z] at this; exact this
  · rw [if_neg z] at hb
    refine Follows.plain e1 rfl k1 (Nat.le_refl _) (fun κ => ?_) (br true (by simp [z]) rfl
      (ha x n pa fa h1 ks.left dep d bl ρ m s1 t2 r fs.left r1 (fun p => (hs (by simp [scalars, p])).keeps k1.write) hb))
    have := Words.shown_turns w1 v fun a => (if a = 0 then do K.put [0]; fb d s.done else do K.put [1]; fa d s.done : K Nat) κ
    rw [if_neg z] at this; exact this

end Small
