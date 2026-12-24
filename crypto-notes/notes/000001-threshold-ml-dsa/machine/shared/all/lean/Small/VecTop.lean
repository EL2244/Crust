import Small.VecLoop
import Small.VecSpan
import Small.LowT
/-! Procedures with loops in lanes. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir
variable {C : Cfg} {x : Ctx} {n : Nat} {d : Dyn} {E : Env} {enter : Fn → Nat → Ir.St → Out} {frame : Nat} {v0 : Lang.St} {σ0 : Ir.St}

theorem only_reads {live : Nat → Prop} (e : Expr) : (∀ y ∈ readsE e, live y) → e.only live := by
  induction e with
  | var y => exact fun h => h y List.mem_cons_self
  | get _ _ ih | tab _ _ ih | low _ _ ih | fit _ _ ih => exact ih
  | bin _ _ a b iha ihb => exact fun h => ⟨iha fun y hy => h y (List.mem_append_left _ hy), ihb fun y hy => h y (List.mem_append_right _ hy)⟩
  | sel c a b ihc iha ihb =>
    exact fun h => ⟨ihc fun y hy => h y (by simp [readsE, hy]), iha fun y hy => h y (by simp [readsE, hy]), ihb fun y hy => h y (by simp [readsE, hy])⟩
  | _ => exact fun _ => trivial
/-- A scalar expression between the loops. -/
theorem scalar_sound (hb : d.base = E.base) (B : Base x n d v0 σ0) {dead e p o n' f v σ val} (h : lowE C x false e n = some (p, o, n', f))
    (hr : (readsE e).all (!dead.contains ·) = true) (ht : ∀ T ∈ e.tables, TabAt C d.base σ0 T) (hT : Top x n d v0 σ0 dead v σ)
    (he : e.eval v = some val) : val < (e.width x.h).lim ∧ ∃ t σ', exec E enter d.fp frame p σ = some (t, false, σ') ∧
      Top x n d v0 σ0 dead v σ' ∧ o.val σ' = val ∧ noLeak t = [] ∧ ∀ κ, Turns (f.run d κ) [.leak (e.leak v)] t (κ ()) := by
  obtain ⟨_, _, a, u, σ', b, c, g, k⟩ := lowE_sound (enter := enter) (frame := frame) hb e h (Nat.le_refl _) (hT.view B)
    (only_reads e fun y hy => by simpa using List.all_eq_true.1 hr y hy) (fun T p off q => hT.holds B (ht T p off q)) he
  exact ⟨a, _, σ', b, hT.same B.view.low c, g, noLeak_leaks u, Words.run_turns k⟩

theorem vecTop_sound (hb : d.base = E.base) (B : Base x n d v0 σ0) (c : Stmt) : ∀ {dead p dead' f v σ v' u},
    vecTop C x n c dead = some (p, dead', f) → (∀ e ∈ c.exprs, ∀ T ∈ e.tables, TabAt C d.base σ0 T) → Top x n d v0 σ0 dead v σ →
    prun c v = some (v', u) → ∃ t σ', exec E enter d.fp frame p σ = some (t, false, σ') ∧ Top x n d v0 σ0 dead' v' σ' ∧ noLeak t = [] ∧
      ∀ κ, Turns (f d κ) (u.map .leak) t (κ ()) := by
  induction c with
  | skip => intro dead p dead' f v σ v' u h _ hT hr; cases h; cases hr; exact ⟨[], σ, exec_skip, hT, rfl, fun _ => .refl _⟩
  | seq a b iha ihb =>
    intro dead p dead' f v σ v' u h ht hT hr
    simp only [vecTop, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, d1, f1⟩, h1, ⟨p2, d2, f2⟩, h2, rfl, rfl, rfl⟩ := h
    simp only [prun, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hr
    obtain ⟨⟨v1, u1⟩, r1, ⟨v2, u2⟩, r2, rfl, rfl⟩ := hr
    obtain ⟨t1, σ1, a1, a2, a3, a4⟩ := iha h1 (fun e he => ht e (List.mem_append_left _ he)) hT r1
    obtain ⟨t2, σ2, b1, b2, b3, b4⟩ := ihb h2 (fun e he => ht e (List.mem_append_right _ he)) a2 r2
    exact ⟨_, σ2, exec_seq a1 b1, b2, by rw [noLeak_append, a3, b3]; rfl, fun κ => ((a4 _).trans (b4 κ)).cast List.map_append.symm rfl⟩
  | set y e =>
    intro dead p dead' f v σ v' u h ht hT hr
    simp only [vecTop, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
    obtain ⟨_, hw, ⟨p1, o, n1, f1⟩, h1, q, h2, h⟩ := h
    split at hw <;> cases hw
    rename_i hw
    cases h
    simp only [assign, Option.ite_none_right_eq_some, Option.some.injEq] at h2
    obtain ⟨⟨hy, hb'⟩, rfl⟩ := h2
    simp only [prun, Option.map_eq_some_iff, Prod.mk.injEq] at hr
    obtain ⟨val, he, rfl, rfl⟩ := hr
    obtain ⟨a0, t, σ1, a1, a2, a3, a4, a5⟩ := scalar_sound (enter := enter) (frame := frame) hb B h1 hw (ht e List.mem_cons_self) hT he
    refine ⟨_, _, exec_seq a1 (exec_mov _ _), ⟨fun z p q => ?_, fun z p q => (var_set_ne _ _ (by omega)).trans (a2.other z p q),
      ⟨a2.scr.size, a2.scr.mem, a2.scr.read, a2.scr.write, a2.scr.done⟩, a2.arrs.1, size_wr.trans a2.arrs.2⟩,
      by rw [List.append_nil]; exact a4, fun κ => (a5 κ).cast rfl (List.append_nil _).symm⟩
    by_cases hz : z = y
    · subst hz
      rw [var_set_same, a3, var_set, if_pos ⟨rfl, by rw [a2.arrs.2]; exact q⟩]
      exact ⟨rfl, Nat.lt_of_lt_of_le a0 (by rw [lim_eq, lim_eq]; exact Nat.pow_le_pow_right (by omega) hb')⟩
    · rw [var_set_ne _ _ (by omega), var_set, if_neg fun e => hz e.1]
      exact a2.vars z (fun k => p (List.mem_filter.2 ⟨k, by simpa using hz⟩)) q
  | «for» i lo hi body _ =>
    intro dead p dead' f v σ v' u h ht hT hr
    cases lo <;> cases hi <;> simp only [vecTop, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, reduceCtorEq] at h
    obtain ⟨⟨p1, f1⟩, h1, h⟩ := h
    cases h
    exact vecLoop_sound hb B h1 (fun e he => ht e (by simp [Stmt.exprs, he])) hT hr
  | _ => intro dead p dead' f v σ v' u h; simp [vecTop] at h

theorem paramAcc_low (l : List Arr) : ∀ (v a : Nat) (c : Acc), (paramAcc l v).1[a]? = some c → (∀ y ∈ c.base, v ≤ y) ∧ ∀ y, c.len = .var y → v ≤ y := by
  induction l with
  | nil => intro v a c h; cases h
  | cons p l ih =>
    intro v a c h
    unfold paramAcc at h
    split at h <;> cases a with
    | zero => cases h; exact ⟨fun y hy => by cases hy; omega, fun y hy => by cases hy <;> omega⟩
    | succ a => exact ⟨fun y hy => by have := (ih _ a c h).1 y hy; omega, fun y hy => by have := (ih _ a c h).2 y hy; omega⟩

theorem zero_sound {fp off len : Nat} (s : Ir.St) : ∃ M : Array Nat, exec E enter fp frame (.zero off len) s =
    some ([], false, { s with mem := M, write := (fp + off, len) :: s.write }) ∧ M.size = s.mem.size ∧
    ∀ a, ¬(fp + off ≤ a ∧ a < fp + off + len) → rd M a = rd s.mem a :=
  ⟨_, by rw [Ir.exec], size_zeroed, fun a k => by rw [rd_zeroed, if_neg k]⟩

theorem lowVec_sound {p : Proc} {q g} (h : lowVec C p = some (q, g)) : VecOk C p q g := by
  simp only [lowVec, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
  obtain ⟨_, hw, gap, _, ⟨b, dead, f⟩, h1, _, hw', ⟨r, o, n1, f'⟩, h2, h⟩ := h
  split at hw <;> cases hw
  split at hw' <;> cases hw'
  rename_i hw hw'
  cases h
  refine ⟨List.isEmpty_iff.1 hw.2, rfl, Nat.le_add_right _ _, fun E enter d ρ m s k t r hb hv hm ht hs hs' ha hB => ?_⟩
  obtain ⟨m', u, e1, e2, rfl, rfl⟩ := big_prun _ hw.1 hB
  refine ⟨m', rfl, e2, fun v he => ?_⟩
  dsimp only at h1 h2 hw' hv hs ha ⊢
  obtain ⟨M, z1, z2, z3⟩ := zero_sound (E := E) (enter := enter) (frame := gap + 16) (fp := d.fp) (off := gap) (len := 16) s
  have B : Base ⟨p.head, 1, (paramAcc p.head.params (1 + p.head.vars.length)).1, gap, gap + 16, false⟩
      (paramAcc p.head.params (1 + p.head.vars.length)).2.2 d (ρ.view m) s :=
    ⟨hv, fun a c e => paramAcc_low _ _ a c e, fun r hr => by simpa using ha r hr, by show d.fp + gap + 16 ≤ _; omega, hs'⟩
  obtain ⟨t1, σ1, a1, a2, a3, a4⟩ := vecTop_sound (enter := enter) (frame := gap + 16) hb B p.body h1
    (fun e he T hT => ht T (List.mem_flatMap.2 ⟨e, List.mem_cons_of_mem _ he, hT⟩))
    (σ := { s with mem := M, write := (d.fp + gap, 16) :: s.write })
    ⟨fun y _ q => hv.vars y trivial q, fun _ _ _ => rfl, ⟨z2, z3, rfl, rfl, rfl⟩, rfl, hm⟩ e1
  obtain ⟨b0, t2, σ2, b1, b2, b3, b4, b5⟩ := scalar_sound (enter := enter) (frame := gap + 16) hb B h2 hw'
    (fun T hT => ht T (List.mem_flatMap.2 ⟨_, List.mem_cons_self, hT⟩)) a2 he
  exact ⟨b0, _, σ2, exec_seq z1 (exec_seq a1 b1), b3, b2.scr.done, b2.scr.size,
    fun a k => b2.scr.mem a (by show ¬(d.fp + gap ≤ a ∧ a < d.fp + gap + 16); omega),
    by rw [List.nil_append, noLeak_append, a3, b4, noLeak_leaks]; rfl, fun κ => (a4 _).trans (b5 κ)⟩
/-- The code in lanes is sound. -/
theorem _root_.Small.lanes_sound (C : Cfg) (names : List Nat) : (C.lanes names).Sound := fun p q g h => by
  simp only [Cfg.lanes, Option.ite_none_right_eq_some, Option.or_eq_some_iff] at h
  exact h.2.imp (lowVec_sound (C := C)) fun k => k.2.elim lowMap_sound fun k => lowSpan_sound k.2

end Small.Vec
