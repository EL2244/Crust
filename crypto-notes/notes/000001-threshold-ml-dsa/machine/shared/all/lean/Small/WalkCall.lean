import Small.WalkCallA
/-! Calls and exits. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store
variable {x : Scope} {y : World}

theorem set_self {m : State} {d : Nat} : m.set d (m.reg d) = m := by
  cases m; simp only [State.set, State.reg, State.mk.injEq, and_true, true_and]
  apply Array.ext_getElem?; intro i
  simp only [wr, rd, Array.getElem?_setIfInBounds]
  split
  · rename_i e; subst e; split <;> simp_all
  · rfl
theorem clear_n (E : Num) : E.clear.n = E.n := by simp only [Num.clear]
theorem out_words {E : Env} {k : Nat} {vs : List Nat} {s : Ir.St} {r : Events × Bool × Ir.St} (e : out E k vs s = some r) :
    vs.all (· < 2 ^ 64) = true := by
  simp only [out, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq] at e
  obtain ⟨_, g, -⟩ := e
  exact g.2.2.1
theorem hook_words {E : Env} {d : Dom} {k : Nat} {vs : List Nat} {s : Ir.St} {r : Events × Bool × Ir.St} (e : hook E d k vs s = some r) :
    vs.all (· < 2 ^ 64) = true := by
  simp only [hook, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq] at e
  obtain ⟨_, g, -⟩ := e
  exact g.2.1
/-- The call instruction, after the move of the frame pointer. -/
theorem call_step (ok : x.Ok) {g : Info} {s : Ir.St} {m m2 : State} {pc n off : Nat} (b : Base x s m)
    (d : Dec x.c x.m0 pc (.call (if x.c.T.pushes then some x.c.T.sp else none) (.imm off)) n) (hl : pc + n ≤ x.c.I.bytes.length)
    (ht : target (pc + n) off = g.at_) (hg : g.at_ < 2 ^ 32) (ip : m2.ip = x.c.P.code + pc) (hm : m2.mem = m.mem) (hd : m2.done = m.done)
    (hs : Sized m2) (hf : m2.reg x.c.T.fp = x.fp + x.frame) (ho : ∀ r, r ≠ x.c.T.fp → m2.reg r = m.reg r)
    (hp : x.c.T.pushes = true → x.c.rights.stack.1 + 8 ≤ x.spb) :
    ∃ m3, Steps x.N 1 m2 [.leak ((x.c.P.code + pc) :: if x.c.T.pushes then [x.spb - 8, x.c.P.code + (pc + n)] else [])] m3 ∧
      Called x g (x.c.P.code + (pc + n)) m m3 := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := ok.T.regs
  have sp := ok.spb
  have st := ok.lay.stack
  have sz := ok.lay.size
  have wk := ok.work.2
  have fx : Fixed x.c x.m0 m2 := fun a k => hm ▸ b.fixed a k
  have to : (x.c.P.code + (pc + n) + off % 2 ^ (8 * 8)) % 2 ^ 64 = x.c.P.code + g.at_ := by unfold target at ht; omega
  have s2 : m2.reg x.c.T.sp = x.spb := (ho _ t1).trans b.regs.2.2
  cases j : x.c.T.pushes
  · have o : x.c.over = 0 := by simp [Call.over, j]
    rw [j] at d
    have rs := fun r => reg_set (m := m2) (d := 30) (v := x.c.P.code + (pc + n)) (r := r) hs.1 (by decide)
    refine ⟨{ m2.set 30 (x.c.P.code + (pc + n)) with ip := x.c.P.code + g.at_ }, d.step ok.covers ip fx (by rw [← to]; rfl) (.inr (.inl rfl)),
      rfl, ⟨hs.set (low_fits (by omega)), ((rs _).trans (if_neg (by omega))).trans hf, ((rs _).trans (if_neg t4)).trans (by rw [s2, o]; rfl)⟩,
      fun r i _ k => ((rs r).trans (if_neg fun e : r = 30 => i (e ▸ List.mem_append_left _ (t7 j)))).trans (ho r k),
      ⟨by rw [j]; exact (rs 30).trans (if_pos rfl), by omega⟩, by omega, hd, congrArg _ hm, fun a _ => congrArg (rd · a) hm⟩
  · have o : x.c.over = 8 := if_pos j
    have dp : x.c.rights.stack.1 + 8 ≤ x.spb := hp j
    rw [j] at d
    have rs := fun r => reg_set (m := m2) (d := x.c.T.sp) (v := x.spb - 8) (r := r) hs.1 (by omega)
    refine ⟨{ m2.set x.c.T.sp (x.spb - 8) with mem := store m2.mem (x.spb - 8) (x.c.P.code + (pc + n)) 8, ip := x.c.P.code + g.at_ },
      d.step ok.covers ip fx ?_ (.inr (.inl rfl)), rfl, ⟨hs.set (low_fits (by omega)), ((rs _).trans (if_neg t1.symm)).trans hf,
      (rs _).trans (by rw [if_pos rfl, o])⟩, fun r _ i k => ((rs r).trans (if_neg i)).trans (ho r k), ⟨?_, by omega⟩, by omega, hd,
      size_store.trans (congrArg _ hm), fun a k => (rd_store_out (by omega)).trans (congrArg (rd · a) hm)⟩
    · have g : State.reg { m2 with ip := x.c.P.code + (pc + n) } x.c.T.sp = x.spb := s2
      simp only [Mop.run, Src.val, if_true, Option.bind_eq_bind, Option.bind_some, pushed, g,
        inside_stack (c := x.c) (a := x.spb - 8) (k := 8) (by omega) (by omega), show 8 ≤ x.spb by omega, and_self, to]; rfl
    · rw [j, if_pos rfl, o]
      show load (store _ _ _ 8) _ 8 = _
      rw [load_store (by rw [hm, b.size]; omega)]; omega
theorem walks_call (ok : x.Ok) (hy : Callees x y) (f : Nat) (args : List Opd) (dst : Option Nat) : Walked x y (.call f args dst) := by
  intro p0 q0 f0 k E s s' m t z hc hE h e r
  rw [walk, live_eq hE] at e
  refine pre_sim ok hc h e fun _ E1 p1 m1 g' c' hc hE h e => ?_
  obtain ⟨i, k1, off, n, l, k2, a1, ⟨b1, b2, b3, b4, b5, b6⟩, a3, a4, a5, a6, a7, rfl, rfl, rfl⟩ := callStep_eq e
  have c1 := hc.adv (k := k1)
  rw [a4] at c1
  have fr := ok.frame
  have wk := ok.work.1
  obtain ⟨ls, m2, u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := shifts_sound ok hc a3 h.1.1.regs.1 h.1.1.fixed h.2
  obtain ⟨m3, t3, cd⟩ := call_step ok h.1.1 c1.1 c1.2.le a6 a7 u3 u4 u5 u6 (by rw [u7, h.1.1.regs.2.1]; show (_ + x.frame) % _ = _; omega) u8
    fun j => by have := ok.stack; simp only [Scope.spb, over, j, if_true] at b6 ⊢; omega
  generalize (adv p1.pc k1 p1.L).1 = pc at *
  have go : ∀ {far s1 u v}, s1.mem = s.mem ∧ s1.read = s.read ∧ s1.write = s.write ∧ s1.done = s.done →
      (args.map (·.val s)).all (· < 2 ^ 64) = true →
      Runs x.c x.N x.Fin x.m0 i (x.cal f) far (args.map (·.val s)) (x.fp + x.frame) s1 t z v u →
      (z = true → far = true ∧ s1 = s ∧ s' = u) →
      (z = false → ∃ s2 : Ir.St, (s2.var = s.var ∧ s2.read = s.read ∧ s2.write = s.write ∧ s2.mem = u.mem ∧ s2.done = u.done) ∧
        s' = s2.setO dst (v.getD 0) ∧ (dst.isSome = true → v.isSome = true)) →
      Sim x m1 (i.cost + 5) t ((plain p1.pc k1 p1.L).seq ((callFrag x.F f pc n).seq (plain (pc + n) k2 l))) z s'
        ⟨some (E1.after dst), (adv (pc + n) k2 l).1, (adv (pc + n) k2 l).2, p1.H⟩ := by
    intro far s1 u v hs hv run hz hz'
    obtain ⟨e1, e2, e3⟩ := cd.enters ok h.1 b1 b3 hv b5 b6 hs
    obtain ⟨n4, w4, m4, d1, d2, d3⟩ := run _ _ x.ra m3 e1 fun _ => ⟨e2, e3⟩
    cases z
    · simp only [Bool.false_and, Bool.false_eq_true, if_false, forall_const] at d3
      obtain ⟨lv, ⟨fp4, res⟩, tn⟩ := d3
      obtain ⟨s2, hu, rfl, hd⟩ := hz' rfl
      have fx : Fixed x.c x.m0 m4 := (cd.back_inv ok h.1 ⟨hs.2.1, hs.2.2.1⟩ lv (m3 := m4.set x.c.T.fp x.fp)
        ⟨rfl, rfl, lv.regs.1.set (low_fits (by omega)), by rw [reg_set lv.regs.1.1 (by have := ok.T.regs; omega), if_pos rfl],
          fun r g => by rw [reg_set lv.regs.1.1 (by have := ok.T.regs; omega), if_neg g]⟩ hu).1.fixed
      obtain ⟨ls', m5, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := shifts_sound ok c1.2 a5 lv.regs.1 fx lv.ip
      have i5 := cd.back_inv ok h.1 ⟨hs.2.1, hs.2.2.1⟩ lv ⟨v4, v5, v6, by rw [v7, fp4]; show (_ + (_ - x.frame)) % _ = _; omega, v8⟩ hu
      refine ⟨k1 + (1 + (n4 + k2)), _, m5, by omega, .inl (u2.trans (t3.trans (d2.steps.trans v2))), fun ex j =>
        ((u9 ex _).trans (.put _ ((tn ex _).trans (v9 ex j)))).cast (by simp) rfl, _, rfl, ?_, v3⟩
      cases dst with
      | none => exact i5
      | some d =>
        obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.1 (hd rfl)
        have r0 : m5.reg 0 = w := (v8 0 ok.T.regs.2.2.2.2.2.1.symm).trans (res w rfl (b2 rfl))
        obtain ⟨b, val, y⟩ := i5
        have := y.new (y := d) (d := 0) (v := w) b.regs.1.1 (by decide) (Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (· + 4) (clear_n E1))) (by omega))
        rw [← r0, set_self] at this
        exact ⟨b.var _ _, _, r0 ▸ this⟩
    · obtain ⟨rfl, rfl, rfl⟩ := hz rfl
      simp only [Bool.and_self, if_true] at d3
      exact ⟨k1 + (1 + n4), _, m4, by omega, u2.ends (t3.ends d2), fun ex j => ((u9 ex _).trans (.put _ (d3.2 ex _))).cast (by simp) rfl,
        cd.far ok h.1.1 d3.1⟩
  simp only [World.exec, Ir.exec] at r
  split at r
  · rename_i q hq
    split at r
    case isFalse => cases r
    rename_i j
    split at r <;> cases r
    rename_i u hu
    exact go (s1 := { s with var := Ir.bind q.ps (args.map (·.val s)) }) (u := u) ⟨rfl, rfl, rfl, rfl⟩ j.2 (hy.proc f q i hq a1 _ _ _ _ _ _ j.1 rfl hu) nofun
      fun _ => ⟨{ s with mem := u.mem, done := u.done }, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩
  · rename_i d j hq
    split at r
    case isFalse => cases r
    subst dst
    have kp := hook_keeps r
    exact go ⟨rfl, rfl, rfl, rfl⟩ (hook_words r) (hy.hook f d j i hq a1 _ _ _ _ r) (fun _ => ⟨rfl, rfl, rfl⟩)
      fun _ => ⟨s', ⟨kp.1, kp.2.1, kp.2.2, rfl, rfl⟩, rfl, nofun⟩
  · rename_i j hq
    split at r
    case isFalse => cases r
    subst dst
    have kp := out_keeps r
    exact go ⟨rfl, rfl, rfl, rfl⟩ (out_words r) (hy.out f j i hq a1 _ _ _ _ r) (fun _ => ⟨rfl, rfl, rfl⟩)
      fun _ => ⟨s', ⟨kp.1, kp.2.1, kp.2.2, rfl, rfl⟩, rfl, nofun⟩
  · cases r
theorem walks_exit (ok : x.Ok) : Walked x y .exit := by
  intro p q f k E s s' m t b hc hE h e r
  cases r
  rw [walk, live_eq hE] at e
  refine pre_sim ok hc h e fun _ E1 p1 m1 g c hc _ h e => ?_
  simp only [exitStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨q1, f1⟩, a, b⟩ := e
  cases b
  obtain ⟨n, ls, m', b1, b2, b3, -, -, b6⟩ := leave_sound ok hc h.1.1 h.2 a
  exact ⟨n, _, m', b1, .inl b2, fun ex _ => b6 ex _, b3⟩

end Small
