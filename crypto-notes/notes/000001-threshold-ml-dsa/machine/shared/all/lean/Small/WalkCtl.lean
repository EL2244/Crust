import Small.WalkReal
import Small.WalkStep
import Small.WalkZero
/-! The claim for a piece of code, and what is known of callees. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store

/-- The rest of the setting: oracle, callees, their table, and the run of procedures. -/
structure World where
  O : Oracle
  P : Nat → Option Callee
  tbl : Nat → Option Info
  enter : Fn → Nat → Ir.St → Out
variable (x : Scope) (y : World)
@[reducible] def World.exec (c : Code) (s : Ir.St) : Out := Ir.exec (x.c.env y.O y.P) y.enter x.fp x.frame c s
def Walked (c : Code) : Prop :=
  ∀ {p q : Pos} {f : Frag} {k : Nat} {E : Num} {s s' : Ir.St} {m : State} {t : Events} {b : Bool}, Chain x.c x.m0 p.pc p.L → p.E = some E →
    At x E p.pc s m → walk x.F y.tbl x.me c p = some (q, f, k) → y.exec x c s = some (t, b, s') → Sim x m k t f b s' q
structure Callees : Prop where
  proc : ∀ f q i, y.P f = some (.proc q) → y.tbl f = some i → ∀ vs fp s t b s', vs.length = q.ps.length → s.var = Ir.bind q.ps vs →
    y.enter q fp s = some (t, b, s') → Runs x.c x.N x.Fin x.m0 i (x.cal f) false vs fp s t b (some (q.res.val s')) s'
  out : ∀ f k i, y.P f = some (.out k) → y.tbl f = some i → ∀ vs fp s r, out (x.c.env y.O y.P) k vs s = some r →
    Runs x.c x.N x.Fin x.m0 i (x.cal f) true vs fp s r.1 r.2.1 none r.2.2
  hook : ∀ f d k i, y.P f = some (.hook d k) → y.tbl f = some i → ∀ vs fp s r, hook (x.c.env y.O y.P) d k vs s = some r →
    Runs x.c x.N x.Fin x.m0 i (x.cal f) true vs fp s r.1 r.2.1 none r.2.2

variable {x y}
/-- A jump whose target is in the binary. -/
theorem jump_to (ok : x.Ok) {pc off t : Nat} (e : target pc off = t) (ht : t ≤ x.c.I.bytes.length) :
    (x.c.P.code + pc + off) % 2 ^ 64 = x.c.P.code + t := by
  have := ok.work.2
  unfold target at e; omega
theorem andThen_eq {u : Out} {v : Ir.St → Out} {t : Events} {b : Bool} {s' : Ir.St} (r : u.andThen v = some (t, b, s')) :
    (b = true ∧ u = some (t, true, s')) ∨ ∃ t1 s1 t2, u = some (t1, false, s1) ∧ v s1 = some (t2, b, s') ∧ t = t1 ++ t2 := by
  unfold Out.andThen at r
  split at r
  · obtain ⟨⟨t2, b2, s2⟩, a, c⟩ := Option.map_eq_some_iff.1 r
    cases c; exact .inr ⟨_, _, t2, rfl, a, rfl⟩
  · rename_i h
    cases b
    · exact (h _ _ r).elim
    · exact .inl ⟨rfl, r⟩
theorem walks_skip : Walked x y .skip := by
  intro p q f k E s s' m t b _ hE h e r
  cases e; cases r; exact .nil hE h
theorem walks_seq {a b : Code} (ha : Walked x y a) (hb : Walked x y b) : Walked x y (.seq a b) := by
  intro p q f k E s s' m t z hc hE h e r
  simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨p1, f1, c1⟩, e1, ⟨p2, f2, c2⟩, e2, e3⟩ := e
  cases e3
  rcases andThen_eq (u := y.exec x a s) (v := y.exec x b) r with ⟨rfl, r0⟩ | ⟨t1, s1, t2, r1, r2, rfl⟩
  · exact (ha hc hE h e1 r0).left
  · exact (ha hc hE h e1 r1).seq fun E1 m1 a1 a2 => hb (walk_chain a hc e1) a1 a2 e2 r2
theorem walks_ins (ok : x.Ok) (i : Ins) : Walked x y (.ins i) := by
  intro p q f k E s s' m t b hc hE h e r
  simp only [World.exec, Ir.exec, Option.map_eq_some_iff] at r
  obtain ⟨⟨s1, ws⟩, r, r'⟩ := r
  cases r'
  rw [walk, live_eq hE] at e
  refine pre_sim ok hc h e fun _ E1 p1 m1 g c hc _ h e => ?_
  rcases insStep_eq e with ⟨E', os, _, _, a, b, w, rfl, rfl⟩ | ⟨d, a, rfl, rfl, rfl⟩
  · refine ((real_sim (H := p1.H) ok hc h a b r).seq (t' := []) fun E2 m2 a1 a2 => ?_).cast_t (List.append_nil _)
    cases a1
    rcases carry_eq w with ⟨rfl, rfl, rfl⟩ | ⟨n, d, z, u, v, j, l, rfl, w1, w2, w3, w4, rfl, rfl, rfl⟩
    · exact .nil rfl a2
    · have ch := hc.adv (k := os.length)
      dsimp only at w1
      rw [w1] at ch
      obtain ⟨bs, val, vl⟩ := a2.1.ip (x.c.P.code + ((adv p1.pc os.length p1.L).1 + j)) m2.flag
      have lt : State.reg { m2 with ip := x.c.P.code + ((adv p1.pc os.length p1.L).1 + j) } v < 2 ^ 64 := by
        rw [vl.isReg bs w4]
        simp only [Ins.run] at r
        split at r <;> cases r
        simp only [Opd.val, Ir.St.set, upd, if_true]
        exact Nat.lt_of_lt_of_le load_lt (Nat.pow_le_pow_right (by decide) (by omega))
      have b2 := bs.set ok w3 (low_fits (mod_lt64 (y := State.reg { m2 with ip := x.c.P.code + ((adv p1.pc os.length p1.L).1 + j) } v) (Nat.le_refl 8)))
      exact ⟨1, _, _, Nat.le_refl _, .inl (ch.1.go ok a2.1.1 a2.2 (w := []) rfl b2), fun _ _ => .put_one _ _, _, rfl,
        ⟨⟨b2, val, vl.setB bs.regs.1.1 (ok.okd w3).2.2.2.2.1 vl.has_reg fun g => by rw [← vl.reg bs g]; exact Nat.mod_eq_of_lt lt⟩, rfl⟩⟩
  · refine ⟨0, [], m1, Nat.le_refl _, .inl (.refl _), fun ex j => ?_, _, rfl, fold_sound h.1 a r, h.2⟩
    cases i.loud
    · exact .refl _
    · exact Turns.get_leak (k := fun _ => j ()) _ (.refl _)
theorem walks_zero (ok : x.Ok) (off len : Nat) : Walked x y (.zero off len) := by
  intro p q f k E s s' m t b hc hE h e r
  cases r
  rw [walk, live_eq hE] at e
  refine pre_sim ok hc h e fun _ E1 p1 m1 g c hc _ h e => ?_
  unfold zeroStep at e
  split at e
  · rename_i k u _ z n1 u1 u2 _ k' n2 u3 v n3 o n4 l hL
    split at e <;> cases e
    rename_i j
    obtain ⟨j1, j2, j3, rfl, j5, j6, rfl, rfl, rfl, j7, j8, j9, j10, j11⟩ := j
    obtain ⟨b, val, y⟩ := h.1
    obtain ⟨-, a2, -, -, a5, a6⟩ := ok.okd j7
    have fr := ok.frame
    have wk := ok.work.1
    have j2' : off + len ≤ x.frame := j2
    obtain ⟨n, hn⟩ : ∃ n, len / k' = n + 1 := ⟨len / k' - 1, by have := Nat.div_pos (Nat.le_of_dvd j5 (Nat.dvd_of_mod_eq_zero j6)) j3; omega⟩
    have el : k' * (n + 1) = len := by rw [← hn]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero j6)
    have two : ∀ c, x.den val (4 * c + 2) = x.fp + c := fun c => by rw [Nat.add_comm, x.den_add val (by decide), x.den_two]
    obtain ⟨m', b1, b2, b3, b4, b5, b6⟩ := zero_loop ok.lay ok.covers (hL ▸ hc) j11 j3 a5 (fun g => by rw [g] at j8; omega)
      (fun g => by rw [g] at j8; omega) a2 (x.fp + off) n 0 m1 b.regs.1.1 b.size b.fixed h.2
      (by rw [y.reg b (r := u3) (by omega), j8, two]; rfl) (by rw [y.reg b (r := v) (by omega), j9, two, Nat.zero_add, el]; omega)
      (by rw [y.reg b (r := z) (by omega), j10]; rfl) (by rw [Nat.mul_zero, el]; exact inside_work (by omega) (by omega))
    rw [Nat.zero_add, el] at b3 b6
    have i1 := (h.1.kill ok j7 (v := x.fp + off + len) (low_fits (by omega))).zeroed ok j1 j2 (m' := m') b3 b4 b5 b6
    refine ⟨_, _, m', ?_, .inl b1, fun ex w => ?_, _, rfl, i1, b2⟩
    · have := Nat.le_mul_of_pos_left (n + 1) j3; omega
    · rw [hn]
      refine (Turns.rep (t := fun _ => []) (n + 1) 0 w fun i _ _ w => ?_).cast (by simp) rfl
      simp only [Frag.step, Frag.jump, K.bind_eq, K.put_eq, List.map_cons, List.map_nil, Nat.add_assoc, Nat.zero_add, Nat.add_lt_add_iff_right]
      exact .put _ (.put _ (.put _ (.put_one _ _)))
  · cases e
theorem Base.leaves {s : Ir.St} {m m' : State} (b : Base x s m) (ok : x.Ok) (a1 : m'.ip = x.ra) (a2 : Sized m')
    (a3 : m'.reg x.c.T.sp = x.sp + x.c.over) (a4 : m'.mem = m.mem) (a5 : m'.done = m.done)
    (a6 : ∀ r, r ∉ x.c.T.free ++ x.c.T.own → r ≠ x.c.T.sp → m'.reg r = m.reg r) : Leaves x.c x.fp x.sp x.ra x.s0 s x.mE m' := by
  refine ⟨a1, ⟨a2, a3, fun r i j k => by rw [a6 r i j, b.others r i j k, ok.entry.2.2 r i j k]⟩,
    ⟨a4 ▸ b.agree.1, a5 ▸ b.agree.2.1, fun a k => a4 ▸ b.agree.2.2 a (inside_mono k fun r hr => ?_)⟩, by rw [a4, b.size, ok.entry.1],
    fun a i j k f => a4 ▸ b.frame a i j k f⟩
  rcases List.mem_append.1 hr with g | g
  · exact List.mem_append_left _ (b.read ▸ ok.entry.2.1 ▸ g)
  · exact List.mem_append_right _ (b.write.2 r g)
/-- The end of a function. -/
theorem leave_sound (ok : x.Ok) {p q : Pos} {f : Frag} {s : Ir.St} {m : State} (hc : Chain x.c x.m0 p.pc p.L) (b : Base x s m)
    (ip : m.ip = x.c.P.code + p.pc) (e : leave x.F p = some (q, f)) :
    ∃ n, ∃ ls : List (List Nat), ∃ m', n ≤ 2 ∧ Steps x.N n m (ls.map .leak) m' ∧ Leaves x.c x.fp x.sp x.ra x.s0 s x.mE m' ∧ m'.reg x.c.T.fp = x.fp ∧
      m'.reg 0 = m.reg 0 ∧ ∀ ex k, Turns (f (x.site ex) k) [] (ls.map .leak) (k ()) := by
  have sp := ok.spb
  have st := ok.lay.stack
  have sz := ok.lay.size
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := ok.T.regs
  have fin : ∀ m' : State, m'.ip = x.ra → Sized m' → m'.reg x.c.T.sp = x.sp + x.c.over → m'.mem = m.mem → m'.done = m.done →
      (∀ r, r ∉ x.c.T.free ++ x.c.T.own → r ≠ x.c.T.sp → m'.reg r = m.reg r) → Leaves x.c x.fp x.sp x.ra x.s0 s x.mE m' :=
    fun m' a1 a2 a3 a4 a5 a6 => b.leaves ok a1 a2 a3 a4 a5 a6
  have rs : ∀ v r, (m.set x.c.T.sp v).reg r = if r = x.c.T.sp then v else m.reg r := fun v r => reg_set b.regs.1.1 (by omega)
  have s1 : ∀ v, v < 2 ^ 64 → Sized (m.set x.c.T.sp v) := fun v hv => b.regs.1.set (low_fits hv)
  unfold leave at e
  split at e
  · rename_i n l hL
    split at e <;> cases e
    rename_i j
    obtain ⟨j, rfl⟩ := j
    have o : x.c.over = 8 := if_pos j
    rw [hL] at hc
    refine ⟨1, [_], { m.set x.c.T.sp (x.spb + 8) with ip := x.ra }, by decide, hc.1.step ok.covers ip b.fixed (w := [x.spb]) ?_
      (.inr (.inr (by show _ < (m.set _ _).reg _ ∧ (m.set _ _).reg _ ≤ _; rw [rs, if_pos rfl, b.regs.2.2]; omega))),
      fin _ rfl (s1 _ (by omega)) ((rs _ _).trans (by rw [if_pos rfl]; omega)) rfl rfl fun r _ g => (rs _ _).trans (if_neg g),
      ((rs _ _).trans (if_neg t1.symm)).trans b.regs.2.1, (rs _ _).trans (if_neg t3.symm), fun _ _ => .put_one _ _⟩
    have g : State.reg { m with ip := x.c.P.code + (p.pc + n) } x.c.T.sp = x.spb := b.regs.2.2
    simp only [Mop.run, popped, g, inside_stack (c := x.c) (a := x.spb) (k := 8) sp.1 (by omega), if_true, b.back]; rfl
  · rename_i n n' l hL
    split at e <;> cases e
    rename_i j
    obtain ⟨j, rfl⟩ := j
    have j : x.c.T.pushes = false := by simpa using j
    have o : x.c.over = 0 := by simp [Call.over, j]
    rw [hL] at hc
    have s2 := (s1 (x.spb + 16) (by have := ok.stack; omega)).set (d := 30) (v := x.ra) (low_fits ok.stack.2.2.2.2.2)
    have rr : ∀ r, ((m.set x.c.T.sp (x.spb + 16)).set 30 x.ra).reg r = if r = 30 then x.ra else if r = x.c.T.sp then x.spb + 16 else m.reg r :=
      fun r => by rw [reg_set (s1 (x.spb + 16) (by have := ok.stack; omega)).1 (by decide), rs]
    have u1 := hc.1.step ok.covers ip b.fixed (w := [x.spb])
      (t := { (m.set x.c.T.sp (x.spb + 16)).set 30 x.ra with ip := x.c.P.code + (p.pc + n) }) (by
        have g : State.reg { m with ip := x.c.P.code + (p.pc + n) } x.c.T.sp = x.spb := b.regs.2.2
        simp only [Mop.run, popped, g, inside_stack (c := x.c) (a := x.spb) (k := 16) sp.1 (by have := ok.stack; omega), if_true, b.back]; rfl)
      (.inr (.inr (by
        show _ < State.reg (State.set _ _ _) _ ∧ State.reg (State.set _ _ _) _ ≤ _
        rw [rr, if_neg t4, if_pos rfl, b.regs.2.2]; have := ok.stack; omega)))
    have hm : ((m.set x.c.T.sp (x.spb + 16)).set 30 x.ra).mem = m.mem ∧ ((m.set x.c.T.sp (x.spb + 16)).set 30 x.ra).done = m.done := ⟨rfl, rfl⟩
    generalize (m.set x.c.T.sp (x.spb + 16)).set 30 x.ra = R at rr s2 u1 hm
    have u2 := hc.2.1.step ok.covers (m := { R with ip := x.c.P.code + (p.pc + n) }) rfl (fun a k => hm.1 ▸ b.fixed a k)
      (w := []) (t := { R with ip := x.ra })
      (congrArg (fun i => some ((⟨R.r, R.flag, i, R.mem, R.done, R.ghost⟩ : State), [])) ((rr 30).trans (if_pos rfl))) (.inl rfl)
    exact ⟨2, [_, _], _, by decide, u1.trans u2,
      fin _ rfl s2 ((rr _).trans (by rw [if_neg t4, if_pos rfl]; omega)) hm.1 hm.2 fun r i g =>
        (rr _).trans (by rw [if_neg fun k : r = 30 => i (k ▸ List.mem_append_left _ (t7 j)), if_neg g]),
      (rr _).trans (by rw [if_neg (by omega), if_neg t1.symm, b.regs.2.1]), (rr _).trans (by rw [if_neg (by decide), if_neg t3.symm]),
      fun _ _ => .put _ (.put_one _ _)⟩
  · cases e

end Small
