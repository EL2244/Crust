import Small.GlueStubB
import Small.GlueLeave
import Small.TopRun
/-! The calls of the calling program. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

/-- What the stub for commit shows after a failure, from the last value of sp. -/
def failed (T : Target) (base pc : Nat) (L : Ops) (sp : Nat) : List (List Nat) :=
  shows base (stubOut T 1 (sp - 16) 0) ((stubMid T 1 pc L).1 + (stubMid T 1 pc L).2.1) (stubMid T 1 pc L).2.2

theorem turns_all (ls : List (List Nat)) (k : Unit → Tr) : Turns (puts ls k) [] (ls.map .leak) (k ()) := by
  induction ls with
  | nil => exact .refl _
  | cons l ls ih => exact ih.put l
theorem _root_.Threshold.Processor.Turns.got_mark {g : Option (List Nat) → Tr} {x : Ev Store} {u : Events} {T' : Tr} (hx : ∀ l, x ≠ .leak l) (h : Turns (g none) [] u T') :
    Turns (.get g) [x] (x :: u) T' := fun rest => by
  have := h rest
  rw [List.nil_append] at this
  rw [List.cons_append, List.nil_append, feed_mark _ hx, this]; rfl
theorem _root_.Threshold.Processor.Turns.got_leak {g : Option (List Nat) → Tr} {l : List Nat} {u : Events} {T' : Tr} (h : Turns (g (some l)) [] u T') :
    Turns (.get g) [.leak l] u T' := fun rest => h rest
theorem guard_true {p : Prop} [Decidable p] (h : p) : guard (f := Option) p = some () := if_pos h
theorem guard_holds {p : Prop} [Decidable p] {u : Unit} (h : guard (f := Option) p = some u) : p :=
  Decidable.byContradiction fun n => by rw [show guard (f := Option) p = none from if_neg n] at h; cases h
theorem stub_split {T : Target} {k pc : Nat} {L : Ops} (h : isStub T k pc L = true) : ∃ q n l,
    eats ((stubIn T k 0 0 0 0).map (·.1)) pc L = some (q, (stubCall T, n) :: l) ∧ stubMid T k pc L = (q, n, l) ∧
      (eats ((stubOut T k 0 1).map (·.1)) (q + n) l).isSome = true := by
  obtain ⟨⟨pc', L'⟩, e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨q, l, e1, e2⟩ := eats_append e
  obtain ⟨q', l', e3, e4⟩ := eats_append (ps := [_]) e2
  rw [eats_one] at e3
  rcases l with _ | ⟨⟨o, n⟩, l⟩
  · cases e3
  · simp only [Pat.eat] at e3
    split at e3 <;> cases e3
    rename_i e3; subst e3
    exact ⟨q, n, _, e1, by simp only [stubMid, e1], by rw [e4]; rfl⟩

theorem stub_runs {c : Call} {N F : Next} {s0 : State} {ins G} (hR : c.Ready s0 ins) (hT : Two c.T) (hN : Covers c N)
    (hC : Calls c N F G) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 3) {i : Info} {L : Ops} (hs : isStub c.T k i.at_ L = true)
    (hc : Chain c s0.mem i.at_ L) (hi : 40 ≤ i.room ∧ 16 ≤ i.deep ∧ 100 ≤ i.cost) (hG : k = 1 → G = failed c.T c.P.code i.at_ L)
    (O P) (vs : List Nat) (fp : Nat) (s : Ir.St) (r) (e : out (c.env O P) k vs s = some r) :
    Runs c N F s0.mem i (stubLeak c.T c.P k i.at_ L) true vs fp s r.1 r.2.1 none r.2.2 := by
  intro sp ra up m hE hfar
  obtain ⟨hup, hsp⟩ := hfar rfl
  have hL := hR.lay
  have hF := hT.fits hk
  have ⟨_, _, _, _, s1, s2, s3, co⟩ := hF
  have st := hL.stack
  have sz := hL.size
  obtain ⟨q, n, l, e1, e2, e3⟩ := stub_split hs
  simp only [out, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, g0, a, ea, e⟩ := e
  have g0 : vs.getD 0 0 = c.P.io ∧ vs.length = arity k ∧ (k = 2 → vs.getD 2 0 % vs.getD 3 0 = 0) :=
    have x := guard_holds g0; ⟨x.1, x.2.1, x.2.2.2⟩
  have ar : 4 ≤ arity k ∧ arity k ≤ 5 := by unfold arity; split <;> omega
  have hd : c.rights.stack.1 + 16 ≤ sp ∧ sp ≤ c.top ∧ sp % 8 = 0 := ⟨by have := hE.deep.1; omega, hE.deep.2.1, hE.deep.2.2.1⟩
  have io : ∀ j < 4, load m.mem (c.P.io + 8 * j) 8 = c.P.caller.getD j 0 := fun j x => by
    rw [← hR.io, load_same fun a y z => hE.fixed a (inside_iff.2 ⟨(c.P.io, 32), by simp [Call.rights], by simp only; omega, by simp only; omega⟩)]
    simp [List.getD_eq_getElem?_getD, x]
  obtain ⟨n1, m1, a1, a2, a3, a4, a5, a6, b⟩ := stub_in (vs := vs) (ra := ra) hN hL hT hk hE.regs.2.1 hE.regs.2.2
    ⟨hE.room.1, by have := hE.room.2; omega⟩ hd (fun p => by have := hE.back.1; rwa [p] at this) hE.others
    (fun j x => by
      have := congrArg (·.getD j 0) hE.args
      simp only [List.getD_eq_getElem?_getD] at this ⊢
      rw [this]; simp [g0.2.1, x]) g0.1 io i.at_ L q _ (by rw [stubIn_pats]; exact e1) hc hE.ip ⟨hE.regs.1, hE.size, hE.fixed⟩
  rw [costs_pats (stubIn_pats ..)] at a1
  have sk : c.P.caller.getD k 0 < 2 ^ 64 := by rw [← io k (by omega)]; exact load_lt
  obtain ⟨m2, b1, b2, b3, b4, b5, b6, b7, b8, b9, nx⟩ := stub_call hN hL hT hk hd sk a5 b a4.1 a3
  obtain ⟨r1, r2, -, r4, r5, r6⟩ := rho_at hF (rd c.P.regs) c.P.caller vs fp sp (if c.T.pushes then sp / 16 * 16 - 8 else sp - 16) (c.P.code + (q + n))
  simp only [← b6] at r1 r2 r4 r5 r6
  have low : c.rights.stack.1 ≤ m2.reg c.T.sp ∧ m2.reg c.T.sp < sp ∧ (m2.reg c.T.sp + c.over) % 16 = 0 := by
    have := hE.deep.2.2.2
    rw [r1, Call.over]
    cases p : c.T.pushes
    · have := this p; simp only [Bool.false_eq_true, if_false]; omega
    · simp only [if_true]; omega
  obtain ⟨t, t0, t1, t2, t3, t4, t5, t6, t7⟩ := leave_ok (regs := c.T.free) (free := c.foreign) (ra := c.P.code + (q + n)) (b3.size ▸ hL) hT.ok
    b3.regs rfl (fun x => s1 (List.mem_append_left _ x)) ⟨low.1, by omega⟩ (fun _ x y => hL.own (by omega) y)
    ⟨by rw [← b9, r1]; cases c.T.pushes <;> rfl, nx⟩ (b2 ▸ sk)
  have ins' : ∀ {a n}, inside (s.read ++ s.write) a n = true → inside (c.rights.read ++ c.rights.write) a n = true := fun h => by
    obtain ⟨r, x, y, z⟩ := inside_iff.1 h
    rcases List.mem_append.1 x with x | x
    · exact inside_left (inside_iff.2 ⟨r, hE.read ▸ x, y, z⟩)
    · rcases hE.write r x with w | w
      · exact inside_right (inside_iff.2 ⟨r, mem_drop_write w, y, z⟩)
      · exact inside_right (inside_work (by omega) (by have := hE.room.2; omega))
  have off : ∀ a, inside (s.read ++ s.write) a 1 = true → ¬(c.rights.stack.1 ≤ a ∧ a < sp) := fun a x y => hL.st y.1 (by omega) (ins' x)
  have same : ∀ {a n}, inside (s.read ++ s.write) a n = true → ∀ i, a ≤ i → i < a + n → rd m2.mem i % 256 = rd s.mem i % 256 :=
    fun h i x y => by
      have := inside_sub (b := i) (k := 1) h x (by omega)
      rw [b7 i (off i this), hE.agree.2.2 i this]
  have read : ∀ {a n b}, bytesOf s a n = some b → inside (s.read ++ s.write) a n = true ∧ c.read m2 a n = some b := fun h => by
    unfold bytesOf at h
    split at h <;> cases h
    rename_i x
    exact ⟨x, by rw [Call.read, if_pos (ins' x), bytes_congr (same x)]; rfl⟩
  have x1 := r5 1 (by omega) (by omega)
  have x2 := r5 2 (by omega) (by omega)
  have x3 := r5 3 (by omega) (by omega)
  unfold arg at x1 x2 x3 r4
  have shown : m2.ip :: (if c.T.pushes then sp % 16 else fp) :: 0 :: m2.r.toList =
      c.P.caller.getD k 0 :: stubRegs c.T k (rd c.P.regs) c.P.caller vs fp sp (c.P.code + (q + n)) := by
    rw [b2, stubRegs_eq, toList_reg b3.regs.1, funext b6]
  have dn : m2.done = s.done := by rw [b4, a6, hE.agree.2.1]
  have tm : ∀ x, ¬(c.rights.stack.1 ≤ x ∧ x < sp) → c.foreign x = false → rd t.mem x = rd m.mem x := fun x y f => by
    rw [t7 x (by omega) f, b7 x y]
  -- the way back from a state t' that is t but for register 0 and done
  have fin : ∀ (t' : State) (ok : Nat) (s' : Ir.St), Sized t' → t'.ip = t.ip → t'.mem = t.mem → (∀ r, r ≠ 0 → t'.reg r = t.reg r) →
      s'.mem = s.mem → s'.done = t'.done →
      (ok = 1 ∧ (k = 1 → t'.reg 0 % 2 ^ 32 = 1) ∨ ok = 0 ∧ k = 1 ∧ t'.reg 0 % 2 ^ 32 ≠ 1) →
      ∃ n' m', n' ≤ 10 ∧ Steps N n' t' ((shows c.P.code (stubOut c.T k sp ok) (q + n) l).map .leak) m' ∧
        (ok = 1 → Leaves c fp sp ra s s' m m' ∧ m'.reg c.T.fp = fp) ∧
        (ok = 0 → Leaves c fp (sp + 16 - c.over) up s s' m m' ∧ m'.reg c.T.sp = sp + 16) := by
    intro t' ok s' u1 u2 u3 u4 u5 u6 u7
    have ov : c.over ≤ 8 := by unfold Call.over; split <;> omega
    have z0 : 0 ∈ c.T.free ∧ c.T.sp ≠ 0 := by rcases hT.cases with h | h <;> exact ⟨by simp [h], by omega⟩
    have kp : ∀ r, r ∉ c.T.free → r ≠ c.T.sp → t'.reg r = m2.reg r := fun r x y => by rw [u4 r fun e => x (e ▸ z0.1), t4 r x y]
    have gt : Good c s0.mem t' := ⟨u1, by rw [u3, t5, b3.size], fun a x => by
      rw [u3, tm a (fun y => hL.st y.1 (by omega) (inside_left x)) (own_rw (inside_left x))]; exact hE.fixed a x⟩
    obtain ⟨n', m', c1, c2, c3, c4, c5, c6, c7, c8⟩ := stub_out (ok := ok) (ra := ra) (up := up) hN hL hT gt (by rw [stubOut_pats]; exact e3) a4.2
      (u2.trans t1) hd
      (fun p => by
        rcases hT.cases with h | h
        · refine ⟨by rw [kp 3 h.2.2.2.2.1 (by omega), b6]; exact (rho_keep hT hk ..).1 p, ?_, ?_⟩
          · rw [u4 _ z0.2, t3, r1, Call.over, p]; simp only [if_true]; omega
          · have := hE.back.1
            rw [p] at this
            rw [u3, ← this]
            exact load_same fun a x y => by rw [tm a (by omega) (hL.own (by omega) (by rw [Call.over, p]; simp only [if_true]; omega))]
        · rw [p] at h; cases h.1)
      (fun p => by
        rw [p] at r1
        refine ⟨by rw [u4 _ z0.2, t3, r1, Call.over, p]; rfl, ?_⟩
        simp only [Bool.false_eq_true, if_false] at r1
        rw [u3, ← b8 p]; exact load_same fun a x y => by rw [t7 a (by omega) (hL.own (by omega) (by omega))])
      (u7.imp id fun h => ⟨h.1, h.2.1, h.2.2, by 
        rw [u3, ← hup]; exact load_same fun a x y => by rw [tm a (by omega) (hL.own (by omega) (by omega))], hsp⟩)
    have ot : ∀ r, r ∉ c.T.free ++ c.T.own → r ≠ c.T.sp → r ≠ c.T.fp → m'.reg r = m.reg r := fun r x y z => by
      have f : r ∉ c.T.free := fun w => x (List.mem_append_left _ w)
      rw [c6 r f y, kp r f y, hE.others r x y z]
      refine r6 r x y z (fun p => ?_) fun p => ?_ <;> rcases hT.cases with h | h
      · exact ⟨fun e => x (by rw [e]; exact List.mem_append_right _ h.2.2.2.1), fun e => f (by rw [e]; exact h.2.2.2.2.2.1)⟩
      · rw [p] at h; cases h.1
      · rw [p] at h; cases h.1
      · exact fun e => f (by rw [e]; exact h.2.2.2.1)
    have ag : Agree { s' with read := s.read, write := s.write } m' :=
      ⟨by show s'.mem.size = _; rw [u5, hE.agree.1, c3.size, hE.size], u6.trans c4.symm, fun a x => by
        show rd s'.mem a % 256 = _
        rw [u5, c5, u3, tm a (off a x) (own_rw (ins' x)), hE.agree.2.2 a x]⟩
    have zz : m'.mem.size = m.mem.size := c3.size.trans hE.size.symm
    have f2 : c.T.fp ∉ c.T.free := fun w => s2 (List.mem_append_left _ w)
    exact ⟨n', m', c1, c2, fun o => ⟨⟨(c7 o).1, ⟨c3.regs, (c7 o).2, ot⟩, ag, zz, fun a _ _ y f => by rw [c5, u3, tm a y f]⟩,
        by rw [c6 _ f2 s3.symm, kp _ f2 s3.symm, r2]⟩,
      fun o => ⟨⟨(c8 o).1, ⟨c3.regs, by rw [(c8 o).2]; omega, ot⟩, ag, zz, fun a _ _ y f => by rw [c5, u3, tm a (by omega) f]⟩, (c8 o).2⟩⟩
  have pre := a2.trans b1
  have tr : ∀ ex κ (t u : Events) T', Turns (.get fun
        | some _ => puts (shows c.P.code (stubOut c.T k sp 0) (q + n) l) fun _ => ex
        | none => puts (shows c.P.code (stubOut c.T k sp 1) (q + n) l) κ) t u T' →
      Turns (stubLeak c.T c.P k i.at_ L ex fp sp ra κ) (.leak vs :: t)
        ((shows c.P.code (stubIn c.T k c.P.io fp sp ra) i.at_ L).map .leak ++
          [.leak ((c.P.code + q) :: if c.T.pushes then [sp / 16 * 16 - 8, c.P.code + (q + n)] else [])] ++
          .leak (c.P.caller.getD k 0 :: stubRegs c.T k (rd c.P.regs) c.P.caller vs fp sp (c.P.code + (q + n))) :: u) T' := fun ex κ t u T' h => by
    unfold stubLeak
    rw [e2]
    exact Turns.get_leak vs (((turns_all _ _).trans ((h.put _).put _)).cast rfl (by simp))
  have fl : m2.flag = some (if c.T.pushes then sp % 16 else fp, 0) := b5.trans b.flag
  obtain ⟨ia, ra'⟩ := read ea
  -- a call that comes back
  have good : ∀ (x : Ev Store) (t' : State) (s' : Ir.St), (∀ w, x ≠ .leak w) →
      c.out k m2 = some ([.leak (m2.ip :: (if c.T.pushes then sp % 16 else fp) :: 0 :: m2.r.toList), x], t') → (k = 1 → c.durable m2.done = true) →
      Sized t' → t'.ip = t.ip → t'.mem = t.mem → (∀ r, r ≠ 0 → t'.reg r = t.reg r) → s'.mem = s.mem → s'.done = t'.done →
      (k = 1 → t'.reg 0 % 2 ^ 32 = 1) → r = ([.leak vs, x], false, s') →
      ∃ n u m', n ≤ i.cost ∧ Ends N F r.2.1 n m u m' ∧
        if r.2.1 && true then Leaves c fp (sp + 16 - c.over) up s r.2.2 m m' ∧ ∀ ex κ, Turns (stubLeak c.T c.P k i.at_ L ex fp sp ra κ) r.1 u ex
        else Leaves c fp sp ra s r.2.2 m m' ∧ (r.2.1 = false → m'.reg c.T.fp = fp ∧ ∀ x ∈ (none : Option Nat), i.res = true → m'.reg 0 = x) ∧
          ∀ ex κ, Turns (stubLeak c.T c.P k i.at_ L ex fp sp ra κ) r.1 u (κ ()) := by
    intro x t' s' hx eo du u1 u2 u3 u4 u5 u6 u7 er
    subst er
    obtain ⟨n', m', c1, c2, c3, -⟩ := fin t' 1 s' u1 u2 u3 u4 u5 u6 (.inl ⟨rfl, u7⟩)
    rw [shown] at eo
    refine ⟨_, _, m', ?_, .inl (pre.trans (.step (hC.out _ _ _ _ hk b2 eo du) c2)), ?_⟩
    · omega
    · simp only [Bool.false_and, Bool.false_eq_true, if_false]
      exact ⟨(c3 rfl).1, fun _ => ⟨(c3 rfl).2, nofun⟩, fun ex κ => tr ex κ _ _ _ (.got_mark hx (turns_all _ _))⟩
  have ob : c.out k m2 = if k = 2 then some ([.leak (m2.ip :: (if c.T.pushes then sp % 16 else fp) :: 0 :: m2.r.toList),
        .reveal ((List.range (vs.getD 2 0 / vs.getD 3 0)).map fun i => load m2.mem (vs.getD 1 0 + vs.getD 3 0 * i) (vs.getD 3 0))], t)
      else (c.read m2 (vs.getD 3 0) (m2.reg (c.T.args.getD 4 0))).bind fun b =>
        if k = 3 then some ([.leak (m2.ip :: (if c.T.pushes then sp % 16 else fp) :: 0 :: m2.r.toList), .reply a b], t) else
        some (if c.durable m2.done then [.leak (m2.ip :: (if c.T.pushes then sp % 16 else fp) :: 0 :: m2.r.toList), .commit (a, b)]
          else [.leak (m2.ip :: (if c.T.pushes then sp % 16 else fp) :: 0 :: m2.r.toList)],
          { t.set 0 (if c.durable m2.done then t.reg 0 / 2 ^ 32 * 2 ^ 32 + 1 else if t.reg 0 % 2 ^ 32 = 1 then t.reg 0 - 1 else t.reg 0) with
            done := m2.done + 1 }) := by
    simp only [Call.out, Option.bind_eq_bind]
    rw [guard_true ⟨r4, low.2.2, by rw [x2, x3]; exact g0.2.2⟩]
    simp only [Option.bind_some, x1, x2, x3, ra', t0, fl, Option.pure_def]
  split at e
  · rename_i k2
    cases e
    refine good _ t s (fun _ h => by cases h) ?_ (by omega) t2 rfl rfl (fun _ _ => rfl) rfl (by rw [t6, dn]) (by omega) rfl
    have : ∀ j ∈ List.range (vs.getD 2 0 / vs.getD 3 0), load m2.mem (vs.getD 1 0 + vs.getD 3 0 * j) (vs.getD 3 0) =
        load s.mem (vs.getD 1 0 + vs.getD 3 0 * j) (vs.getD 3 0) := fun j hj => load_same fun a y z => same ia a (by omega) (by
      have u := Nat.mul_le_mul_left (vs.getD 3 0) (show j + 1 ≤ _ from List.mem_range.1 hj)
      have v := Nat.mul_div_le (vs.getD 2 0) (vs.getD 3 0)
      rw [Nat.mul_succ] at u
      omega)
    rw [ob, if_pos k2, List.map_congr_left this]
  rename_i k2
  obtain ⟨b', eb, ee⟩ := Option.bind_eq_some_iff.1 e
  clear e
  have x4 := r5 4 (by simp [arity, k2]) (by omega)
  unfold arg at x4
  obtain ⟨-, rb⟩ := read eb
  split at ee
  · rename_i k3
    cases ee
    refine good _ t s (fun _ h => by cases h) ?_ (by omega) t2 rfl rfl (fun _ _ => rfl) rfl (by rw [t6, dn]) (by omega) rfl
    rw [ob, if_neg k2, x4, rb, Option.bind_some, if_pos k3]
  rename_i k3
  obtain rfl : k = 1 := by omega
  have y64 : t.reg 0 < 2 ^ 64 := t2.2 0
  have rs := fun v r => reg_put (m := t) (d := 0) (v := v) (r := r) t2.1 (by decide)
  split at ee
  · rename_i du
    cases ee
    have du : c.durable m2.done = true := by rw [dn]; exact du
    refine good (.commit (a, b')) { t.set 0 (t.reg 0 / 2 ^ 32 * 2 ^ 32 + 1) with done := m2.done + 1 } { s with done := s.done + 1 }
      (fun _ h => by cases h) ?_ (fun _ => du)
      (t2.put (by show _ < 2 ^ 64; omega)) rfl rfl (fun r x => (rs _ r).trans (if_neg x)) rfl (by show s.done + 1 = m2.done + 1; rw [dn])
      (fun _ => by show (t.set 0 _).reg 0 % _ = _; rw [rs, if_pos rfl]; omega) rfl
    rw [ob, if_neg k2, x4, rb, Option.bind_some, if_neg k3, du]; rfl
  · rename_i du
    cases ee
    have du : c.durable m2.done = false := by rw [dn]; exact Bool.eq_false_iff.2 du
    obtain ⟨n', m', c1, c2, -, c4⟩ := fin { t.set 0 (if t.reg 0 % 2 ^ 32 = 1 then t.reg 0 - 1 else t.reg 0) with done := m2.done + 1 } 0
      { s with done := s.done + 1 } (t2.put (by show _ < 2 ^ 64; split <;> omega)) rfl rfl (fun r x => (rs _ r).trans (if_neg x)) rfl
      (by show s.done + 1 = m2.done + 1; rw [dn])
      (.inr ⟨rfl, rfl, by show (t.set 0 _).reg 0 % _ ≠ _; rw [rs, if_pos rfl]; split <;> omega⟩)
    have eg : G (m'.reg c.T.sp) = shows c.P.code (stubOut c.T 1 sp 0) (q + n) l := by
      rw [hG rfl, failed, e2, (c4 rfl).2, Nat.add_sub_cancel]
    have f := hC.fail m2 (m2.ip :: (if c.T.pushes then sp % 16 else fp) :: 0 :: m2.r.toList) _ n' m' b2 du (by
      rw [ob, if_neg k2, x4, rb, Option.bind_some, if_neg k3, du]; rfl) (eg ▸ c2)
    rw [shown, eg] at f
    refine ⟨_, _, m', ?_, .inr ⟨rfl, _, _, _, _, m2, pre, f, rfl, rfl⟩, ?_⟩
    · omega
    · simp only [Bool.and_self, if_true]
      exact ⟨(c4 rfl).1, fun ex κ => tr ex κ _ _ _ (.got_leak (turns_all _ fun _ => ex))⟩

end Small
