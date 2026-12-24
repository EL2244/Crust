import Small.GlueStubB
import Small.GlueLeave
import Small.TopRun
/-! The calls of the shell. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir

theorem turns_puts (ls : List (List Nat)) (k : Unit → Tr) : Turns (puts ls k) [] (ls.map .leak) (k ()) := by
  induction ls with
  | nil => exact .refl _
  | cons l ls ih => exact ih.put l
theorem _root_.MlDsa.Processor.Turns.got_mark {g : Option (List Nat) → Tr} {x : Ev} {u : Events} {T' : Tr} (hx : ∀ l, x ≠ .leak l) (h : Turns (g none) [] u T') :
    Turns (.get g) [x] (x :: u) T' := fun rest => by
  have := h rest
  rw [List.nil_append] at this
  rw [List.cons_append, List.nil_append, feed_mark _ hx, this]; rfl
theorem guard_true {p : Prop} [Decidable p] (h : p) : guard (f := Option) p = some () := if_pos h
theorem stub_split {T : Target} {k pc : Nat} {L : Ops} (h : isStub T k pc L = true) : ∃ q n l,
    eats ((stubIn T k 0 0 0 0).map (·.1)) pc L = some (q, (stubCall T, n) :: l) ∧ stubMid T k pc L = (q, n, l) ∧
      (eats ((stubOut T 0).map (·.1)) (q + n) l).isSome = true := by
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

theorem stub_runs {c : Call} {N : Next} {s0 : State} {ins} (hR : c.Ready s0 ins) (hT : Two c.T) (hN : Covers c N)
    (hC : Calls c N) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 2) {i : Info} {L : Ops} (hs : isStub c.T k i.at_ L = true)
    (hc : Chain c s0.mem i.at_ L) (hi : 40 ≤ i.room ∧ 16 ≤ i.deep ∧ 100 ≤ i.cost)
    (O P) (vs : List Nat) (fp : Nat) (s : Ir.St) (r) (e : out (c.env O P) k vs s = some r) :
    Runs c N s0.mem i (stubLeak c.T c.P k i.at_ L) vs fp s r.1 r.2.1 none r.2.2 := by
  intro sp ra m hE
  have hL := hR.lay
  have hF := hT.fits hk
  have ⟨_, _, _, _, s1, s2, s3, co⟩ := hF
  have st := hL.stack
  have sz := hL.size
  obtain ⟨q, n, l, e1, e2, e3⟩ := stub_split hs
  simp only [out, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, g0, a, ea, e⟩ := e
  have g0 : vs.getD 0 0 = c.P.io ∧ vs.length = arity k ∧ (k = 1 → vs.getD 2 0 % vs.getD 3 0 = 0) :=
    have x := guard_gives g0; ⟨x.1, x.2.1, x.2.2.2⟩
  have ar : 4 ≤ arity k ∧ arity k ≤ 5 := by unfold arity; split <;> omega
  have hd : c.rights.stack.1 + 16 ≤ sp ∧ sp ≤ c.top ∧ sp % 8 = 0 := ⟨by have := hE.deep.1; omega, hE.deep.2.1, hE.deep.2.2.1⟩
  have io : ∀ j < 3, load m.mem (c.P.io + 8 * j) 8 = c.P.shell.getD j 0 := fun j x => by
    rw [← hR.io, load_same fun a y z => hE.fixed a (inside_iff.2 ⟨(c.P.io, 24), by simp [Call.rights], by simp only; omega, by simp only; omega⟩)]
    simp [List.getD_eq_getElem?_getD, x]
  obtain ⟨n1, m1, a1, a2, a3, a4, a5, b⟩ := stub_in (vs := vs) (ra := ra) hN hL hT hk hE.regs.2.1 hE.regs.2.2
    ⟨hE.room.1, by have := hE.room.2; omega⟩ hd (fun p => by have := hE.back.1; rwa [p] at this) hE.others
    (fun j x => by
      have := congrArg (·.getD j 0) hE.args
      simp only [List.getD_eq_getElem?_getD] at this ⊢
      rw [this]; simp [g0.2.1, x]) g0.1 io i.at_ L q _ (by rw [stubIn_pats]; exact e1) hc hE.ip ⟨hE.regs.1, hE.size, hE.fixed⟩
  rw [costs_pats (stubIn_pats ..)] at a1
  have sk : c.P.shell.getD k 0 < 2 ^ 64 := by rw [← io k (by omega)]; exact load_lt
  obtain ⟨m2, b1, b2, b3, b5, b6, b7, b8, b9, nx⟩ := stub_call hN hL hT hk hd sk a5 b a4.1 a3
  obtain ⟨r1, r2, -, r4, r5, r6⟩ := rho_at hF (rd c.P.regs) c.P.shell vs fp sp (if c.T.pushes then sp / 16 * 16 - 8 else sp - 16) (c.P.code + (q + n))
  simp only [← b6] at r1 r2 r4 r5 r6
  have low : c.rights.stack.1 ≤ m2.reg c.T.sp ∧ m2.reg c.T.sp < sp ∧ (m2.reg c.T.sp + c.over) % 16 = 0 := by
    have := hE.deep.2.2.2
    rw [r1, Call.over]
    cases p : c.T.pushes
    · have := this p; simp only [Bool.false_eq_true, if_false]; omega
    · simp only [if_true]; omega
  obtain ⟨t, t0, t1, t2, t3, t4, t5, t7⟩ := leave_ok (regs := c.T.free) (free := c.foreign) (ra := c.P.code + (q + n)) (b3.size ▸ hL) hT.ok
    b3.regs rfl (fun x => s1 (List.mem_append_left _ x)) ⟨low.1, by omega⟩ (fun _ x y => hL.own (by omega) y)
    ⟨by rw [← b9, r1]; cases c.T.pushes <;> rfl, nx⟩ (b2 ▸ sk)
  have ins' : ∀ {a n}, inside (s.read ++ s.write) a n = true → inside (c.rights.read ++ c.rights.write) a n = true := fun h => by
    obtain ⟨r, x, y, z⟩ := inside_iff.1 h
    rcases List.mem_append.1 x with x | x
    · exact inside_left (inside_iff.2 ⟨r, hE.read ▸ x, y, z⟩)
    · have w := hE.write r x
      exact inside_right (inside_work (by omega) (by have := hE.room.2; omega))
  have off : ∀ a, inside (s.read ++ s.write) a 1 = true → ¬(c.rights.stack.1 ≤ a ∧ a < sp) := fun a x y => hL.st y.1 (by omega) (ins' x)
  have same : ∀ {a n}, inside (s.read ++ s.write) a n = true → ∀ i, a ≤ i → i < a + n → rd m2.mem i % 256 = rd s.mem i % 256 :=
    fun h i x y => by
      have := inside_sub (b := i) (k := 1) h x (by omega)
      rw [b7 i (off i this), hE.agree.2 i this]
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
      c.P.shell.getD k 0 :: stubRegs c.T k (rd c.P.regs) c.P.shell vs fp sp (c.P.code + (q + n)) := by
    rw [b2, stubRegs_eq, toList_reg b3.regs.1, funext b6]
  have tm : ∀ x, ¬(c.rights.stack.1 ≤ x ∧ x < sp) → c.foreign x = false → rd t.mem x = rd m.mem x := fun x y f => by rw [t7 x (by omega) f, b7 x y]
  have ov : c.over ≤ 8 := by unfold Call.over; split <;> omega
  have gt : Good c s0.mem t := ⟨t2, by rw [t5, b3.size], fun a x => by
    rw [tm a (fun y => hL.st y.1 (by omega) (inside_left x)) (own_rw (inside_left x))]; exact hE.fixed a x⟩
  obtain ⟨n', m', c1, c2, c3, c5, c6, c7⟩ := stub_out (ra := ra) hN hL hT gt (by rw [stubOut_pats]; exact e3) a4.2 t1 hd
    (fun p => by
      rcases hT.cases with h | h
      · refine ⟨by rw [t4 3 h.2.2.2.2.1 (by omega), b6]; exact (rho_keep hT hk ..).1 p, ?_, ?_⟩
        · rw [t3, r1, Call.over, p]; simp only [if_true]; omega
        · have := hE.back.1
          rw [p] at this
          rw [← this]; exact load_same fun a x y => by rw [tm a (by omega) (hL.own (by omega) (by rw [Call.over, p]; simp only [if_true]; omega))]
      · rw [p] at h; cases h.1)
    fun p => by
      rw [p] at r1
      refine ⟨by rw [t3, r1, Call.over, p]; rfl, ?_⟩
      simp only [Bool.false_eq_true, if_false] at r1
      rw [← b8 p]; exact load_same fun a x y => by rw [t7 a (by omega) (hL.own (by omega) (by omega))]
  have ot : ∀ r, r ∉ c.T.free ++ c.T.own → r ≠ c.T.sp → r ≠ c.T.fp → m'.reg r = m.reg r := fun r x y z => by
    have f : r ∉ c.T.free := fun w => x (List.mem_append_left _ w)
    rw [c6 r f y, t4 r f y, hE.others r x y z]
    refine r6 r x y z (fun p => ?_) fun p => ?_ <;> rcases hT.cases with h | h
    · exact ⟨fun e => x (by rw [e]; exact List.mem_append_right _ h.2.2.2.1), fun e => f (by rw [e]; exact h.2.2.2.2.2)⟩
    · rw [p] at h; cases h.1
    · rw [p] at h; cases h.1
    · exact fun e => f (by rw [e]; exact h.2.2.2)
  have f2 : c.T.fp ∉ c.T.free := fun w => s2 (List.mem_append_left _ w)
  have lv : Leaves c fp sp ra s s m m' := ⟨c7.1, ⟨c3.regs, c7.2, ot⟩, ⟨by rw [hE.agree.1, c3.size, hE.size], fun a x => by
    rw [c5, tm a (off a x) (own_rw (ins' x)), hE.agree.2 a x]⟩, c3.size.trans hE.size.symm, fun a _ _ y f => by rw [c5, tm a y f]⟩
  have fl : m2.flag = some (if c.T.pushes then sp % 16 else fp, 0) := b5.trans b.flag
  obtain ⟨ia, ra'⟩ := read ea
  obtain ⟨x, hx, eo, rfl⟩ : ∃ x : Ev, (∀ w, x ≠ .leak w) ∧
      c.out k m2 = some ([.leak (m2.ip :: (if c.T.pushes then sp % 16 else fp) :: 0 :: m2.r.toList), x], t) ∧ r = ([.leak vs, x], false, s) := by
    simp only [Call.out, Option.bind_eq_bind]
    rw [guard_true ⟨r4, low.2.2, by rw [x2, x3]; exact g0.2.2⟩]
    simp only [Option.bind_some, x1, x2, x3, ra', t0, fl, Option.pure_def]
    split at e
    · rename_i k1
      cases e
      refine ⟨_, ?_, ?_, rfl⟩
      · nofun
      have : ∀ j ∈ List.range (vs.getD 2 0 / vs.getD 3 0), load m2.mem (vs.getD 1 0 + vs.getD 3 0 * j) (vs.getD 3 0) =
          load s.mem (vs.getD 1 0 + vs.getD 3 0 * j) (vs.getD 3 0) := fun j hj => load_same fun a y z => same ia a (by omega) (by
        have u := Nat.mul_le_mul_left (vs.getD 3 0) (show j + 1 ≤ _ from List.mem_range.1 hj)
        have v := Nat.mul_div_le (vs.getD 2 0) (vs.getD 3 0)
        rw [Nat.mul_succ] at u
        omega)
      rw [if_pos k1, List.map_congr_left this]
    · rename_i k1
      obtain ⟨b', eb, ee⟩ := Option.bind_eq_some_iff.1 e
      cases ee
      have x4 := r5 4 (by simp [arity, k1]) (by omega)
      unfold arg at x4
      exact ⟨.reply a b', nofun, by rw [if_neg k1, x4, (read eb).2]; rfl, rfl⟩
  rw [shown] at eo
  refine ⟨_, _, m', ?_, (a2.trans b1).trans (.step (hC _ _ _ _ hk b2 eo) c2), lv,
    fun _ => ⟨by rw [c6 _ f2 s3.symm, t4 _ f2 s3.symm, r2], nofun⟩, fun κ => ?_⟩
  · omega
  · unfold stubLeak
    rw [e2]
    exact Turns.get_leak vs (((turns_puts _ _).trans (((Turns.got_mark hx (turns_puts _ κ)).put _).put _)).cast rfl (by simp))

end Small
