import Small.GlueStubA
/-! The call in the stub, and the way back. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

variable {c : Call} {N : Next} {m0 : Array Nat} {m m1 : State}
theorem rho_move {T : Target} {k v caller vs fp sp a b lr lr' r} (h : r ≠ T.sp) (h' : T.pushes = true ∨ r ≠ 30) :
    rho T k v caller vs fp sp a lr r = rho T k v caller vs fp sp b lr' r := by
  rcases h' with h' | h' <;> simp [rho, h, h']
theorem rho_at {T : Target} {k : Nat} (hF : Fits T k) (v caller vs fp sp a lr) :
    rho T k v caller vs fp sp a lr T.sp = a ∧ rho T k v caller vs fp sp a lr T.fp = fp ∧ rho T k v caller vs fp sp a lr (via T) = caller.getD k 0 ∧
    rho T k v caller vs fp sp a lr (arg T 0) = caller.getD 0 0 ∧ (∀ j < arity k, j ≠ 0 → rho T k v caller vs fp sp a lr (arg T j) = vs.getD j 0) ∧
    ∀ r, r ∉ T.free ++ T.own → r ≠ T.sp → r ≠ T.fp → (T.pushes = true → r ≠ 3 ∧ r ≠ 10) → (T.pushes = false → r ≠ 30) →
      rho T k v caller vs fp sp a lr r = v r := by
  obtain ⟨⟨v1, _, v3, _, v5⟩, fa, ft, _, _, _, s3, _⟩ := hF
  have ar : 0 < arity k := by unfold arity; split <;> omega
  obtain ⟨a1, _, a3, a4, -⟩ := fa 0 ar
  refine ⟨by simp [rho], by simp [rho, s3.symm], by simp [rho, v1, v3], by simp [rho, a1, a3, a4], fun j x y => ?_, fun r x y z w w' => ?_⟩
  · obtain ⟨b1, _, b3, b4, _, _, b7, b8, -⟩ := fa j x
    have : arg T j ≠ arg T 0 := fun e => y (by rw [← b7, e]; exact (fa 0 ar).2.2.2.2.2.2.1)
    simp only [rho, b1, b3, b4, this, b8, b7, if_true, if_false]
  · have n1 : r ≠ via T := fun e => x (by rw [e]; exact List.mem_append_left _ v5)
    have n2 : ∀ j < arity k, r ≠ arg T j := fun j u e => x (by rw [e]; exact List.mem_append_left _ (fa j u).2.2.2.2.2.1)
    have n3 : r ∉ T.args.take (arity k) := fun u => have ⟨j, a, b⟩ := ft r u; n2 j a b
    simp only [rho, y, z, n1, n2 0 ar, n3, x, if_false]
    cases p : T.pushes
    · simp [w' p]
    · simp [w p]
theorem rho_keep {T : Target} (hT : Two T) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 3) (v caller vs fp sp a lr) :
    (T.pushes = true → rho T k v caller vs fp sp a lr 3 = sp) ∧ (T.pushes = false → rho T k v caller vs fp sp a lr 30 = lr) := by
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hT with rfl | rfl <;> rcases this with rfl | rfl | rfl <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first | exact absurd h (by decide) | rfl
theorem toList_reg (h : m.r.size = 64) : m.r.toList = (List.range 64).map m.reg := by
  refine List.ext_getElem (by simp [h]) fun i a _ => ?_
  have : i < m.r.size := by simpa using a
  simp [State.reg, rd, this]

theorem run_call_push {R : Rights} {f} {s v x : Nat} (h : 8 ≤ m.reg s ∧ inside [R.stack] (m.reg s - 8) 8 = true) :
    (Mop.call (some s) (.reg v)).run R { m with ip := x } f = some ({ m.set s (m.reg s - 8) with
      mem := store m.mem (m.reg s - 8) x 8, ip := m.reg v % 2 ^ (8 * 8) }, [m.reg s - 8, x]) := by
  have h' : 8 ≤ State.reg { m with ip := x } s ∧ inside [R.stack] (State.reg { m with ip := x } s - 8) 8 = true := h
  simp only [Mop.run, Src.val, pushed, Option.bind_eq_bind, Option.bind_some, if_pos h', Option.pure_def, List.nil_append]
  rfl
theorem run_call_link {R : Rights} {f} {v x : Nat} :
    (Mop.call none (.reg v)).run R { m with ip := x } f = some ({ m.set 30 x with ip := m.reg v % 2 ^ (8 * 8) }, []) := rfl
theorem stub_call (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 3) {fp sp ra q n : Nat} {vs : List Nat}
    (hd : c.rights.stack.1 + 16 ≤ sp ∧ sp ≤ c.top ∧ sp % 8 = 0) (hs : c.P.caller.getD k 0 < 2 ^ 64) (g : Good c m0 m1)
    (b : Before c k vs fp sp ra m m1) (d : Dec c m0 q (stubCall c.T) n) (ip : m1.ip = c.P.code + q) :
    ∃ m2, Steps N 1 m1 [.leak ((c.P.code + q) :: if c.T.pushes then [sp / 16 * 16 - 8, c.P.code + (q + n)] else [])] m2 ∧
      m2.ip = c.P.caller.getD k 0 ∧ Good c m0 m2 ∧ m2.done = m1.done ∧ m2.flag = m1.flag ∧
      (∀ r, m2.reg r = rho c.T k (rd c.P.regs) c.P.caller vs fp sp (if c.T.pushes then sp / 16 * 16 - 8 else sp - 16) (c.P.code + (q + n)) r) ∧
      (∀ x, ¬(c.rights.stack.1 ≤ x ∧ x < sp) → rd m2.mem x = rd m.mem x) ∧ (c.T.pushes = false → load m2.mem (sp - 16) 8 = ra) ∧
      (if c.T.pushes then load m2.mem (sp / 16 * 16 - 8) 8 else m2.reg 30) = c.P.code + (q + n) ∧ c.P.code + (q + n) < 2 ^ 64 := by
  have hF := hT.fits hk
  obtain ⟨r1, -, r3, -⟩ := rho_at hF (rd c.P.regs) c.P.caller vs fp sp (if c.T.pushes then sp / 16 * 16 else sp - 16) ra
  rw [← b.reg] at r1 r3
  have st := hL.stack
  have sz := hL.size
  have ft := d.fit
  have cd := hL.read (inside_code (c := c) (a := c.P.code) (k := c.I.bytes.length) (Nat.le_refl _) (Nat.le_refl _))
  have nx : c.P.code + (q + n) < 2 ^ 64 := by omega
  have v64 : m1.reg (via c.T) % 2 ^ (8 * 8) = c.P.caller.getD k 0 := by rw [r3]; exact Nat.mod_eq_of_lt hs
  rcases hT.cases with ⟨p, e1, -⟩ | ⟨p, e1, -⟩
  · simp only [p, if_true] at r1 ⊢
    have ov : c.over = 8 := by simp [Call.over, p]
    have cn : 8 ≤ m1.reg c.T.sp ∧ inside [c.rights.stack] (m1.reg c.T.sp - 8) 8 = true := ⟨by omega, inside_stack (by omega) (by omega)⟩
    obtain ⟨M, hM⟩ : ∃ M, M = store m1.mem (sp / 16 * 16 - 8) (c.P.code + (q + n)) 8 := ⟨_, rfl⟩
    have rg := fun r => reg_put (m := m1) (d := c.T.sp) (v := sp / 16 * 16 - 8) (r := r) g.regs.1 (by omega)
    refine ⟨{ m1.set c.T.sp (sp / 16 * 16 - 8) with mem := M, ip := c.P.caller.getD k 0 }, d.step' hN ip g.fixed (.inr (.inl rfl)) ?_, rfl,
      ⟨g.regs.put (d := c.T.sp) (v := sp / 16 * 16 - 8) (by rw [if_pos (by omega)]; omega), by show M.size = _; rw [hM, size_store, g.size], fun a x => ?_⟩,
      rfl, rfl, fun r => (rg r).trans ?_, fun x y => ?_, nofun, ?_, nx⟩
    · rw [stubCall, if_pos p, run_call_push cn, v64, r1, hM]
    · have : ¬(c.rights.stack.1 ≤ a ∧ a < c.top + c.over) := fun y => hL.st y.1 y.2 (inside_left x)
      show rd M a % 256 = _
      rw [hM, rd_store_out (by omega), g.fixed a x]
    · split
      · subst r; exact (rho_at hF ..).1.symm
      · rw [b.reg]; exact rho_move ‹_› (.inl p)
    · show rd M x = _
      rw [hM, rd_store_out (by omega), b.mem x y]
    · show load M _ 8 = _
      rw [hM, load_store (by rw [g.size]; omega)]; exact Nat.mod_eq_of_lt nx
  · simp only [p, Bool.false_eq_true, if_false] at r1 ⊢
    have rg := fun r => reg_put (m := m1) (d := 30) (v := c.P.code + (q + n)) (r := r) g.regs.1 (by omega)
    refine ⟨{ m1.set 30 (c.P.code + (q + n)) with ip := c.P.caller.getD k 0 }, d.step' hN ip g.fixed (.inr (.inl rfl)) ?_, rfl,
      ⟨g.regs.put (d := 30) nx, g.size, g.fixed⟩, rfl, rfl, fun r => (rg r).trans ?_, b.mem, fun _ => b.lr p, (rg 30).trans (if_pos rfl), nx⟩
    · rw [stubCall, if_neg (by simp [p]), run_call_link, v64]
    · split
      · subst r; exact ((rho_keep hT hk ..).2 p).symm
      · rw [b.reg, p]
        by_cases e : r = c.T.sp
        · subst r; rw [(rho_at hF ..).1, (rho_at hF ..).1]; rfl
        · exact rho_move e (.inr ‹_›)

/-- A pop as a single operation. -/
theorem Tri.pop1 {Q : State → Prop} (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) {r sp : Nat} (hs : m.reg c.T.sp = sp)
    (hr : r ≠ c.T.sp ∧ r < 32) (hp : c.rights.stack.1 ≤ sp ∧ sp + pace c.T ≤ c.top + c.over)
    (h : ∀ m' : State, m'.mem = m.mem → (∀ x, x ≠ c.T.sp → x ≠ r → m'.reg x = m.reg x) → m'.reg c.T.sp = sp + pace c.T →
      m'.reg r = Small.load m.mem sp 8 → Q m') : Tri c N m0 [(.op (.pop c.T.sp (pace c.T) r), [sp])] m Q :=
  Tri.pops hN hL hT [r] hs ⟨by simp, fun x y => by rw [List.mem_singleton.1 y]; exact hr⟩ (by simpa using hp) fun m' a _ b d e =>
    h m' a (fun x y z => b.reg x (by simp [y, z])) (by simpa using d) (by simpa using e 0 r rfl)

theorem stub_out (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) {k ok sp ra up pc : Nat} {L : Ops} (g : Good c m0 m)
    (e : (eats ((stubOut c.T k sp ok).map (·.1)) pc L).isSome = true) (hc : Chain c m0 pc L) (ip : m.ip = c.P.code + pc)
    (hd : c.rights.stack.1 + 16 ≤ sp ∧ sp ≤ c.top ∧ sp % 8 = 0)
    (hx : c.T.pushes = true → m.reg 3 = sp ∧ m.reg c.T.sp = sp / 16 * 16 ∧ load m.mem sp 8 = ra)
    (ha : c.T.pushes = false → m.reg c.T.sp = sp - 16 ∧ load m.mem (sp - 16) 8 = ra)
    (hk : ok = 1 ∧ (k = 1 → m.reg 0 % 2 ^ 32 = 1) ∨
      ok = 0 ∧ k = 1 ∧ m.reg 0 % 2 ^ 32 ≠ 1 ∧ load m.mem (sp + c.over) 8 = up ∧ sp + 16 ≤ c.top + c.over) :
    ∃ n m', n ≤ 10 ∧ Steps N n m ((shows c.P.code (stubOut c.T k sp ok) pc L).map .leak) m' ∧ Good c m0 m' ∧ m'.done = m.done ∧
      m'.mem = m.mem ∧ (∀ r, r ∉ c.T.free → r ≠ c.T.sp → m'.reg r = m.reg r) ∧
      (ok = 1 → m'.ip = ra ∧ m'.reg c.T.sp = sp + c.over) ∧ (ok = 0 → m'.ip = up ∧ m'.reg c.T.sp = sp + 16) := by
  have st := hL.stack
  have sz := hL.size
  -- the test of the result
  have test : ∀ (r a : Nat) (m1 : State) (Q : State → Prop), m1.reg 0 = m.reg 0 → m1.reg c.T.sp = a → a = sp - (16 - 2 * over c.T) →
      c.T.sp ≠ 0 ∧ r ≠ c.T.sp ∧ r < 32 → (ok = 0 → c.rights.stack.1 ≤ a ∧ a + pace c.T ≤ c.top + c.over) →
      (∀ m' : State, m'.mem = m1.mem → (∀ x, x ≠ c.T.sp → x ≠ r → x ≠ 0 → m'.reg x = m1.reg x) → m'.reg c.T.sp = a + pace c.T * (1 - ok) → Q m') →
      Tri c N m0 (if k = 1 then [(.op (.get 4 0 (.reg 0)), []),
        (.unless (.cmp 0 (.imm 1)) .eq (.pop c.T.sp (pace c.T) r), [ok, sp - (16 - 2 * over c.T)])] else []) m1 Q := by
    intro r a m1 Q h0 hs ea hr hp h
    split
    · rename_i k1
      refine Tri.cons (Tri.set (d := 0) (v := m.reg 0 % 2 ^ 32) (f := m1.flag) hN (fun x => ?_) ⟨hr.1.symm, by decide⟩
        (by show _ < 2 ^ 64; omega) fun m2 b1 _ b3 => ?_)
      · show some (State.set _ 0 (m1.reg 0 % 2 ^ (8 * 4)), []) = _
        rw [h0]; rfl
      have q : m2.reg 0 = m.reg 0 % 2 ^ 32 := by rw [b3, if_pos rfl]
      have w : ok = (Cond.eq.holds (m2.reg 0) 1).toNat := by
        rw [q]; rcases hk with ⟨x, y⟩ | ⟨x, -, y, -⟩
        · simp [Cond.holds, x, y k1]
        · simp [Cond.holds, x, y]
      have s2 : m2.reg c.T.sp = a := by rw [b3, if_neg hr.1, hs]
      rw [← ea]
      conv => enter [4, 1, 2, 1]; rw [w]
      refine Tri.unless hN hL (.inl ⟨rfl, by decide⟩) (fun z m3 i => ?_) fun z m3 i => ?_
      · rw [z] at w
        exact h m3 (i.2.1.trans b1) (fun x _ _ y => (i.reg x).trans ((b3 x).trans (if_neg y))) (by rw [w]; exact (i.reg _).trans s2)
      · rw [z] at w
        exact Tri.pop1 hN hL hT ((i.reg _).trans s2) hr.2 (hp w) fun m4 c1 c2 c3 _ => h m4 (c1.trans (i.2.1.trans b1))
          (fun x y y' y'' => (c2 x y y').trans ((i.reg x).trans ((b3 x).trans (if_neg y'')))) (by rw [c3, w]; simp)
    · rename_i k1
      have : ok = 1 := by omega
      exact .nil (h m1 rfl (fun _ _ _ _ => rfl) (by rw [hs, this]; rfl))
  have ok2 : ok = 1 ∨ ok = 0 ∧ load m.mem (sp + c.over) 8 = up ∧ sp + 16 ≤ c.top + c.over := hk.imp (·.1) fun h => ⟨h.1, h.2.2.2⟩
  obtain ⟨front, top, ef, co, tri⟩ : ∃ front top, stubOut c.T k sp ok = front ++ [back c.T top] ∧ costs front ≤ 9 ∧
      Tri c N m0 front m fun m' => m'.mem = m.mem ∧ (∀ r, r ∉ c.T.free → r ≠ c.T.sp → m'.reg r = m.reg r) ∧ m'.reg c.T.sp = top ∧
        top + c.over = (if ok = 1 then sp + c.over else sp + 16) ∧
        (if c.T.pushes then load m'.mem top 8 else m'.reg 30) = if ok = 1 then ra else up := by
    rcases hT.cases with ⟨p, e1, -, -, -, -, t0⟩ | ⟨p, e1, -, t1, t0⟩
    · obtain ⟨x1, x2, x3⟩ := hx p
      have ov : c.over = 8 := by simp [Call.over, p]
      have pc : pace c.T = 8 := by simp [pace, p]
      refine ⟨_, _, by unfold stubOut; rfl, by simp only [p, if_true]; split <;> simp [costs, Pat.cost], ?_⟩
      simp only [p, if_true, List.append_nil]
      refine Tri.append (Tri.good fun g => Tri.op (t := m.set c.T.sp sp) hN (fun x => ?_) ?_
        ⟨g.regs.put (by rw [if_pos (by omega)]; omega), g.size, g.fixed⟩ rfl fun m1 i => ?_)
      · show some (State.set _ c.T.sp (m.reg 3 % 2 ^ (8 * 8)), []) = _
        rw [x1, Nat.mod_eq_of_lt (by omega)]; rfl
      · rw [reg_put g.regs.1 (by omega), if_pos rfl]; omega
      have rg := fun r => (i.reg r).trans (reg_put (v := sp) (r := r) g.regs.1 (show c.T.sp < 64 by omega))
      refine test 0 sp m1 _ (by rw [rg, if_neg (by omega)]) (by rw [rg, if_pos rfl]) (by simp [over, p]) (by omega) (by omega)
        fun m2 a1 a2 a3 => ⟨a1.trans i.2.1, fun r y z => ?_, by rw [a3, pc], by split <;> omega, ?_⟩
      · have : r ≠ 0 := fun e => y (e ▸ t0)
        rw [a2 r z this this, rg, if_neg z]
      · rw [a1, i.2.1]
        rcases ok2 with rfl | ⟨rfl, y, -⟩
        · exact x3
        · rw [ov] at y; exact y
    · obtain ⟨x1, x2⟩ := ha p
      have ov : c.over = 0 := by simp [Call.over, p]
      have pc : pace c.T = 16 := by simp [pace, p]
      refine ⟨_, sp + 16 * (1 - ok), by unfold stubOut; congr 2; simp [back, p],
        by simp only [p, Bool.false_eq_true, if_false]; split <;> simp [costs, Pat.cost, pops], ?_⟩
      simp only [p, Bool.false_eq_true, if_false, List.nil_append]
      refine Tri.append (test 30 (sp - 16) m _ rfl x1 (by simp [over, p]) (by omega) (by omega) fun m2 a1 a2 a3 => ?_)
      rw [pc] at a3
      refine Tri.pop1 (sp := sp - 16 * ok) hN hL hT (by omega) (by omega) (by omega) fun m3 b1 b2 b3 b4 =>
        ⟨b1.trans a1, fun r y z => ?_, by omega, by split <;> omega, ?_⟩
      · have : r ≠ 30 := fun e => y (e ▸ t1)
        rw [b2 r z this, a2 r z this fun e => y (e ▸ t0)]
      · rw [b4, a1]
        rcases ok2 with rfl | ⟨rfl, y, -⟩
        · exact x2
        · rw [ov] at y; exact y
  rw [ef, List.map_append] at e
  obtain ⟨⟨pc', L'⟩, e⟩ := Option.isSome_iff_exists.1 e
  obtain ⟨q, l, e1, e2⟩ := eats_append e
  obtain ⟨n, m1, h1, h2, h3, h4, h5, h6, a1, a2, a3, a4, a5⟩ := tri pc L q l e1 hc ip g
  obtain ⟨m2, b1, b2, b3, b4, b5, -, b7⟩ := back_step hN hL hT h5 a3 (by
    have ov : c.over ≤ 8 := by unfold Call.over; split <;> omega
    rcases ok2 with o | o
    · rw [if_pos o] at a4; omega
    · rw [if_neg (by omega)] at a4; omega) a5 (by
    rw [show [(back c.T top).1] = [back c.T top].map (·.1) from rfl, e2]; rfl) h4 h3
  refine ⟨n + 1, m2, by omega, (h2.trans b1).cast rfl (by rw [ef, shows_append e1, List.map_append]), b3, b4.trans h6, b5.trans a1,
    fun r x y => by rw [b7, if_neg y, a2 r x y], fun o => ?_, fun o => ?_⟩
  · rw [b2, b7, if_pos rfl, a4, if_pos o, if_pos o]; exact ⟨rfl, rfl⟩
  · rw [b2, b7, if_pos rfl, a4, if_neg (by omega), if_neg (by omega)]; exact ⟨rfl, rfl⟩

end Small
