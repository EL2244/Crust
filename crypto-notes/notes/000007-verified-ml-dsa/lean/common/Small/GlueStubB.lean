import Small.GlueStubA
/-! The call in the stub, and the way back. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir

variable {c : Call} {N : Next} {m0 : Array Nat} {m m1 : State}
theorem rho_move {T : Target} {k v shell vs fp sp a b lr lr' r} (h : r ≠ T.sp) (h' : T.pushes = true ∨ r ≠ 30) :
    rho T k v shell vs fp sp a lr r = rho T k v shell vs fp sp b lr' r := by
  rcases h' with h' | h' <;> simp [rho, h, h']
theorem rho_at {T : Target} {k : Nat} (hF : Fits T k) (v shell vs fp sp a lr) :
    rho T k v shell vs fp sp a lr T.sp = a ∧ rho T k v shell vs fp sp a lr T.fp = fp ∧ rho T k v shell vs fp sp a lr (via T) = shell.getD k 0 ∧
    rho T k v shell vs fp sp a lr (arg T 0) = shell.getD 0 0 ∧ (∀ j < arity k, j ≠ 0 → rho T k v shell vs fp sp a lr (arg T j) = vs.getD j 0) ∧
    ∀ r, r ∉ T.free ++ T.own → r ≠ T.sp → r ≠ T.fp → (T.pushes = true → r ≠ 3 ∧ r ≠ 10) → (T.pushes = false → r ≠ 30) →
      rho T k v shell vs fp sp a lr r = v r := by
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
theorem rho_keep {T : Target} (hT : Two T) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 2) (v shell vs fp sp a lr) :
    (T.pushes = true → rho T k v shell vs fp sp a lr 3 = sp) ∧ (T.pushes = false → rho T k v shell vs fp sp a lr 30 = lr) := by
  have : k = 1 ∨ k = 2 := by omega
  rcases hT with rfl | rfl <;> rcases this with rfl | rfl <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first | exact absurd h (by decide) | rfl

theorem run_call_push {R : Rights} {f} {s v x : Nat} (h : 8 ≤ m.reg s ∧ inside [R.stack] (m.reg s - 8) 8 = true) :
    (Mop.call (some s) (.reg v)).run R { m with ip := x } f = some ({ m.set s (m.reg s - 8) with
      mem := store m.mem (m.reg s - 8) x 8, ip := m.reg v % 2 ^ (8 * 8) }, [m.reg s - 8, x]) := by
  have h' : 8 ≤ State.reg { m with ip := x } s ∧ inside [R.stack] (State.reg { m with ip := x } s - 8) 8 = true := h
  simp only [Mop.run, Src.val, pushed, Option.bind_eq_bind, Option.bind_some, if_pos h', Option.pure_def, List.nil_append]
  rfl
theorem run_call_link {R : Rights} {f} {v x : Nat} :
    (Mop.call none (.reg v)).run R { m with ip := x } f = some ({ m.set 30 x with ip := m.reg v % 2 ^ (8 * 8) }, []) := rfl
theorem stub_call (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 2) {fp sp ra q n : Nat} {vs : List Nat}
    (hd : c.rights.stack.1 + 16 ≤ sp ∧ sp ≤ c.top ∧ sp % 8 = 0) (hs : c.P.shell.getD k 0 < 2 ^ 64) (g : Good c m0 m1)
    (b : Before c k vs fp sp ra m m1) (d : Dec c m0 q (stubCall c.T) n) (ip : m1.ip = c.P.code + q) :
    ∃ m2, Steps N 1 m1 [.leak ((c.P.code + q) :: if c.T.pushes then [sp / 16 * 16 - 8, c.P.code + (q + n)] else [])] m2 ∧
      m2.ip = c.P.shell.getD k 0 ∧ Good c m0 m2 ∧ m2.flag = m1.flag ∧
      (∀ r, m2.reg r = rho c.T k (rd c.P.regs) c.P.shell vs fp sp (if c.T.pushes then sp / 16 * 16 - 8 else sp - 16) (c.P.code + (q + n)) r) ∧
      (∀ x, ¬(c.rights.stack.1 ≤ x ∧ x < sp) → rd m2.mem x = rd m.mem x) ∧ (c.T.pushes = false → load m2.mem (sp - 16) 8 = ra) ∧
      (if c.T.pushes then load m2.mem (sp / 16 * 16 - 8) 8 else m2.reg 30) = c.P.code + (q + n) ∧ c.P.code + (q + n) < 2 ^ 64 := by
  have hF := hT.fits hk
  obtain ⟨r1, -, r3, -⟩ := rho_at hF (rd c.P.regs) c.P.shell vs fp sp (if c.T.pushes then sp / 16 * 16 else sp - 16) ra
  rw [← b.reg] at r1 r3
  have st := hL.stack
  have sz := hL.size
  have ft := d.fit
  have cd := hL.read (inside_code (c := c) (a := c.P.code) (k := c.I.bytes.length) (Nat.le_refl _) (Nat.le_refl _))
  have nx : c.P.code + (q + n) < 2 ^ 64 := by omega
  have v64 : m1.reg (via c.T) % 2 ^ (8 * 8) = c.P.shell.getD k 0 := by rw [r3]; exact Nat.mod_eq_of_lt hs
  rcases hT.cases with ⟨p, e1, -⟩ | ⟨p, e1, -⟩
  · simp only [p, if_true] at r1 ⊢
    have ov : c.over = 8 := by simp [Call.over, p]
    have cn : 8 ≤ m1.reg c.T.sp ∧ inside [c.rights.stack] (m1.reg c.T.sp - 8) 8 = true := ⟨by omega, inside_stack (by omega) (by omega)⟩
    obtain ⟨M, hM⟩ : ∃ M, M = store m1.mem (sp / 16 * 16 - 8) (c.P.code + (q + n)) 8 := ⟨_, rfl⟩
    have rg := fun r => reg_put (m := m1) (d := c.T.sp) (v := sp / 16 * 16 - 8) (r := r) g.regs.1 (by omega)
    refine ⟨{ m1.set c.T.sp (sp / 16 * 16 - 8) with mem := M, ip := c.P.shell.getD k 0 }, d.step' hN ip g.fixed (.inr (.inl rfl)) ?_, rfl,
      ⟨g.regs.put (d := c.T.sp) (v := sp / 16 * 16 - 8) (by rw [if_pos (by omega)]; omega), by show M.size = _; rw [hM, size_store, g.size], fun a x => ?_⟩,
      rfl, fun r => (rg r).trans ?_, fun x y => ?_, nofun, ?_, nx⟩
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
    refine ⟨{ m1.set 30 (c.P.code + (q + n)) with ip := c.P.shell.getD k 0 }, d.step' hN ip g.fixed (.inr (.inl rfl)) ?_, rfl,
      ⟨g.regs.put (d := 30) nx, g.size, g.fixed⟩, rfl, fun r => (rg r).trans ?_, b.mem, fun _ => b.lr p, (rg 30).trans (if_pos rfl), nx⟩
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

theorem stub_out (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) {sp ra pc : Nat} {L : Ops} (g : Good c m0 m)
    (e : (eats ((stubOut c.T sp).map (·.1)) pc L).isSome = true) (hc : Chain c m0 pc L) (ip : m.ip = c.P.code + pc)
    (hd : c.rights.stack.1 + 16 ≤ sp ∧ sp ≤ c.top ∧ sp % 8 = 0)
    (hx : c.T.pushes = true → m.reg 3 = sp ∧ m.reg c.T.sp = sp / 16 * 16 ∧ load m.mem sp 8 = ra)
    (ha : c.T.pushes = false → m.reg c.T.sp = sp - 16 ∧ load m.mem (sp - 16) 8 = ra) :
    ∃ n m', n ≤ 2 ∧ Steps N n m ((shows c.P.code (stubOut c.T sp) pc L).map .leak) m' ∧ Good c m0 m' ∧
      m'.mem = m.mem ∧ (∀ r, r ∉ c.T.free → r ≠ c.T.sp → m'.reg r = m.reg r) ∧ m'.ip = ra ∧ m'.reg c.T.sp = sp + c.over := by
  have st := hL.stack
  have sz := hL.size
  obtain ⟨front, ef, co, tri⟩ : ∃ front, stubOut c.T sp = front ++ [back c.T sp] ∧ costs front ≤ 1 ∧
      Tri c N m0 front m fun m' => m'.mem = m.mem ∧ (∀ r, r ∉ c.T.free → r ≠ c.T.sp → m'.reg r = m.reg r) ∧ m'.reg c.T.sp = sp ∧
        (if c.T.pushes then load m'.mem sp 8 else m'.reg 30) = ra := by
    refine ⟨_, rfl, by split <;> simp [costs, Pat.cost, pops], ?_⟩
    rcases hT.cases with ⟨p, e1, -⟩ | ⟨p, e1, -, t1⟩
    · obtain ⟨x1, x2, x3⟩ := hx p
      simp only [p, if_true]
      refine Tri.op (t := m.set c.T.sp sp) hN (fun x => ?_) ?_ ⟨g.regs.put (by rw [if_pos (by omega)]; omega), g.size, g.fixed⟩ fun m1 i => ?_
      · show some (State.set _ c.T.sp (m.reg 3 % 2 ^ (8 * 8)), []) = _
        rw [x1, Nat.mod_eq_of_lt (by omega)]; rfl
      · rw [reg_put g.regs.1 (by omega), if_pos rfl]; omega
      have rg := fun r => (i.reg r).trans (reg_put (v := sp) (r := r) g.regs.1 (show c.T.sp < 64 by omega))
      exact ⟨i.2.1, fun r _ z => by rw [rg, if_neg z], by rw [rg, if_pos rfl], by rw [i.2.1]; exact x3⟩
    · obtain ⟨x1, x2⟩ := ha p
      have pc : pace c.T = 16 := by simp [pace, p]
      simp only [p, Bool.false_eq_true, if_false]
      exact Tri.pop1 hN hL hT x1 (by omega) (by omega) fun m1 b1 b2 b3 b4 =>
        ⟨b1, fun r y z => b2 r z fun e => y (e ▸ t1), by omega, b4.trans x2⟩
  rw [ef, List.map_append] at e
  obtain ⟨⟨pc', L'⟩, e⟩ := Option.isSome_iff_exists.1 e
  obtain ⟨q, l, e1, e2⟩ := eats_append e
  obtain ⟨n, m1, h1, h2, h3, h4, h5, a1, a2, a3, a5⟩ := tri pc L q l e1 hc ip g
  obtain ⟨m2, b1, b2, b3, b5, -, b7⟩ := back_step hN hL hT h5 a3 (by omega) a5 (by
    rw [show [(back c.T sp).1] = [back c.T sp].map (·.1) from rfl, e2]; rfl) h4 h3
  exact ⟨n + 1, m2, by omega, (h2.trans b1).cast rfl (by rw [ef, shows_append e1, List.map_append]), b3, b5.trans a1,
    fun r x y => by rw [b7, if_neg y, a2 r x y], b2, by rw [b7, if_pos rfl]⟩

end Small
