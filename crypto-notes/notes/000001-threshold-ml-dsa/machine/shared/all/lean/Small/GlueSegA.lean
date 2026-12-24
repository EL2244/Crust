import Small.GlueRun
/-! Runs of single operations and of lists of like operations. -/
namespace Small
open Threshold Threshold.Processor
open Lang
attribute [local irreducible] load store

variable {c : Call} {N : Next} {m0 : Array Nat} {m : State} {Q : State → Prop}
/-- m' is m, but for the registers rs, the flags and the memory from a to b. -/
structure But (rs : List Nat) (a b : Nat) (m m' : State) : Prop where
  reg : ∀ r, r ∉ rs → m'.reg r = m.reg r
  mem : ∀ x, ¬(a ≤ x ∧ x < b) → rd m'.mem x = rd m.mem x
theorem Two.sp {T : Target} (h : Two T) : T.sp < 32 ∧ T.sp ≠ 0 ∧ T.sp ≠ 7 ∧ 8 ≤ pace T ∧ pace T ≤ 16 := by
  rcases h with rfl | rfl <;> decide
theorem at0_at {b off x : Nat} (h : m.reg b + off < 2 ^ 64) : (at0 b off).at { m with ip := x } = m.reg b + off := by
  show (m.reg b + 0 <<< 0 + off) % 2 ^ 64 = _
  rw [Nat.zero_shiftLeft]; omega
theorem Good.set (g : Good c m0 m) {d v : Nat} (hv : v < 2 ^ (if d < 32 then 64 else 128)) : Good c m0 (m.set d v) :=
  ⟨g.regs.put hv, g.size, g.fixed⟩
/-- A write that misses all that may only be read. -/
theorem Good.put (g : Good c m0 m) {a v n : Nat} (h : ∀ x, a ≤ x → x < a + n → inside c.rights.read x 1 = true → False) :
    Good c m0 { m with mem := store m.mem a v n } :=
  ⟨g.regs, size_store.trans g.size, fun x hx => by
    show rd (store m.mem a v n) x % 256 = _
    rw [rd_store_out (Decidable.byContradiction fun k => h x (by omega) (by omega) hx)]; exact g.fixed x hx⟩

/-- d := the word at base + off, which may be read. -/
theorem Tri.load (hN : Covers c N) (hL : Lay c m0.size) {d b off a : Nat} (hd : d ≠ c.T.sp ∧ d < 32) (ha : m.reg b + off = a)
    (hr : inside (c.rights.read ++ c.rights.write) a 8 = true)
    (h : ∀ m' : State, m'.mem = m.mem → m'.flag = m.flag → (∀ r, m'.reg r = if r = d then load m.mem a 8 else m.reg r) → Q m') :
    Tri c N m0 [(.op (.get 8 d (.mem (at0 b off))), [a])] m Q := by
  have z := hL.size
  have e : a + 8 ≤ m0.size := by
    rw [inside_append, Bool.or_eq_true] at hr
    exact hr.elim hL.read hL.write
  refine Tri.set (d := d) (v := Small.load m.mem a 8) (f := m.flag) hN (fun x => ?_) ⟨hd.1, by omega⟩ (by rw [if_pos hd.2]; exact load_lt) h
  have k : (at0 b off).at { m with ip := x } = a := (at0_at (by omega)).trans ha
  simp only [Mop.run, Src.val, k, hr, if_true, Option.bind_eq_bind, Option.bind_some]; rfl
/-- n bytes of register r go to base + off, which may be written. -/
theorem Tri.store (hN : Covers c N) (hL : Lay c m0.size) {n r b off a : Nat} (ha : m.reg b + off = a) (hw : inside c.rights.write a n = true)
    (h : ∀ m' : State, m'.mem = store m.mem a (m.reg r) n → m'.flag = m.flag → (∀ r, m'.reg r = m.reg r) → Q m') :
    Tri c N m0 [(.op (.put n (at0 b off) r), [a])] m Q := .good fun g => by
  have z := hL.size
  have e := hL.write hw
  refine Tri.op (t := { m with mem := Small.store m.mem a (m.reg r) n }) hN (fun x => ?_) (.inl rfl)
    (g.put fun x p q k => hL.rw k (inside_sub hw p (by omega))) rfl fun m' k => h m' k.2.1 k.2.2 fun r => k.reg r
  have k : (at0 b off).at { m with ip := x } = a := (at0_at (by omega)).trans ha
  simp only [Mop.run, k, hw, if_true]; rfl
theorem Tri.cmp (hN : Covers c N) {a v : Nat} (hv : v < 2 ^ 64)
    (h : ∀ m' : State, m'.mem = m.mem → m'.flag = some (m.reg a, v) → (∀ r, m'.reg r = m.reg r) → Q m') :
    Tri c N m0 [(.op (.cmp a (.imm v)), [])] m Q := .good fun g => by
  refine Tri.op (t := { m with flag := some (m.reg a, v) }) hN (fun x => ?_) (.inl rfl) ⟨g.regs, g.size, g.fixed⟩ rfl
    fun m' k => h m' k.2.1 k.2.2 fun r => k.reg r
  have k : v % 2 ^ (8 * 8) = v := Nat.mod_eq_of_lt hv
  simp only [Mop.run, Src.val, k, Option.bind_eq_bind, Option.bind_some]; rfl

theorem Tri.clear (hN : Covers c N) {r : Nat} (hr : r ≠ c.T.sp ∧ r < 64)
    (h : ∀ m' : State, m'.mem = m.mem → (∀ x, m'.reg x = if x = r then 0 else m.reg x) → Q m') :
    Tri c N m0 [(.clear r, [])] m Q := fun pc L pc' L' e a b g => by
  rw [List.map_cons, List.map_nil, eats_one] at e
  rcases L with _ | ⟨⟨o, n⟩, l⟩
  · cases e
  · simp only [Pat.eat] at e
    split at e <;> cases e
    rename_i k
    have t : Tri c N m0 [(.op o, [])] m Q := by
      have hv : 0 < 2 ^ (if r < 32 then 64 else 128) := Nat.two_pow_pos _
      unfold clears at k
      split at k
      · rcases Bool.or_eq_true_iff.1 k with k | k <;> obtain rfl := eq_of_beq k
        · refine Tri.set (d := r) (v := 0) (f := none) hN (fun x => ?_) hr hv fun m' p _ q => h m' p q
          simp [Mop.run, Src.val, Alu.eval, Alu.leak, State.reg, State.set]
        · exact Tri.set (d := r) (v := 0) (f := m.flag) hN (fun x => rfl) hr hv fun m' p _ q => h m' p q
      · obtain rfl := eq_of_beq k
        refine Tri.set (d := r) (v := 0) (f := m.flag) hN (fun x => ?_) hr hv fun m' p _ q => h m' p q
        simp [Mop.run, lanes, Alu.eval, State.set]
    have := t pc ((o, n) :: L') (pc + n) L' (by rw [List.map_cons, List.map_nil, eats_one]; simp [Pat.eat]) a b g
    rw [shows_one] at this ⊢
    exact this
theorem Tri.wipes (hN : Covers c N) (rs : List Nat) (hr : ∀ r ∈ rs, r ≠ c.T.sp ∧ r < 64)
    (h : ∀ m' : State, m'.mem = m.mem → (∀ r, m'.reg r = if r ∈ rs then 0 else m.reg r) → Q m') : Tri c N m0 (wipes rs) m Q := by
  induction rs generalizing m with
  | nil => exact .nil (h m rfl fun r => by simp)
  | cons r rs ih =>
    refine Tri.cons (.clear hN (hr r List.mem_cons_self) fun m1 p q => ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) fun m2 p' q' =>
      h m2 (p'.trans p) fun x => ?_)
    rw [q', q]
    by_cases e : x = r <;> by_cases e' : x ∈ rs <;> simp [e, e']

theorem push_run (hL : Lay c m0.size) {sp k r s n x : Nat} (hs : m.reg sp = s) (hk : c.rights.stack.1 + k ≤ s ∧ s ≤ c.top + c.over)
    (hn : (if r < 32 then 8 else 16) = n) : (Mop.push sp k r).run c.rights { m with ip := x } m.flag =
      some ({ m.set sp (s - k) with mem := store m.mem (s - k) (m.reg r) n, ip := x }, [s - k, m.reg r]) := by
  have e := hL.stack.1
  have i : inside [c.rights.stack] (s - k) k = true := inside_stack (by omega) (by omega)
  have hs' : State.reg { m with ip := x } sp = s := hs
  simp only [Mop.run, pushed, hs', i, hn]
  rw [if_pos ⟨by omega, trivial⟩]; rfl
theorem Good.push (g : Good c m0 m) (hL : Lay c m0.size) {sp k s v n : Nat} (h : sp < 32 ∧ n ≤ k)
    (hk : c.rights.stack.1 + k ≤ s ∧ s ≤ c.top + c.over) : Good c m0 { m.set sp (s - k) with mem := store m.mem (s - k) v n } := by
  have := hL.size
  have := hL.stack.2
  exact (g.set (d := sp) (v := s - k) (by rw [if_pos h.1]; omega)).put fun x p q i => hL.st (by omega) (by omega) (inside_left i)
theorem Tri.pushes (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) (v : Nat → Nat) (rs : List Nat) {sp : Nat} (hs : m.reg c.T.sp = sp)
    (hr : ∀ r ∈ rs, r ≠ c.T.sp ∧ r < 32 ∧ m.reg r = v r)
    (hp : c.rights.stack.1 + pace c.T * rs.length ≤ sp ∧ sp ≤ c.top + c.over)
    (h : ∀ m' : State, But [c.T.sp] (sp - pace c.T * rs.length) sp m m' → m'.flag = m.flag → m'.reg c.T.sp = sp - pace c.T * rs.length →
      (∀ j r, rs[j]? = some r → Small.load m'.mem (sp - pace c.T * (j + 1)) 8 = v r) → Q m') :
    Tri c N m0 (pushes c.T v rs sp) m Q := by
  obtain ⟨t1, -, -, t2, t3⟩ := hT.sp
  induction rs generalizing m sp with
  | nil => exact .nil (h m ⟨fun _ _ => rfl, fun _ _ => rfl⟩ rfl hs nofun)
  | cons r rs ih =>
    obtain ⟨r1, r2, r3⟩ := hr r List.mem_cons_self
    have e1 : pace c.T * (r :: rs).length = pace c.T * rs.length + pace c.T := Nat.mul_succ ..
    rw [e1] at hp h
    refine Tri.cons (.good fun g => ?_)
    have hk : c.rights.stack.1 + pace c.T ≤ sp ∧ sp ≤ c.top + c.over := by omega
    have R := fun x => reg_put (v := sp - pace c.T) (r := x) g.regs.1 (show c.T.sp < 64 by omega)
    refine Tri.op (t := { m.set c.T.sp (sp - pace c.T) with mem := Small.store m.mem (sp - pace c.T) (m.reg r) 8 }) hN
      (fun x => r3 ▸ push_run hL hs hk (if_pos r2)) (.inr (.inl rfl)) (g.push hL ⟨t1, t2⟩ hk) rfl fun m1 k => ?_
    have R1 : ∀ x, m1.reg x = if x = c.T.sp then sp - pace c.T else m.reg x := fun x => (k.reg x).trans (R x)
    have M1 : m1.mem = Small.store m.mem (sp - pace c.T) (m.reg r) 8 := k.2.1
    refine ih ((R1 _).trans (if_pos rfl)) (fun x hx => ?_) (by omega) fun m2 b f s l => h m2 ⟨fun x hx => ?_, fun x hx => ?_⟩
      (f.trans k.2.2) (by omega) fun j x e => ?_
    · obtain ⟨a1, a2, a3⟩ := hr x (List.mem_cons_of_mem _ hx)
      exact ⟨a1, a2, by rw [R1, if_neg a1, a3]⟩
    · rw [b.reg x hx, R1, if_neg (by simpa using hx)]
    · rw [b.mem x (by omega), M1, rd_store_out (by omega)]
    · cases j with
      | zero =>
        cases e
        have z := hL.stack.2
        have w := g.regs.2 r
        rw [if_pos r2] at w
        rw [Nat.zero_add, Nat.mul_one, load_same (m' := m1.mem) fun i p q => by rw [b.mem i (by omega)], M1,
          load_store (by rw [g.size]; omega), Nat.mod_eq_of_lt w, r3]
      | succ j =>
        rw [← l j x e, Nat.mul_succ (pace c.T) (j + 1), Nat.sub_sub, Nat.add_comm (pace c.T)]
theorem Tri.pops (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) (rs : List Nat) {sp : Nat} (hs : m.reg c.T.sp = sp)
    (hr : rs.Nodup ∧ ∀ r ∈ rs, r ≠ c.T.sp ∧ r < 32) (hp : c.rights.stack.1 ≤ sp ∧ sp + pace c.T * rs.length ≤ c.top + c.over)
    (h : ∀ m' : State, m'.mem = m.mem → m'.flag = m.flag → But (c.T.sp :: rs) 0 0 m m' → m'.reg c.T.sp = sp + pace c.T * rs.length →
      (∀ j r, rs[j]? = some r → m'.reg r = Small.load m.mem (sp + pace c.T * j) 8) → Q m') :
    Tri c N m0 (pops c.T rs sp) m Q := by
  obtain ⟨t1, -, -, t2, t3⟩ := hT.sp
  induction rs generalizing m sp with
  | nil => exact .nil (h m rfl rfl ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hs nofun)
  | cons r rs ih =>
    obtain ⟨r1, r2⟩ := hr.2 r List.mem_cons_self
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hr.1
    have e1 : pace c.T * (r :: rs).length = pace c.T * rs.length + pace c.T := Nat.mul_succ ..
    rw [e1] at hp h
    refine Tri.cons (.good fun g => ?_)
    have z := hL.size
    have st := hL.stack
    have g1 := g.set (d := c.T.sp) (v := sp + pace c.T) (by rw [if_pos t1]; omega)
    have R : ∀ x, ((m.set c.T.sp (sp + pace c.T)).set r (Small.load m.mem sp 8)).reg x =
        if x = r then Small.load m.mem sp 8 else if x = c.T.sp then sp + pace c.T else m.reg x := fun x => by
      rw [reg_put g1.regs.1 (by omega), reg_put g.regs.1 (by omega)]
    have S := (R c.T.sp).trans ((if_neg r1.symm).trans (if_pos rfl))
    refine Tri.op (t := (m.set c.T.sp (sp + pace c.T)).set r (Small.load m.mem sp 8)) hN (fun x => ?_) (.inr (.inr (by rw [S, hs]; omega)))
      (g1.set (by rw [if_pos r2]; exact load_lt)) rfl fun m1 k => ?_
    · have i : inside [c.rights.stack] sp (pace c.T) = true := inside_stack hp.1 (by omega)
      have hs' : State.reg { m with ip := x } c.T.sp = sp := hs
      simp only [Mop.run, popped, hs', i, if_true, Option.bind_eq_bind, Option.bind_some]; rfl
    have M1 : m1.mem = m.mem := k.2.1
    refine ih ((k.reg _).trans S) ⟨n2, fun x hx => hr.2 x (List.mem_cons_of_mem _ hx)⟩ (by omega) fun m2 p f b s l =>
      h m2 (p.trans M1) (f.trans k.2.2) ⟨fun x hx => ?_, fun x _ => by rw [p, M1]⟩ (by omega) fun j x e => ?_
    · simp only [List.mem_cons, not_or] at hx
      rw [b.reg x (by simp [hx]), k.reg, R, if_neg hx.2.1, if_neg hx.1]
    · cases j with
      | zero => cases e; rw [b.reg r (by simp [r1, n1]), k.reg, R, if_pos rfl]; rfl
      | succ j => rw [l j x e, M1, Nat.mul_succ, Nat.add_assoc, Nat.add_comm (pace c.T)]
/-- The return, as the last operation. -/
theorem back_step (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) {sp ra pc : Nat} {L : Ops} (g : Good c m0 m) (hs : m.reg c.T.sp = sp)
    (hp : c.rights.stack.1 ≤ sp ∧ sp ≤ c.top) (hb : (if c.T.pushes then load m.mem sp 8 else m.reg 30) = ra)
    (e : (eats [(back c.T sp).1] pc L).isSome = true) (hc : Chain c m0 pc L) (ip : m.ip = c.P.code + pc) :
    ∃ m', Steps N 1 m ((shows c.P.code [back c.T sp] pc L).map .leak) m' ∧ m'.ip = ra ∧ Good c m0 m' ∧ m'.done = m.done ∧
      m'.mem = m.mem ∧ m'.flag = m.flag ∧ ∀ r, m'.reg r = if r = c.T.sp then sp + c.over else m.reg r := by
  obtain ⟨t1, -⟩ := hT.sp
  rw [eats_one] at e
  have z := hL.size
  have st := hL.stack
  unfold back Call.over at *
  have ov : c.over = if c.T.pushes then 8 else 0 := rfl
  rcases L with _ | ⟨⟨o, n⟩, l⟩
  · split at e <;> cases e
  cases hp' : c.T.pushes <;> simp only [hp', if_true, Bool.false_eq_true, if_false] at * <;> simp only [Pat.eat] at e <;>
    split at e <;> try cases e
  all_goals rename_i e'; subst e'; rw [shows_one]
  · refine ⟨{ m with ip := ra }, hc.1.step' hN ip g.fixed (w := []) (.inl rfl) (by rw [← hb]; rfl), rfl, ⟨g.regs, g.size, g.fixed⟩,
      rfl, rfl, rfl, fun r => ?_⟩
    split
    · rename_i k; rw [k]; exact hs
    · rfl
  · have g1 := g.set (d := c.T.sp) (v := sp + 8) (by rw [if_pos t1]; omega)
    have R := fun x => reg_put (v := sp + 8) (r := x) g.regs.1 (show c.T.sp < 64 by omega)
    refine ⟨{ m.set c.T.sp (sp + 8) with ip := ra }, hc.1.step' hN ip g.fixed (w := [sp]) (.inr (.inr ?_)) ?_, rfl,
      ⟨g1.regs, g1.size, g1.fixed⟩, rfl, rfl, rfl, R⟩
    · show m.reg c.T.sp < (m.set c.T.sp (sp + 8)).reg c.T.sp ∧ (m.set c.T.sp (sp + 8)).reg c.T.sp ≤ _
      rw [R, if_pos rfl, hs]; omega
    · have i : inside [c.rights.stack] sp 8 = true := inside_stack hp.1 (by omega)
      have hs' : State.reg { m with ip := c.P.code + (pc + n) } c.T.sp = sp := hs
      simp only [Mop.run, popped, hs', i, if_true, Option.bind_eq_bind, Option.bind_some, hb]; rfl

end Small
