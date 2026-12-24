import Small.GlueEntry
/-! The first part of the entry: lemmas. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

variable {c : Call} {N : Next} {m0 : Array Nat} {m : State} {Q : State → Prop}
theorem code_le (hL : Lay c m0.size) : c.P.code + c.I.bytes.length + 2 ^ 33 ≤ 2 ^ 64 := by
  have := hL.read (inside_code (a := c.P.code) (k := c.I.bytes.length) (Nat.le_refl _) (Nat.le_refl _))
  have := hL.size
  omega
theorem Tri.nop (hN : Covers c N) (hL : Lay c m0.size) (h : ∀ m', Is m m' → Q m') : Tri c N m0 [(.op (.jump none 0), [])] m Q :=
  fun pc L pc' L' e a b g0 => by
  rw [List.map_cons, List.map_nil, eats_one] at e
  rw [shows_one]
  rcases L with _ | ⟨⟨o', n⟩, l⟩
  · cases e
  · simp only [Pat.eat] at e
    split at e <;> cases e
    rename_i e; subst e
    have f := a.1.fit
    have k := code_le hL
    refine ⟨1, { m with ip := c.P.code + (pc + n) }, Nat.le_refl _, a.1.step' hN b g0.fixed (.inl rfl) ?_, rfl, a.2,
      ⟨g0.regs, g0.size, g0.fixed⟩, rfl, h _ ⟨rfl, rfl, rfl⟩⟩
    simp only [Mop.run, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
theorem pushes_fst (T : Target) (v : Nat → Nat) (rs : List Nat) (sp : Nat) :
    (pushes T v rs sp).map (·.1) = rs.map fun r => .op (.push T.sp (pace T) r) := by
  induction rs generalizing sp with
  | nil => rfl
  | cons r rs ih => simp [pushes, ih]
theorem entryIn_fst (T : Target) (ns : Nat) (v : Nat → Nat) (top work : Nat) :
    (entryIn T ns v top work).map (·.1) = (entryIn T ns (fun _ => 0) 0 0).map (·.1) := by
  simp [entryIn, pushes_fst, List.map_flatMap, Function.comp_def]
theorem sum_ones {α : Type} (l : List α) : (l.map fun _ => 1).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
theorem sum_pairs (n : Nat) : ((List.range n).flatMap fun _ => [1, 1]).sum = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.sum_append, ih]; simp; omega
theorem entryIn_cost (T : Target) (ns : Nat) (v : Nat → Nat) (top work : Nat) :
    costs (entryIn T ns v top work) = 3 + (stored T).length + (T.args.length - 2) + 2 * ns := by
  have e : (pushes T v (stored T) top).map (·.1.cost) = (stored T).map fun _ => 1 := by
    have := congrArg (List.map Pat.cost) (pushes_fst T v (stored T) top)
    rw [List.map_map, List.map_map] at this
    exact this
  have one : ∀ o, (Pat.op o).cost = 1 := fun _ => rfl
  simp only [costs, entryIn, List.map_append, List.map_cons, List.map_nil, List.map_map, List.map_flatMap, Function.comp_def, e, one,
    List.sum_append, List.sum_cons, List.sum_nil, sum_ones, sum_pairs, List.length_zipIdx, List.length_drop, List.cons_append]
  omega

/-- The first n arguments val lie in the frame; s is the state at the start, M the memory after the pushes. -/
structure Filled (c : Call) (s : State) (M : Array Nat) (val : Nat → Nat) (n : Nat) (m : State) : Prop where
  fp : m.reg c.T.fp = c.P.work
  sp : m.reg c.T.sp = c.low
  reg : ∀ r, r ≠ c.T.fp → r ≠ c.T.sp → r ≠ 0 → m.reg r = s.reg r
  mem : ∀ x, ¬(c.P.work ≤ x ∧ x < c.P.work + 128) → rd m.mem x = rd M x
  slot : ∀ j < n, load m.mem (c.P.work + 8 * j) 8 = val j
variable {s : State} {M : Array Nat} {val : Nat → Nat} {n : Nat}
theorem Tri.slot (hN : Covers c N) (hL : Lay c m0.size) (hw : 128 ≤ c.work) (h : Filled c s M val n m) (hn : n < 16) {r off : Nat}
    (ho : off = 8 * n) (hr : r < 32 ∧ m.reg r = val n) (k : ∀ m', Filled c s M val (n + 1) m' → Q m') :
    Tri c N m0 [(.op (.put 8 (at0 c.T.fp off) r), [c.P.work + off])] m Q := .good fun g => by
  subst ho
  have iw : inside c.rights.write (c.P.work + 8 * n) 8 = true := inside_work (by omega) (by omega)
  refine Tri.store hN hL (by rw [h.fp]) iw fun m' e _ er => k _ ⟨(er _).trans h.fp, (er _).trans h.sp,
    fun r a b d => (er r).trans (h.reg r a b d), fun x hx => by rw [e, rd_store_out (by omega)]; exact h.mem x hx, fun j hj => ?_⟩
  rw [e]
  by_cases z : j = n
  · subst z
    have := g.regs.2 r
    rw [if_pos hr.1] at this
    rw [load_store (by rw [g.size]; exact hL.write iw), Nat.mod_eq_of_lt this, hr.2]
  · rw [load_store_out (by omega)]; exact h.slot j (by omega)
theorem Tri.slots (hN : Covers c N) (hL : Lay c m0.size) (hw : 128 ≤ c.work) (rs : List Nat) : ∀ (k : Nat) (m : State),
    Filled c s M val (k + 1) m → k + 1 + rs.length ≤ 16 →
    (∀ j r, rs[j]? = some r → r < 32 ∧ r ≠ c.T.fp ∧ r ≠ c.T.sp ∧ r ≠ 0 ∧ s.reg r = val (k + 1 + j)) →
    Tri c N m0 ((rs.zipIdx k).map fun (r, j) => (.op (.put 8 (at0 c.T.fp (8 * j + 8)) r), [c.P.work + (8 * j + 8)])) m
      (Filled c s M val (k + 1 + rs.length)) := by
  induction rs with
  | nil => exact fun k m h _ _ => .nil h
  | cons r rs ih =>
    intro k m h hl hr
    rw [List.length_cons] at hl
    obtain ⟨a1, a2, a3, a4, a5⟩ := hr 0 r rfl
    rw [List.zipIdx_cons, List.map_cons]
    refine Tri.cons (Tri.slot hN hL hw h (by omega) (by omega) ⟨a1, (h.reg r a2 a3 a4).trans a5⟩ fun m' h' => ?_)
    refine (ih (k + 1) m' h' (by omega) fun j r e => ?_).mono fun _ _ i => by
      rw [List.length_cons, show k + 1 + (rs.length + 1) = k + 1 + 1 + rs.length by omega]; exact i
    rw [show k + 1 + 1 + j = k + 1 + (j + 1) by omega]
    exact hr (j + 1) r e
theorem Tri.spill (hN : Covers c N) (hL : Lay c m0.size) (hw : 128 ≤ c.work) (h0 : c.T.fp ≠ 0 ∧ c.T.sp ≠ 0) {A d : Nat}
    (hd : c.low + d = c.top + over c.T) (h : Filled c s M val A m) : ∀ ns, A + ns ≤ 16 →
    (∀ j < ns, inside c.rights.read (c.top + over c.T + 8 * j) 8 = true ∧ Small.load m0 (c.top + over c.T + 8 * j) 8 = val (A + j)) →
    Tri c N m0 ((List.range ns).flatMap fun j =>
      [(.op (.get 8 0 (.mem (at0 c.T.sp (d + 8 * j)))), [c.top + over c.T + 8 * j]),
       (.op (.put 8 (at0 c.T.fp (8 * (A + j))) 0), [c.P.work + 8 * (A + j)])]) m (Filled c s M val (A + ns)) := by
  intro ns
  induction ns with
  | zero => exact fun _ _ => .nil h
  | succ j ih =>
    intro hl hv
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine Tri.append ((ih (by omega) fun i hi => hv i (by omega)).mono fun m1 g i => ?_)
    obtain ⟨v1, v2⟩ := hv j (by omega)
    refine Tri.cons (Tri.load hN hL ⟨h0.2.symm, by decide⟩ (by rw [i.sp]; omega) (inside_left v1) fun m2 e _ er => ?_)
    refine Tri.slot hN hL hw (n := A + j) ⟨?_, ?_, fun r a b z => ?_, e ▸ i.mem, e ▸ i.slot⟩ (by omega) rfl ⟨by decide, ?_⟩ fun _ k => k
    · rw [er, if_neg h0.1, i.fp]
    · rw [er, if_neg h0.2, i.sp]
    · rw [er, if_neg z, i.reg r a b z]
    · rw [er, if_pos rfl, ← v2]
      exact load_same fun x a b => g.fixed x (inside_sub v1 a (by omega))

/-- The call of the body. -/
theorem call_once (hN : Covers c N) (hL : Lay c m0.size) (hs : c.T.sp < 32 ∧ c.T.sp ≠ 30) {pc n off to sp : Nat}
    (hc : Dec c m0 pc (.call (if c.T.pushes then some c.T.sp else none) (.imm off)) n) (ht : target (pc + n) off = to)
    (hp : to ≤ c.I.bytes.length) (g : Good c m0 m) (ip : m.ip = c.P.code + pc) (e : m.reg c.T.sp = sp)
    (hr : c.rights.stack.1 + over c.T ≤ sp ∧ sp ≤ c.top) :
    ∃ t, Steps N 1 m [.leak ((c.P.code + pc) :: if c.T.pushes then [sp - 8, c.P.code + (pc + n)] else [])] t ∧
      t.ip = c.P.code + to ∧ Good c m0 t ∧ t.done = m.done ∧ t.reg c.T.sp = sp - over c.T ∧
      (∀ r, r ≠ c.T.sp → (c.T.pushes = false → r ≠ 30) → t.reg r = m.reg r) ∧
      (if c.T.pushes then load t.mem (sp - over c.T) 8 else t.reg 30) = c.P.code + (pc + n) ∧
      ∀ x, ¬(sp - over c.T ≤ x ∧ x < sp) → rd t.mem x = rd m.mem x := by
  have f := hc.fit
  have k := code_le hL
  have st := hL.stack
  have sz := hL.size
  have tg : (c.P.code + (pc + n) + off % 2 ^ (8 * 8)) % 2 ^ 64 = c.P.code + to := by unfold target at ht; omega
  have lt : c.P.code + (pc + n) < 2 ^ 64 := by omega
  cases hpu : c.T.pushes
  · have ov : over c.T = 0 := by simp [over, hpu]
    rw [hpu] at hc
    have er := fun r => reg_put (m := m) (d := 30) (v := c.P.code + (pc + n)) (r := r) g.regs.1 (by decide)
    refine ⟨{ m.set 30 (c.P.code + (pc + n)) with ip := c.P.code + to }, hc.step' hN ip g.fixed (.inr (.inl rfl)) ?_, rfl,
      ⟨g.regs.put (d := 30) lt, g.size, g.fixed⟩, rfl, ?_, fun r _ b => ?_, ?_, fun _ _ => rfl⟩
    · simp only [Mop.run, Src.val, Bool.false_eq_true, if_false, Option.bind_eq_bind, Option.bind_some, Option.pure_def, tg]; rfl
    · exact (er _).trans (by rw [if_neg hs.2, e, ov]; rfl)
    · exact (er _).trans (if_neg (b rfl))
    · exact (er _).trans (if_pos rfl)
  · have ov : over c.T = 8 := by simp [over, hpu]
    have ov' : c.over = 8 := by simp [Call.over, hpu]
    rw [hpu] at hc
    rw [ov] at hr ⊢
    have er := fun r => reg_put (m := m) (d := c.T.sp) (v := sp - 8) (r := r) g.regs.1 (by omega)
    have sd : Sized (m.set c.T.sp (sp - 8)) := g.regs.put (by rw [if_pos hs.1]; omega)
    have ins : inside [c.rights.stack] (sp - 8) 8 = true := inside_stack (by omega) (by omega)
    obtain ⟨M, hM⟩ : ∃ M, store m.mem (sp - 8) (c.P.code + (pc + n)) 8 = M := ⟨_, rfl⟩
    have m1 : M.size = m0.size := by rw [← hM, size_store, g.size]
    have m2 : ∀ x, ¬(sp - 8 ≤ x ∧ x < sp) → rd M x = rd m.mem x := fun x hx => by rw [← hM, rd_store_out (by omega)]
    have m3 : load M (sp - 8) 8 = c.P.code + (pc + n) := by rw [← hM, load_store (by rw [g.size]; omega), Nat.mod_eq_of_lt lt]
    refine ⟨{ m.set c.T.sp (sp - 8) with mem := M, ip := c.P.code + to },
      hc.step' hN ip g.fixed (.inr (.inl rfl)) ?_, rfl, ⟨⟨sd.1, sd.2⟩, m1, fun x hx => ?_⟩,
      rfl, (er _).trans (if_pos rfl), fun r a _ => (er r).trans (if_neg a), m3, m2⟩
    · have e' : State.reg { m with ip := c.P.code + (pc + n) } c.T.sp = sp := e
      simp only [Mop.run, Src.val, pushed, if_true, e', ins, show 8 ≤ sp by omega, and_self, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, tg, hM]
      rfl
    · rw [← g.fixed x hx, ← m2 x fun d => hL.st (a := x) (by omega) (by omega) (inside_left hx)]

end Small
