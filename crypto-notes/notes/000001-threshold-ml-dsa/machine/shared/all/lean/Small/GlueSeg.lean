import Small.GlueSegA
import Small.WalkZero
/-! Runs of the patterns with jumps. -/
namespace Small
open Threshold Threshold.Processor
open Lang
attribute [local irreducible] load store

variable {c : Call} {N : Next} {m0 : Array Nat} {m : State} {Q : State → Prop}
theorem toNat_decide (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by by_cases h : p <;> simp [h]
theorem eats_op {o : Mop} {w : List Nat} {pc n : Nat} {l : Ops} :
    eats ([(Pat.op o, w)].map (·.1)) pc ((o, n) :: l) = some (pc + n, l) := by
  rw [List.map_cons, List.map_nil, eats_one]; simp [Pat.eat]
theorem jump_step (hN : Covers c N) (hL : Lay c m0.size) {pc n o q x y : Nat} {k : Cond} (d : Dec c m0 pc (.jump (some k) o) n)
    (ip : m.ip = c.P.code + pc) (hf : Fixed c m0 m) (f : m.flag = some (x, y)) (ht : target (pc + n) o = q) (hq : q ≤ c.I.bytes.length) :
    Steps N 1 m [.leak [c.P.code + pc, (k.holds x y).toNat]] { m with ip := c.P.code + if k.holds x y then q else pc + n } := by
  have z := hL.size
  have cd := hL.read (inside_code (c := c) (Nat.le_refl _) (Nat.le_refl _))
  refine d.step' hN ip hf (.inl rfl) ?_
  have g : (c.P.code + (pc + n) + o) % 2 ^ 64 = c.P.code + q := by unfold target at ht; omega
  rw [f]
  cases e : k.holds x y <;> simp only [Mop.run, Option.bind_eq_bind, Option.bind_some, e, g] <;> rfl
theorem cmp_once (hN : Covers c N) {pc n u x y : Nat} {s : Src} (d : Dec c m0 pc (.cmp u s) n) (ip : m.ip = c.P.code + pc) (g : Good c m0 m)
    (hx : m.reg u = x) (hs : s = .imm y ∧ y < 2 ^ 64 ∨ ∃ r, s = .reg r ∧ r < 32 ∧ m.reg r = y) :
    Steps N 1 m [.leak [c.P.code + pc]] { m with flag := some (x, y), ip := c.P.code + (pc + n) } := by
  subst hx
  refine d.step' hN ip g.fixed (.inl rfl) ?_
  rcases hs with ⟨rfl, h⟩ | ⟨r, rfl, h, rfl⟩
  · have k : y % 2 ^ (8 * 8) = y := Nat.mod_eq_of_lt h
    simp only [Mop.run, Src.val, k, Option.bind_eq_bind, Option.bind_some]; rfl
  · have w := g.regs.2 r
    rw [if_pos h] at w
    have k : State.reg { m with ip := c.P.code + (pc + n) } r % 2 ^ (8 * 8) = m.reg r := Nat.mod_eq_of_lt w
    simp only [Mop.run, Src.val, k, Option.bind_eq_bind, Option.bind_some]; rfl

/-- Zeros from a to b. -/
theorem Tri.wipe (hN : Covers c N) (hL : Lay c m0.size) {k u v z a b : Nat} (hk : 0 < k ∧ k ≤ 16 ∧ a ≤ b ∧ (b - a) % k = 0)
    (hu : u < 32 ∧ v < 32 ∧ u ≠ v ∧ u ≠ z ∧ u ≠ c.T.sp) (hr : m.reg u = a ∧ m.reg v = b ∧ m.reg z = 0)
    (hw : inside c.rights.write a (b - a) = true)
    (h : ∀ m' : State, But [u] a b m m' → m'.reg u = b → (∀ x, a ≤ x → x < b → rd m'.mem x = 0) → Q m') :
    Tri c N m0 [(.wipe k u v z, [a, b])] m Q := fun pc L pc' L' e hc ip g => by
  rw [List.map_cons, List.map_nil, eats_one] at e
  rw [shows_one]
  unfold Pat.eat at e
  split at e <;> try contradiction
  rename_i e0
  cases e0
  split at e <;> cases e
  rename_i e
  obtain ⟨rfl, rfl, rfl, rfl, e1, e2⟩ := e
  obtain ⟨d1, d2, hc⟩ := hc
  have last := hc.2.2.2.2
  have s1 := cmp_once hN d1 ip g hr.1 (.inr ⟨v, rfl, hu.2.1, hr.2.1⟩)
  have s2 := jump_step (m := { m with flag := some (a, b), ip := _ }) hN hL d2 rfl g.fixed rfl e1 last.le
  have sz := hL.size
  have wb := hL.write hw
  have dv : k * ((b - a) / k) = b - a := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk.2.2.2)
  simp only [Pat.shows, List.getD_cons_zero, List.getD_cons_succ]
  generalize (b - a) / k = n at dv
  cases n with
  | zero =>
    have e : a = b := by omega
    subst e
    have t : Cond.ge.holds a a = true := decide_eq_true (Nat.le_refl _)
    rw [t] at s2
    exact ⟨2, _, by simp [costs, Pat.cost], (s1.trans s2).cast rfl (by simp [Nat.add_assoc]), rfl, last, ⟨g.regs, g.size, g.fixed⟩, rfl,
      h _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hr.1 (by omega)⟩
  | succ j =>
    have e : k * (j + 1) = k * j + k := Nat.mul_succ ..
    have jk : j + 1 ≤ k * (j + 1) := Nat.le_mul_of_pos_left _ hk.1
    have t : Cond.ge.holds a b = false := decide_eq_false (by omega)
    rw [t] at s2
    have eb : a + k * (0 + j + 1) = b := by rw [Nat.zero_add]; omega
    obtain ⟨m', a1, a2, a3, a4, a5, a6⟩ := zero_loop hL hN hc e2 hk.1 (by omega) hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2 a j 0
      { m with flag := some (a, b), ip := _ } g.regs.1 g.size g.fixed rfl hr.1 (eb ▸ hr.2.1) hr.2.2 (dv ▸ hw)
    rw [eb] at a3 a6
    have R : ∀ x, m'.reg x = (m.set u b).reg x := fun x => by rw [State.reg, a3]; rfl
    have S := g.regs.put (d := u) (v := b) (by rw [if_pos hu.1]; omega)
    have M : ∀ x, ¬(a ≤ x ∧ x < b) → rd m'.mem x = rd m.mem x := fun x hx => (a6 x).trans (if_neg hx)
    refine ⟨_, m', ?_, ((s1.trans s2).trans a1).cast rfl ?_, a2, last,
      ⟨⟨a3 ▸ S.1, fun r => R r ▸ S.2 r⟩, a5.trans g.size, fun x hx => ?_⟩, a4,
      h _ ⟨fun x hx => ?_, M⟩ ?_ fun x p q => (a6 x).trans (if_pos ⟨p, q⟩)⟩
    · simp only [costs, Pat.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    · simp only [List.range_eq_range', List.map_cons, List.map_flatMap, List.map_nil, Nat.add_assoc, Nat.zero_add, Nat.add_lt_add_iff_right]
      simp [toNat_decide]
    · rw [M x fun p => hL.rw hx (inside_sub hw p.1 (by omega))]; exact g.fixed x hx
    · rw [R, reg_put g.regs.1 (by omega), if_neg (by simpa using hx)]
    · rw [R, reg_put g.regs.1 (by omega), if_pos rfl]
/-- The comparison of u with y; the operation o is left out if the condition holds. -/
theorem Tri.unless (hN : Covers c N) (hL : Lay c m0.size) {u y : Nat} {s : Src} {k : Cond} {o : Mop} {w : List Nat}
    (hs : s = .imm y ∧ y < 2 ^ 64 ∨ ∃ r, s = .reg r ∧ r < 32 ∧ m.reg r = y)
    (h1 : k.holds (m.reg u) y = true → ∀ m' : State, Is { m with flag := some (m.reg u, y) } m' → Q m')
    (h0 : k.holds (m.reg u) y = false → ∀ m' : State, Is { m with flag := some (m.reg u, y) } m' → Tri c N m0 [(.op o, w)] m' Q) :
    Tri c N m0 [(.unless (.cmp u s) k o, (k.holds (m.reg u) y).toNat :: w)] m Q := fun pc L pc' L' e hc ip g => by
  rw [List.map_cons, List.map_nil, eats_one] at e
  rw [shows_one]
  unfold Pat.eat at e
  split at e <;> try contradiction
  rename_i e0
  cases e0
  split at e <;> cases e
  rename_i e
  obtain ⟨rfl, rfl, rfl, e1⟩ := e
  obtain ⟨d1, d2, hc⟩ := hc
  have s1 := cmp_once hN d1 ip g rfl hs
  have s2 := jump_step (m := { m with flag := some (m.reg u, y), ip := _ }) hN hL d2 rfl g.fixed rfl e1 hc.2.le
  simp only [Pat.shows, List.headD_cons, List.drop_succ_cons, List.drop_zero]
  cases t : Cond.holds (m.reg u) y _ <;> rw [t] at s2
  · obtain ⟨n, m', a1, a2, a3⟩ := (fun x (hx : _ = _) => h0 t { m with flag := some (m.reg u, y), ip := x } ⟨rfl, rfl, rfl⟩ _ _ _ _
      eats_op hc hx ⟨g.regs, g.size, g.fixed⟩) _ rfl
    rw [shows_one] at a2
    exact ⟨_, m', by simp only [costs, Pat.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega,
      ((s1.trans s2).trans a2).cast rfl (by simp [Pat.shows, Nat.add_assoc]), a3⟩
  · exact ⟨2, _, by simp [costs, Pat.cost], (s1.trans s2).cast rfl (by simp [Nat.add_assoc]), rfl, hc.2, ⟨g.regs, g.size, g.fixed⟩, rfl,
      h1 t _ ⟨rfl, rfl, rfl⟩⟩

theorem burn_loop (hN : Covers c N) (hL : Lay c m0.size) {pc k z o n1 n2 n3 n4 : Nat} (hT : c.T.sp < 32 ∧ c.T.sp ≠ 7)
    (hz : (if z < 32 then 8 else 16) = k ∧ z ≠ c.T.sp ∧ z ≠ 7)
    (d1 : Dec c m0 pc (.push c.T.sp k z) n1) (d2 : Dec c m0 (pc + n1) (.lea 7 (at0 7 (2 ^ 64 - 1))) n2)
    (d3 : Dec c m0 (pc + n1 + n2) (.cmp 7 (.imm 0)) n3) (d4 : Dec c m0 (pc + n1 + n2 + n3) (.jump (some .ne) o) n4)
    (ho : target (pc + n1 + n2 + n3 + n4) o = pc) (sp j i : Nat) (m : State) (g : Good c m0 m) (ip : m.ip = c.P.code + pc)
    (hs : m.reg c.T.sp = sp - k * i) (h7 : m.reg 7 = j + 1) (h0 : m.reg z = 0)
    (hb : c.rights.stack.1 + k * (i + j + 1) ≤ sp ∧ sp ≤ c.top + c.over) :
    ∃ m', Steps N (4 * (j + 1)) m ((List.range' i (j + 1)).flatMap fun x => [.leak [c.P.code + pc, sp - k * (x + 1), 0],
        .leak [c.P.code + (pc + n1)], .leak [c.P.code + (pc + n1 + n2)], .leak [c.P.code + (pc + n1 + n2 + n3), (decide (x < i + j)).toNat]]) m' ∧
      m'.ip = c.P.code + (pc + n1 + n2 + n3 + n4) ∧ Good c m0 m' ∧ m'.done = m.done ∧
      But [c.T.sp, 7] (sp - k * (i + j + 1)) (sp - k * i) m m' ∧ m'.reg c.T.sp = sp - k * (i + j + 1) ∧ m'.reg 7 = 0 ∧
      ∀ x, sp - k * (i + j + 1) ≤ x → x < sp - k * i → rd m'.mem x = 0 := by
  induction j using Nat.strongRecOn generalizing i m with
  | _ j ih =>
  have e1 : k * (i + j + 1) = k * i + k * j + k := by rw [Nat.mul_succ, Nat.mul_add]
  have e3 : k * (i + 1) = k * i + k := Nat.mul_succ ..
  have st := hL.stack.2
  have hk : c.rights.stack.1 + k ≤ sp - k * i ∧ sp - k * i ≤ c.top + c.over := by omega
  have s1 := d1.step' hN ip g.fixed (.inr (.inl rfl)) (push_run hL hs hk hz.1)
  have g1 := g.push (v := m.reg z) hL ⟨hT.1, Nat.le_refl k⟩ hk
  rw [h0] at s1 g1
  let M := store m.mem (sp - k * i - k) 0 k
  let m1 := m.set c.T.sp (sp - k * i - k)
  have R1 : ∀ x, m1.reg x = if x = c.T.sp then sp - k * i - k else m.reg x := fun x => reg_put g.regs.1 (by omega)
  have R2 : ∀ x, (m1.set 7 j).reg x = if x = 7 then j else m1.reg x := fun x => reg_put g1.regs.1 (by omega)
  have w7 := g.regs.2 7
  rw [if_pos (by omega), h7] at w7
  have g2 : ∀ f x, Good c m0 { m1.set 7 j with mem := M, flag := f, ip := x } := fun _ _ =>
    have k := g1.set (d := 7) (v := j) (by rw [if_pos (by omega)]; omega)
    ⟨k.regs, k.size, k.fixed⟩
  have s2 := d2.step' (m := { m1 with mem := M, ip := _ }) (t := { m1.set 7 j with mem := M, ip := c.P.code + (pc + n1 + n2) }) (w := [])
    hN rfl g1.fixed (.inl ((R2 _).trans (if_neg hT.2)).symm) (by
      have : m1.reg 7 = j + 1 := by rw [R1, if_neg hT.2.symm, h7]
      have k : (m1.reg 7 + 0 <<< 0 + (2 ^ 64 - 1)) % 2 ^ 64 = j := by rw [this, Nat.zero_shiftLeft]; omega
      rw [← k]; rfl)
  have r7 : (m1.set 7 j).reg 7 = j := (R2 7).trans (if_pos rfl)
  have s3 := cmp_once (x := j) hN d3 rfl (g2 m.flag _) r7 (.inl ⟨rfl, by decide⟩)
  have s4 := jump_step (m := { m1.set 7 j with mem := M, flag := some (j, 0), ip := _ }) hN hL d4 rfl (g2 none 0).fixed rfl ho
    (by have := d1.fit; omega)
  have s := ((s1.trans s2).trans s3).trans s4
  have hM : ∀ y, rd M y = if sp - k * i - k ≤ y ∧ y < sp - k * i then 0 else rd m.mem y := fun y => by
    show rd (store m.mem _ 0 k) y = _
    rw [rd_store, g.size]
    by_cases q : sp - k * i - k ≤ y ∧ y < sp - k * i
    · rw [if_pos q, if_pos (by omega), Nat.zero_div]
    · rw [if_neg q, if_neg (by omega)]
  have B : ∀ x, x ∉ [c.T.sp, 7] → (m1.set 7 j).reg x = m.reg x := fun x hx => by
    simp only [List.mem_cons, not_or] at hx
    rw [R2, if_neg hx.2.1, R1, if_neg hx.1]
  have P : (m1.set 7 j).reg c.T.sp = sp - k * (i + 1) := by rw [R2, if_neg hT.2, R1, if_pos rfl]; omega
  cases j with
  | zero =>
    rw [show Cond.ne.holds 0 0 = false from rfl] at s
    refine ⟨_, s.cast rfl (by simp [e3, Nat.sub_sub]), rfl, g2 _ _, rfl, ⟨B, fun y hy => ?_⟩, P, r7, fun y p q => ?_⟩
    · exact (hM y).trans (if_neg (by omega))
    · exact (hM y).trans (if_pos (by omega))
  | succ j =>
    rw [show Cond.ne.holds (j + 1) 0 = true by simp [Cond.holds]] at s
    have e4 : i + 1 + j + 1 = i + (j + 1) + 1 := by omega
    have e5 : k * (j + 1) = k * j + k := Nat.mul_succ ..
    obtain ⟨m', a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih j (by omega) (i + 1) _ (g2 (some (j + 1, 0)) _) rfl P r7
      ((B z (by simp [hz])).trans h0) (e4 ▸ hb)
    rw [e4] at a5 a6 a8
    refine ⟨m', (s.trans a1).cast (by omega) ?_, a2, a3, a4, ⟨fun x hx => (a5.reg x hx).trans (B x hx), fun y hy => ?_⟩, a6, a7,
      fun y p q => ?_⟩
    · rw [List.range'_succ (n := j + 1), List.flatMap_cons, show i + 1 + j = i + (j + 1) by omega]
      simp [e3, Nat.sub_sub]
    · exact (a5.mem y (by omega)).trans ((hM y).trans (if_neg (by omega)))
    · by_cases k : y < sp - k * (i + 1)
      · exact a8 y p k
      · exact (a5.mem y (by omega)).trans ((hM y).trans (if_pos (by omega)))
/-- b pushes of zero from sp on down. -/
theorem Tri.burn (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) {sp b : Nat} (hs : m.reg c.T.sp = sp)
    (hr : m.reg 7 = b ∧ m.reg 0 = 0 ∧ m.reg 32 = 0) (hb : 0 < b ∧ c.rights.stack.1 + pace c.T * b ≤ sp ∧ sp ≤ c.top + c.over)
    (h : ∀ m' : State, But [c.T.sp, 7] (sp - pace c.T * b) sp m m' → m'.reg c.T.sp = sp - pace c.T * b → m'.reg 7 = 0 →
      (∀ x, sp - pace c.T * b ≤ x → x < sp → rd m'.mem x = 0) → Q m') :
    Tri c N m0 [(.burn c.T.sp (pace c.T) (if c.T.pushes then 0 else 32) 7, [sp, b])] m Q := fun pc L pc' L' e hc ip g => by
  rw [List.map_cons, List.map_nil, eats_one] at e
  rw [shows_one]
  obtain ⟨t1, t2, t3, -⟩ := hT.sp
  have hz : (if (if c.T.pushes then 0 else 32) < 32 then 8 else 16) = pace c.T ∧ (if c.T.pushes then 0 else 32) ≠ c.T.sp ∧
      (if c.T.pushes then 0 else 32) ≠ 7 ∧ m.reg (if c.T.pushes then 0 else 32) = 0 := by
    unfold pace; cases c.T.pushes <;> simp [hr] <;> omega
  generalize (if c.T.pushes then 0 else 32) = z at *
  generalize pace c.T = k at *
  unfold Pat.eat at e
  split at e <;> try contradiction
  rename_i e0
  cases e0
  split at e <;> cases e
  rename_i e
  obtain ⟨rfl, rfl, rfl, e1⟩ := e
  obtain ⟨d1, d2, d3, d4, hc⟩ := hc
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  have w7 := g.regs.2 7
  rw [if_pos (by omega), hr.1] at w7
  obtain ⟨m', a1, a2, a3, a4, a5, a6, a7, a8⟩ := burn_loop hN hL ⟨t1, t3⟩ ⟨hz.1, hz.2.1, hz.2.2.1⟩ d1 d2 d3 d4 e1 sp j 0 m g ip hs hr.1
    hz.2.2.2 (by rw [Nat.zero_add]; exact hb.2)
  rw [Nat.zero_add] at a5 a6 a8
  refine ⟨_, m', ?_, a1.cast rfl ?_, a2, hc, a3, a4, h m' a5 a6 a7 a8⟩
  · simp only [costs, Pat.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [Pat.shows, List.getD_cons_zero, List.getD_cons_succ, List.range_eq_range', List.map_cons, List.map_flatMap, List.map_nil,
      Nat.add_assoc, Nat.zero_add, Nat.add_lt_add_iff_right]
    simp [toNat_decide]

end Small
