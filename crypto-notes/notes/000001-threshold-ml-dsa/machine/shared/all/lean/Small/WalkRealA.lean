import Small.WalkFree
/-! Arithmetic as one operation. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store
variable {x : Scope} {E E' : Num} {s s' : Ir.St} {m : State} {l : List Mop} {os : List (List Nat)} {ws : List Nat}

/-- The operation o carries out i, which leads to s' and reveals ws. -/
def One (x : Scope) (i : Ins) (o : Mop) (E' : Num) (os : List (List Nat)) (s' : Ir.St) (ws : List Nat) (m : State) : Prop :=
  ∃ off, os = [off] ∧ ∀ f, ∃ m', o.run x.c.rights m f = some (m', off.map (x.fp + ·) ++ if i.loud then ws else []) ∧
    Inv x E' s' m' ∧ m'.ip = m.ip
theorem new_lt {y d : Nat} (h : (E.new y d).n < 2 ^ 64) : E.n + 4 < 2 ^ 70 := Nat.lt_trans h (by decide)
theorem leak_loud (op : Alu) (w p q : Nat) : (if loud w op then op.leak w p q else []) = op.leak w p q := by
  cases op <;> simp [loud, Alu.leak]
theorem leak_quiet {op : Alu} {w p q : Nat} (h : loud w op = false) : op.leak w p q = [] := by rw [← leak_loud, h]; rfl
theorem eval_comm {op : Alu} (h : commutes op = true) (p : Nat) {w q : Nat} : op.eval w p q = op.eval w q p := by
  cases op <;> cases h <;> simp only [Alu.eval]
  · rw [Nat.add_comm]
  · rw [Nat.mul_comm]
  · exact Nat.and_comm ..
  · exact Nat.or_comm ..
  · exact Nat.xor_comm ..
theorem set_comm {i j p q : Nat} (h : i ≠ j) : (m.set j p).set i q = (m.set i q).set j p := by
  simp only [State.set, wr, Array.setIfInBounds_comm _ _ h.symm]
theorem two_regs (ok : x.Ok) (h : Inv x E s m) {lo u : Nat} {a b : Opd} (k2 : x.F.okd lo false = true) (k4 : u < 32)
    (k5 : E.isReg x.F lo a = true) (k6 : E.isReg x.F u b = true) :
    m.reg lo = a.val s ∧ m.reg u = b.val s ∧ a.val s < 2 ^ 64 ∧ b.val s < 2 ^ 64 := by
  obtain ⟨z, val, y⟩ := h
  have p := z.regs.1.2 lo
  have q := z.regs.1.2 u
  rw [if_pos (Nat.not_le.1 fun j => nomatch (ok.okd k2).2.2.2.2.2.2 j), y.isReg z k5] at p
  rw [if_pos k4, y.isReg z k6] at q
  exact ⟨y.isReg z k5, y.isReg z k6, p, q⟩

variable {op op' : Alu} {w w' d e u hi lo : Nat} {a b : Opd} {v : Src} {q : Adr}
theorem real_alu (ok : x.Ok) (h : Inv x E s m) (he : E.real x.F (.alu op w d a b) (.alu op' w' e u v :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.alu op w d a b).run x.c.P.code x.fp s = some (s', ws)) : One x (.alu op w d a b) (.alu op' w' e u v) E' os s' ws m := by
  obtain ⟨z, val, y⟩ := h
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  obtain ⟨rfl, rfl, hw, hd, k⟩ := k
  simp only [Ins.run] at r
  split at r <;> cases r
  rename_i nz
  have w8 : 8 * (w / 8) = w := by omega
  have lt := op.eval_lt (Nat.mod_lt (a.val s) (Nat.two_pow_pos w)) (Nat.mod_lt (b.val s) (Nat.two_pow_pos w))
  have l' : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨_, rfl, fun f => ⟨_, ?_, (Inv.new ⟨z, val, y⟩ ok hd (low_fits (by omega)) (new_lt hn)).ip m.ip none, rfl⟩⟩
  rcases k with ⟨p, q⟩ | ⟨c, nl, p, q⟩
  · simp only [Mop.run, y.isSrc ok z q, y.isReg z p, w8, Option.bind_eq_bind, Option.bind_some, if_neg nz]
    exact congrArg (fun l => some (_, _ ++ l)) (leak_loud op w _ _).symm
  · have nd : ¬(op = .div ∧ a.val s % 2 ^ w = 0) := fun g => by rw [g.1] at c; cases c
    have nl' : loud w op = false := by simpa using nl
    simp only [Mop.run, y.isSrc ok z q, y.isReg z p, w8, Option.bind_eq_bind, Option.bind_some, if_neg nd, Ins.loud, nl',
      leak_quiet nl']
    rw [eval_comm c (b.val s % 2 ^ w)]; rfl
theorem Val.isSum {val : Nat → Nat} (y : Val x val E s m) (ok : x.Ok) (z : Base x s m) (k : E.isSum x.F q a b = true) :
    q.at m = (a.val s % 2 ^ 64 + b.val s % 2 ^ 64) % 2 ^ 64 := by
  simp only [Num.isSum, Bool.and_eq_true] at k
  have p := k.2
  unfold Adr.at
  rw [y.isReg z k.1]
  split at p
  · rename_i i
    have := y.isSrc ok z p
    simp only [Src.val, Option.some.injEq, Prod.mk.injEq] at this
    simp only [i, Option.elim_none, Nat.zero_shiftLeft]; omega
  · rename_i i
    simp only [Bool.and_eq_true, beq_iff_eq] at p
    simp only [i, Option.elim_some, p.1.1, p.1.2, y.isReg z p.2, Nat.shiftLeft_zero]; omega
theorem real_add (ok : x.Ok) (h : Inv x E s m) (he : E.real x.F (.alu .add 64 d a b) (.lea e q :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.alu .add 64 d a b).run x.c.P.code x.fp s = some (s', ws)) : One x (.alu .add 64 d a b) (.lea e q) E' os s' ws m := by
  obtain ⟨z, val, y⟩ := h
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  cases r
  refine ⟨_, rfl, fun f => ⟨_, ?_, Inv.new ⟨z, val, y⟩ ok k.1 (low_fits (Nat.mod_lt _ (by decide))) (new_lt hn), rfl⟩⟩
  suffices g : q.at m = (a.val s % 2 ^ 64 + b.val s % 2 ^ 64) % 2 ^ 64 by rw [Mop.run, g]; rfl
  exact k.2.elim (y.isSum ok z) fun k => (y.isSum ok z k).trans (by rw [Nat.add_comm])
theorem real_sub (ok : x.Ok) (h : Inv x E s m) (he : E.real x.F (.alu .sub 64 d a b) (.lea e q :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.alu .sub 64 d a b).run x.c.P.code x.fp s = some (s', ws)) : One x (.alu .sub 64 d a b) (.lea e q) E' os s' ws m := by
  obtain ⟨z, val, y⟩ := h
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  cases r
  refine ⟨_, rfl, fun f => ⟨_, ?_, Inv.new ⟨z, val, y⟩ ok k.1 (low_fits (Nat.mod_lt _ (by decide))) (new_lt hn), rfl⟩⟩
  suffices g : q.at m = (a.val s % 2 ^ 64 + 2 ^ 64 - b.val s % 2 ^ 64) % 2 ^ 64 by rw [Mop.run, g]; rfl
  have := y.isSrc ok z k.2.2.2.2
  have j := k.2.2.2.1
  simp only [Src.val, Option.some.injEq, Prod.mk.injEq] at this
  simp only [Adr.at, y.isReg z k.2.1, k.2.2.1, Option.elim_none, Nat.zero_shiftLeft]; omega
theorem real_mul2 (ok : x.Ok) (h : Inv x E s m) (he : E.real x.F (.alu .mulh 64 d a b) (.mul2 hi lo u :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.alu .mulh 64 d a b).run x.c.P.code x.fp s = some (s', ws)) : One x (.alu .mulh 64 d a b) (.mul2 hi lo u) E' os s' ws m := by
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  cases r
  obtain ⟨p, q, g, g'⟩ := two_regs ok h k2 k4 k5 k6
  have lt := Alu.mulh.eval_lt (w := 64) g g'
  refine ⟨_, rfl, fun f => ⟨_, ?_, (Inv.new (h.kill ok k2 (v := a.val s * b.val s % 2 ^ 64) (low_fits (Nat.mod_lt _ (by decide)))) ok k1
    (low_fits (by rw [Nat.mod_eq_of_lt g, Nat.mod_eq_of_lt g']; exact lt)) (new_lt hn)).ip m.ip none, rfl⟩⟩
  simp only [Mop.run, p, q, Nat.mod_eq_of_lt g, Nat.mod_eq_of_lt g']; rfl
theorem real_div2 (ok : x.Ok) (h : Inv x E s m) (he : E.real x.F (.alu .div 64 d a b) (.div2 hi lo u :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.alu .div 64 d a b).run x.c.P.code x.fp s = some (s', ws)) : One x (.alu .div 64 d a b) (.div2 hi lo u) E' os s' ws m := by
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  obtain ⟨k1, k2, k3, k4, k0, k5, k6⟩ := k
  simp only [Ins.run] at r
  split at r <;> cases r
  rename_i nz
  obtain ⟨p, q, g, g'⟩ := two_regs ok h k2 k4 k5 k6
  rw [Nat.mod_eq_of_lt g'] at nz
  have z : m.reg hi = 0 := h.2.elim fun val y => by rw [y.reg h.1 (by omega), k0]; rfl
  have ps : 0 < b.val s := Nat.pos_of_ne_zero fun j => nz ⟨trivial, j⟩
  have lt := Alu.div.eval_lt (w := 64) g g'
  refine ⟨_, rfl, fun f => ⟨_, ?_, (Inv.new (h.kill ok k1 (v := a.val s % b.val s) (low_fits (Nat.lt_trans (Nat.mod_lt _ ps) g'))) ok k2
    (low_fits (by rw [Nat.mod_eq_of_lt g, Nat.mod_eq_of_lt g']; exact lt)) (new_lt hn)).ip m.ip none, rfl⟩⟩
  simp only [Mop.run, p, q, z, Nat.mod_eq_of_lt g, Nat.mod_eq_of_lt g', if_pos ps, Nat.zero_mul, Nat.zero_add, set_comm k3]; rfl

end Small
