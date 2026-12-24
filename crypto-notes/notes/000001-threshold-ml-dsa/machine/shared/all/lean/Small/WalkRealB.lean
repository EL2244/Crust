import Small.WalkRealA
/-! Reads, writes, addresses and lanes as one operation. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store
variable {x : Scope} {E E' : Num} {s s' : Ir.St} {m : State} {l : List Mop} {os : List (List Nat)} {ws : List Nat}

theorem digit_lt {p q B C : Nat} (hp : p < B) (hq : q < C) : p + B * q < B * C :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right hp _) (by rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq)
theorem whole {w v : Nat} (h : v < 2 ^ (w * (128 / w))) : v < 2 ^ 128 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _))
theorem lanes_comm {f : Nat → Nat → Nat} (hf : ∀ a b, f a b = f b a) {w k a b : Nat} : lanes f w k a b = lanes f w k b a := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => rw [lanes, lanes, hf, ih]
theorem lanes_lt {f : Nat → Nat → Nat} {w : Nat} (hf : ∀ a b, a < 2 ^ w → b < 2 ^ w → f a b < 2 ^ w) (k a b : Nat) :
    lanes f w k a b < 2 ^ (w * k) := by
  induction k generalizing a b with
  | zero => exact Nat.one_pos
  | succ k ih =>
    have p := hf _ _ (Nat.mod_lt a (Nat.two_pow_pos w)) (Nat.mod_lt b (Nat.two_pow_pos w))
    rw [lanes, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (w * k))]
    exact digit_lt p (ih _ _)
theorem splat_lt {w a : Nat} (ha : a < 2 ^ w) (k : Nat) : splat w a k < 2 ^ (w * k) := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => rw [splat, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (w * k))]; exact digit_lt ha ih
variable {op op' : Alu} {n n' w w' d e u a : Nat} {b : Opd} {v : Src} {q : Adr} {z : Ref}
theorem real_low (ok : x.Ok) (h : Inv x E s m) (he : E.real x.F (.low n d a) (.get n' e v :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.low n d a).run x.c.P.code x.fp s = some (s', ws)) : One x (.low n d a) (.get n' e v) E' os s' ws m := by
  obtain ⟨z, val, y⟩ := h
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  obtain ⟨rfl, k1, k2, k3⟩ := k
  cases r
  exact ⟨_, rfl, fun f => ⟨_, by simp only [Mop.run, y.isSrc ok z k3, Ins.loud, Bool.false_eq_true, if_false, List.append_nil]; rfl,
    Inv.new ⟨z, val, y⟩ ok k2 (low_fits (mod_lt64 k1)) (new_lt hn), rfl⟩⟩
theorem real_lea (ok : x.Ok) (h : Inv x E s m) (he : E.real x.F (.lea d z) (.lea e q :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.lea d z).run x.c.P.code x.fp s = some (s', ws)) : One x (.lea d z) (.lea e q) E' os s' ws m := by
  obtain ⟨c, val, y⟩ := h
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  simp only [Ins.run] at r
  split at r <;> cases r
  rename_i g
  exact ⟨_, rfl, fun f => ⟨_, by simp only [Mop.run, y.isAdr c k.2 g]; rfl, Inv.new ⟨c, val, y⟩ ok k.1 (low_fits g) (new_lt hn), rfl⟩⟩
theorem real_get (ok : x.Ok) (h : Inv x E s m) (he : E.real x.F (.get n d z) (.get n' e (.mem q) :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.get n d z).run x.c.P.code x.fp s = some (s', ws)) : One x (.get n d z) (.get n' e (.mem q)) E' os s' ws m := by
  obtain ⟨c, val, y⟩ := h
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  obtain ⟨rfl, k1, k2⟩ := k
  simp only [Ins.run] at r
  split at r <;> cases r
  rename_i g
  obtain ⟨a1, a2, a3⟩ := c.readable ok g
  have sz := ok.lay.size
  have p := y.isAdr c k1 (by rw [c.size] at a3; omega)
  have l := load_lt (m := s.mem) (a := z.at x.fp s) (n := n)
  have fin : Inv x (E.new d e) (s.set d (load s.mem (z.at x.fp s) n)) (m.set e (load s.mem (z.at x.fp s) n)) := by
    rcases k2 with ⟨k2, k3⟩ | ⟨k2, k3⟩
    · exact Inv.new ⟨c, val, y⟩ ok k3 (low_fits (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by omega)))) (new_lt hn)
    · exact Inv.new ⟨c, val, y⟩ ok k3 (ok.wide k3 (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by omega)))) (new_lt hn)
  exact ⟨_, rfl, fun f => ⟨_, by simp only [Mop.run, Src.val, p, a1, a2, if_true]; rfl, fin, rfl⟩⟩
theorem real_put (ok : x.Ok) (h : Inv x E s m) (he : E.real x.F (.put n z b) (.put n' q u :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.put n z b).run x.c.P.code x.fp s = some (s', ws)) : One x (.put n z b) (.put n' q u) E' os s' ws m := by
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  obtain ⟨rfl, k1, k2⟩ := k
  simp only [Ins.run] at r
  split at r <;> cases r
  rename_i g
  have a1 := h.1.writable ok g
  have a3 := ok.lay.write a1
  have sz := ok.lay.size
  obtain ⟨val, y⟩ := h.2
  exact ⟨_, rfl, fun f => ⟨_, by simp only [Mop.run, y.isAdr h.1 k1 (by omega), a1, if_true, y.isReg h.1 k2]; rfl, h.store ok g, rfl⟩⟩
theorem real_vec (ok : x.Ok) (h : Inv x E s m) (he : E.real x.F (.vec op w d a (.var n)) (.vec op' w' e u (.reg n') :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.vec op w d a (.var n)).run x.c.P.code x.fp s = some (s', ws)) : One x (.vec op w d a (.var n)) (.vec op' w' e u (.reg n')) E' os s' ws m := by
  obtain ⟨c, val, y⟩ := h
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  obtain ⟨rfl, rfl, k1, k2⟩ := k
  cases r
  refine ⟨_, rfl, fun f => ⟨_, ?_, Inv.new ⟨c, val, y⟩ ok k1 (ok.wide k1 (whole (lanes_lt (fun _ _ => op.eval_lt) _ _ _))) (new_lt hn), rfl⟩⟩
  rcases k2 with ⟨p, q⟩ | ⟨j, p, q⟩
  · simp only [Mop.run, y.isReg c p, y.isReg c q]; rfl
  · simp only [Mop.run, y.isReg c p, y.isReg c q]
    rw [lanes_comm fun _ _ => eval_comm j _]; rfl
theorem real_shift (ok : x.Ok) (h : Inv x E s m) (he : E.real x.F (.vec op w d a (.lit n)) (.vec op' w' e u (.imm n') :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.vec op w d a (.lit n)).run x.c.P.code x.fp s = some (s', ws)) : One x (.vec op w d a (.lit n)) (.vec op' w' e u (.imm n')) E' os s' ws m := by
  obtain ⟨c, val, y⟩ := h
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  obtain ⟨rfl, rfl, rfl, k0, k1, k2⟩ := k
  cases r
  exact ⟨_, rfl, fun f => ⟨_, by simp only [Mop.run, y.isReg c k2]; rfl, Inv.new ⟨c, val, y⟩ ok k1 (ok.wide k1 (whole (lanes_lt
    (fun _ _ p _ => op.eval_lt p (Nat.lt_trans k0 Nat.lt_two_pow_self)) _ _ _))) (new_lt hn), rfl⟩⟩
theorem real_dup (ok : x.Ok) (h : Inv x E s m) (he : E.real x.F (.dup w d a) (.dup w' e u :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.dup w d a).run x.c.P.code x.fp s = some (s', ws)) : One x (.dup w d a) (.dup w' e u) E' os s' ws m := by
  obtain ⟨c, val, y⟩ := h
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  obtain ⟨rfl, k1, k2⟩ := k
  cases r
  exact ⟨_, rfl, fun f => ⟨_, by simp only [Mop.run, y.isReg c k2]; rfl,
    Inv.new ⟨c, val, y⟩ ok k1 (ok.wide k1 (whole (splat_lt (Nat.mod_lt _ (Nat.two_pow_pos w)) _))) (new_lt hn), rfl⟩⟩

end Small
