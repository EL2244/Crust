import Small.LowDef
import Lang.WfExpr
import Lang.Words
/-! Single operations and addresses. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {E : Env} {enter : Fn → Nat → Ir.St → Out} {fp frame n n' : Nat} {s s' s'' : Ir.St}

theorem Same.refl (n : Nat) (s : Ir.St) : Same n s s := ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem Same.trans (h : Same n s s') (h' : Same n' s' s'') (hn : n ≤ n') : Same n s s'' :=
  ⟨h'.mem.trans h.mem, h'.read.trans h.read, h'.write.trans h.write, h'.done.trans h.done,
    fun y hy => (h'.var y (by omega)).trans (h.var y hy)⟩
theorem Same.mono (h : Same n' s s') (hn : n ≤ n') : Same n s s' := (Same.refl n s).trans h hn
theorem Same.set {y v : Nat} (h : n ≤ y) : Same n s (s.set y v) :=
  ⟨rfl, rfl, rfl, rfl, fun z hz => if_neg (by omega)⟩
theorem Same.opd {o : Opd} (h : Same n s s') (ho : o.below n) : o.val s' = o.val s := by
  cases o with
  | var y => exact h.var y ho
  | lit _ => rfl
theorem Ir.Opd.below.mono {o : Opd} (h : o.below n) (hn : n ≤ n') : o.below n' := by
  cases o with
  | var y => exact Nat.lt_of_lt_of_le h hn
  | lit _ => trivial
theorem var_set_same (s : Ir.St) (y v : Nat) : (s.set y v).var y = v := if_pos rfl
theorem var_set_ne (s : Ir.St) {y z : Nat} (v : Nat) (h : z ≠ y) : (s.set y v).var z = s.var z := if_neg h
theorem exec_seq {a b : Code} {t u : Events} {x : Bool} (h : exec E enter fp frame a s = some (t, false, s'))
    (h' : exec E enter fp frame b s' = some (u, x, s'')) : exec E enter fp frame (.seq a b) s = some (t ++ u, x, s'') := by
  rw [Ir.exec, h, Out.andThen, h']; rfl
theorem exec_exit {a b : Code} {t : Events} (h : exec E enter fp frame a s = some (t, true, s')) :
    exec E enter fp frame (.seq a b) s = some (t, true, s') := by
  rw [Ir.exec, h]; rfl
theorem exec_skip : exec E enter fp frame .skip s = some ([], false, s) := by rw [Ir.exec]
theorem exec_mov (d : Nat) (o : Opd) : exec E enter fp frame (.ins (.mov d o)) s = some ([], false, s.set d (o.val s)) := by
  rw [Ir.exec]; rfl
theorem noLeak_leaks (u : List (List Nat)) : noLeak (u.map .leak) = [] := by
  induction u with
  | nil => rfl
  | cons a u ih => exact ih
theorem guard_some {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  unfold guard at h
  split at h
  · assumption
  · cases h
theorem nb_bits (w : W) : 2 ^ (8 * nb w) = w.lim := by cases w <;> rfl
theorem shl_sh (i : Nat) (w : W) : i <<< sh w = i * nb w := Nat.shiftLeft_eq ..

theorem Holds.same {a : Nat} {w : W} {A : Array Nat} (h : Holds s a w A) (k : Same n s s') : Holds s' a w A := by
  unfold Holds; rw [k.mem, k.read, k.write]; exact h
theorem Leads.same {c : Acc} {a len : Nat} (h : Leads c n fp s a len) (k : Same n' s s') (hn : n ≤ n') : Leads c n fp s' a len := by
  refine ⟨?_, (k.opd (h.low.2.mono hn)).trans h.len, h.low⟩
  rw [← h.at_]
  cases hb : c.base with
  | none => rfl
  | some y => exact congrArg (· + _) (k.var y (Nat.lt_of_lt_of_le (h.low.1 y hb) hn))
theorem Leads.mono {c : Acc} {a len : Nat} (h : Leads c n fp s a len) (hn : n ≤ n') : Leads c n' fp s a len := by
  exact ⟨h.at_, h.len, fun y hy => Nat.lt_of_lt_of_le (h.low.1 y hy) hn, h.low.2.mono hn⟩
theorem TabAt.same {C : Cfg} {base : Nat} {T : Table} (h : TabAt C base s T) (k : Same n s s') : TabAt C base s' T :=
  fun off ho => (h off ho).same k
theorem View.same {x d live v} (h : View x n d live v s) (k : Same n' s s') (hn : n ≤ n') : View x n d live v s' := by
  refine ⟨fun y a b => ?_, h.low, fun a c hc => ⟨(h.arr a c hc).1.same k hn, (h.arr a c hc).2.same k⟩, by rw [k.read, k.write]; exact h.ends⟩
  rw [k.var _ (by have := h.low; omega)]; exact h.vars y a b
theorem only_true (e : Expr) : e.only fun _ => True := by
  induction e with
  | bin _ _ _ _ a b => exact ⟨a, b⟩
  | sel _ _ _ a b c => exact ⟨a, b, c⟩
  | get _ _ a | tab _ _ a | low _ _ a | fit _ _ a => exact a
  | _ => trivial

theorem inVar_sound {o : Opd} {p : Code} {y : Nat} (h : inVar o n = (p, y, n')) (ho : o.below n) :
    n ≤ n' ∧ y < n' ∧ ∃ s', exec E enter fp frame p s = some ([], false, s') ∧ Same n s s' ∧ s'.var y = o.val s := by
  cases o with
  | var v => cases h; exact ⟨Nat.le_refl _, ho, s, exec_skip, .refl .., rfl⟩
  | lit k => cases h; exact ⟨by omega, by omega, _, exec_mov .., .set (Nat.le_refl _), var_set_same ..⟩
/-- The reference that place gives is at base + disp + (o + k) 2^sf. -/
theorem place_sound {both : Bool} {base : Option Nat} {disp sf k : Nat} {o : Opd} {p : Code} {r : Ref}
    (h : place both base disp sf o k n = (p, r, n')) (hb : ∀ y ∈ base, y < n) (ho : o.below n)
    (hl : base.elim fp s.var + disp + (o.val s + k) <<< sf < 2 ^ 64) :
    n ≤ n' ∧ (∀ y ∈ r.base, y < n') ∧ (∀ y ∈ r.index, y < n') ∧ (r.index = none → r.shift = 0) ∧
      ∃ s', exec E enter fp frame p s = some ([], false, s') ∧ Same n s s' ∧
        r.at fp s' = base.elim fp s.var + disp + (o.val s + k) <<< sf := by
  cases o with
  | lit j =>
    cases h
    exact ⟨Nat.le_refl _, hb, nofun, fun _ => rfl, s, exec_skip, .refl .., by simp [Ref.at, Opd.val, Nat.add_assoc]⟩
  | var v =>
    have e : ∀ a : Nat, (a + k) <<< sf = a <<< sf + k <<< sf := fun a => by simp only [Nat.shiftLeft_eq, Nat.add_mul]
    simp only [place] at h
    split at h
    · cases h
      refine ⟨Nat.le_refl _, hb, fun y hy => by cases hy; exact ho, nofun, s, exec_skip, .refl .., ?_⟩
      simp only [Ref.at, Opd.val, Option.elim_some, e]; omega
    · cases h
      simp only [Opd.val, e] at hl
      have l : Ref.at fp s ⟨base, none, 0, disp + k <<< sf⟩ = base.elim fp s.var + disp + k <<< sf := by simp [Ref.at, Nat.add_assoc]
      refine ⟨by omega, fun y hy => by cases hy; omega, fun y hy => by cases hy; exact Nat.lt_succ_of_lt ho, nofun,
        s.set n (base.elim fp s.var + disp + k <<< sf), ?_, .set (Nat.le_refl _), ?_⟩
      · rw [Ir.exec]; simp only [Ins.run]; rw [if_pos (by rw [l]; have := Nat.zero_le (s.var v <<< sf); omega), l]; rfl
      · simp only [Ref.at, Opd.val, Option.elim_some, var_set_same, var_set_ne _ _ (Nat.ne_of_lt ho), e]; omega
theorem exec_alu {op : Alu} {w d : Nat} {a b : Opd} (ha : a.val s < 2 ^ w) (hb : b.val s < 2 ^ w) (hd : op = .div → b.val s ≠ 0) :
    exec E enter fp frame (.ins (.alu op w d a b)) s =
      some (List.map .leak (if loud w op then [op.leak w (a.val s) (b.val s)] else []), false, s.set d (op.eval w (a.val s) (b.val s))) := by
  rw [Ir.exec]
  simp only [Ins.run, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [if_neg fun h => hd h.1 h.2]
  simp only [Option.map_some, Ins.loud]
  by_cases h : loud w op = true <;> simp [h]
theorem exec_low (k d a : Nat) : exec E enter fp frame (.ins (.low k d a)) s = some ([], false, s.set d (s.var a % 2 ^ (8 * k))) := by
  rw [Ir.exec]; rfl
theorem lim_mw (w : W) : w.lim ≤ 2 ^ mw w := by cases w <;> decide
theorem bits_mw (w : W) : w.bits ≤ mw w ∧ mw w < 2 ^ mw w := by cases w <;> decide
theorem lim_64 (w : W) : w.lim ≤ 2 ^ 64 := by cases w <;> decide
/-- The operation at the width of the machine, on operands of width w. -/
theorem alu_eval {op : Op} {w : W} {x y v : Nat} (hv : op.eval w x y = some v) (hx : x < w.lim)
    (hy : y < (if op.isShift then W.u64 else w).lim) (hc : cmpOf op = none) (hm : op ≠ .mod ∧ op ≠ .div)
    (hn : ¬(op = .mulhi ∧ w ≠ .u64 ∨ op = .rotl ∧ w.bits < 32)) :
    y < 2 ^ mw w ∧ aluOf op ≠ .div ∧ (aluOf op).eval (mw w) x y % w.lim = v ∧ (¬(wraps op ∧ w.bits < 32) → (aluOf op).eval (mw w) x y = v) ∧
      ∀ d rest, Words.op op w d (op.leak w x y ++ rest) = (if loud (mw w) (aluOf op) then [(aluOf op).leak (mw w) x y] else [], rest) := by
  have l1 := lim_mw w
  have l2 := bits_mw w
  have lt := Op.eval_lt hv hx fun h => by rwa [h] at hy
  have dv : ∀ z, z % 2 ^ mw w % w.lim = z % w.lim := fun z => Nat.mod_mod_of_dvd _ (by cases w <;> decide)
  have eq : ¬w.bits < 32 → 2 ^ mw w = w.lim := by cases w <;> decide
  have sh : y < w.bits → y % mw w = y := fun h => Nat.mod_eq_of_lt (by omega)
  have ml : ∀ d rest, Words.op .mul w d (Op.leak w x y .mul ++ rest) = (if loud (mw w) .mul then [Alu.leak (mw w) x y .mul] else [], rest) :=
    fun d rest => by cases w <;> rfl
  cases op <;> simp only [cmpOf, reduceCtorEq, ne_eq, not_true_eq_false, and_false, false_and, Op.isShift, Op.isCmp, if_true,
    Bool.false_eq_true, if_false] at hc hm hy lt <;>
    simp only [Op.eval, Option.some.injEq] at hv <;> simp only [aluOf, Alu.eval, wraps, Bool.false_eq_true, false_and, not_false_eq_true,
      true_and, forall_const, reduceCtorEq, ne_eq]
  case add => obtain ⟨a, rfl⟩ := given_eq hv; exact ⟨by omega, by rw [dv, Nat.mod_eq_of_lt a], Nat.mod_eq_of_lt (by omega), fun _ _ => rfl⟩
  case sub =>
    obtain ⟨a, rfl⟩ := given_eq hv
    have e : (x + 2 ^ mw w - y) % 2 ^ mw w = x - y := by
      rw [show x + 2 ^ mw w - y = x - y + 2 ^ mw w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by rw [e, Nat.mod_eq_of_lt (by omega)], e, fun _ _ => rfl⟩
  case mul => obtain ⟨a, rfl⟩ := given_eq hv; exact ⟨by omega, by rw [dv, Nat.mod_eq_of_lt a], Nat.mod_eq_of_lt (by omega), ml⟩
  case shl =>
    obtain ⟨a, rfl⟩ := given_eq hv
    rw [sh a.1]
    exact ⟨by omega, by rw [dv, Nat.mod_eq_of_lt a.2], Nat.mod_eq_of_lt (by omega), fun _ _ => by simp only [Alu.leak, sh a.1]; rfl⟩
  case wadd => subst hv; exact ⟨by omega, dv _, fun h => by rw [eq h], fun _ _ => rfl⟩
  case wsub =>
    subst hv
    refine ⟨by omega, ?_, fun h => by rw [eq h], fun _ _ => rfl⟩
    rw [dv]
    obtain ⟨c, hc⟩ : w.lim ∣ 2 ^ mw w - w.lim := by cases w <;> decide
    rw [show x + 2 ^ mw w - y = x + w.lim - y + w.lim * c by omega, Nat.add_mul_mod_self_left]
  case wmul => subst hv; exact ⟨by omega, dv _, fun h => by rw [eq h], ml⟩
  case wshl =>
    obtain ⟨a, rfl⟩ := given_eq hv
    rw [sh a]
    exact ⟨by omega, dv _, fun h => by rw [eq h], fun _ _ => by simp only [Alu.leak, sh a]; rfl⟩
  case mulhi =>
    obtain rfl : w = .u64 := Decidable.byContradiction fun h => hn (.inl ⟨rfl, h⟩)
    subst hv
    exact ⟨by omega, Nat.mod_eq_of_lt lt, rfl, fun _ _ => rfl⟩
  case and => subst hv; exact ⟨by omega, Nat.mod_eq_of_lt lt, rfl, fun _ _ => rfl⟩
  case or => subst hv; exact ⟨by omega, Nat.mod_eq_of_lt lt, rfl, fun _ _ => rfl⟩
  case xor => subst hv; exact ⟨by omega, Nat.mod_eq_of_lt lt, rfl, fun _ _ => rfl⟩
  case shr =>
    obtain ⟨a, rfl⟩ := given_eq hv
    rw [sh a]
    exact ⟨by omega, Nat.mod_eq_of_lt lt, rfl, fun _ _ => by simp only [Alu.leak, sh a]; rfl⟩
  case rotl =>
    obtain ⟨a, rfl⟩ := given_eq hv
    have b : ¬w.bits < 32 := fun h => hn (.inr ⟨rfl, h⟩)
    have c : mw w = w.bits := by revert b; cases w <;> decide
    rw [sh a, eq b, c]
    exact ⟨by have := eq b; omega, Nat.mod_eq_of_lt lt, rfl, fun _ _ => by simp only [Alu.leak, Nat.mod_eq_of_lt a]; rfl⟩
theorem binary_sound {op : Op} {w : W} {a b o : Opd} {p : Code} {v : Nat} (h : binary op w a b n = some (p, o, n'))
    (ha : a.below n) (hb : b.below n) (hv : op.eval w (a.val s) (b.val s) = some v) (h1 : a.val s < w.lim)
    (h2 : b.val s < (if op.isShift then W.u64 else w).lim) :
    n ≤ n' ∧ o.below n' ∧ ∃ u s', exec E enter fp frame p s = some (List.map .leak u, false, s') ∧ Same n s s' ∧ o.val s' = v ∧
      ∀ d rest, Words.op op w d (op.leak w (a.val s) (b.val s) ++ rest) = (u, rest) := by
  have a64 : a.val s < 2 ^ 64 := Nat.lt_of_lt_of_le h1 (lim_64 _)
  have b64 : b.val s < 2 ^ 64 := Nat.lt_of_lt_of_le h2 (lim_64 _)
  have up : Opd.below (n + 1) (.var n) := Nat.lt_succ_self n
  have keep : ∀ {o : Opd} z, o.below n → o.val (s.set n z) = o.val s := fun z ho => (Same.set (Nat.le_refl n)).opd ho
  unfold binary at h
  split at h
  · rename_i c hc
    cases h
    refine ⟨by omega, up, [], s.set n v, ?_, .set (Nat.le_refl _), var_set_same .., fun _ _ => by cases op <;> first | rfl | cases hc⟩
    rw [Ir.exec]
    simp only [Ins.run, a64, b64, and_self, if_true, Option.map_some]
    cases op <;> cases hc <;> simp only [Op.eval, Option.some.injEq] at hv <;> subst hv <;> simp [Cond.holds, Ins.loud]
  · rename_i hc
    split at h
    · rename_i hm
      subst hm
      cases h
      obtain ⟨z, rfl⟩ := given_eq hv
      have q : a.val s / b.val s ≤ a.val s := Nat.div_le_self ..
      have q' : a.val s / b.val s * b.val s ≤ a.val s := Nat.div_mul_le_self ..
      have e1 := exec_alu (E := E) (enter := enter) (fp := fp) (frame := frame) (op := .div) (d := n) a64 b64 fun _ => z
      have e2 := exec_alu (E := E) (enter := enter) (fp := fp) (frame := frame) (op := .mul) (w := 64) (d := n) (a := .var n) (b := b)
        (s := s.set n (a.val s / b.val s)) (Nat.lt_of_le_of_lt (Nat.le_of_eq (var_set_same ..)) (by omega)) (by rw [keep _ hb]; exact b64) nofun
      have vs : ∀ (s : Ir.St) z, Opd.val (s.set n z) (.var n) = z := fun _ _ => var_set_same ..
      simp only [vs, keep _ hb, Alu.eval, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt q' a64)] at e2
      have k : Same n s ((s.set n (a.val s / b.val s)).set n (a.val s / b.val s * b.val s)) :=
        (Same.set (Nat.le_refl n)).trans (.set (Nat.le_refl n)) (Nat.le_refl n)
      have e3 := exec_alu (E := E) (enter := enter) (fp := fp) (frame := frame) (op := .sub) (w := 64) (d := n) (a := a) (b := .var n)
        (s := (s.set n (a.val s / b.val s)).set n (a.val s / b.val s * b.val s)) (by rw [k.opd ha]; exact a64)
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (var_set_same ..)) (by omega)) nofun
      refine ⟨by omega, up, [[a.val s, b.val s], [a.val s / b.val s / 2 ^ 32, b.val s / 2 ^ 32]], _, exec_seq e1 (exec_seq e2 e3), k.trans (.set (Nat.le_refl n)) (Nat.le_refl n), ?_, fun _ _ => rfl⟩
      · have := Nat.div_add_mod (a.val s) (b.val s)
        simp only [vs, Alu.eval, k.opd ha]
        rw [Nat.mul_comm] at this
        omega
    · rename_i hm
      split at h
      · rename_i hd
        subst hd
        cases h
        obtain ⟨z, rfl⟩ := given_eq hv
        exact ⟨by omega, up, _, _, exec_alu a64 b64 fun _ => z, .set (Nat.le_refl _), var_set_same .., fun _ _ => rfl⟩
      · rename_i hd
        split at h
        · cases h
        · rename_i hn
          obtain ⟨k1, k2, k3, k4, k5⟩ := alu_eval hv h1 h2 hc ⟨hm, hd⟩ hn
          have e := exec_alu (E := E) (enter := enter) (fp := fp) (frame := frame) (op := aluOf op) (d := n)
            (Nat.lt_of_lt_of_le h1 (lim_mw w)) k1 fun h => absurd h k2
          split at h
          · rename_i hw
            cases h
            have m : mw w = 32 := by have := hw.2; revert this; cases w <;> decide
            rw [m] at e k3 k5
            refine ⟨by omega, up, _, _, (exec_seq e (exec_low ..)).trans (by rw [List.append_nil]),
              (Same.set (Nat.le_refl n)).trans (.set (Nat.le_refl n)) (Nat.le_refl n), ?_, k5⟩
            simp only [Opd.val, var_set_same, nb_bits]; exact k3
          · rename_i hw
            cases h
            exact ⟨by omega, up, _, _, e, .set (Nat.le_refl _), (var_set_same ..).trans (k4 hw), k5⟩

end Small
