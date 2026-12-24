import Small.VecPure
import Small.VecLane
import Small.LowOp
/-! Variables with lanes against a family of states, one for each lane. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir

def LN (w : W) : Nat := 16 / nb w
theorem LN_bits (w : W) : 128 / w.bits = LN w := by cases w <;> rfl
theorem LN_nb (w : W) : nb w * LN w = 16 := by cases w <;> rfl
theorem bits_nb (w : W) : w.bits = 8 * nb w := by cases w <;> rfl
theorem LN_pos (w : W) : 0 < LN w := by cases w <;> decide
/-- Variable v is below n, is kept (G), and holds f l in lane l. -/
def InL (w : W) (G : Nat → Prop) (n : Nat) (σ : Ir.St) (v : Nat) (f : Nat → Nat) : Prop :=
  v < n ∧ G v ∧ ∀ l < LN w, lane w.bits l (σ.var v) = f l
/-- Only variables from n on and variables outside G have changed. -/
structure Kept (G : Nat → Prop) (n : Nat) (s s' : Ir.St) : Prop where
  mem : s'.mem = s.mem
  read : s'.read = s.read
  write : s'.write = s.write
  done : s'.done = s.done
  var : ∀ y < n, G y → s'.var y = s.var y
/-- What a round reads: s l is the state of the program in lane l, j the index of lane 0. -/
structure Sees (V : VCtx) (G : Nat → Prop) (x : Ctx) (i : Option Nat) (m : VMap) (n : Nat) (d : Dyn) (j : Nat) (s : Nat → Lang.St)
    (σ : Ir.St) : Prop where
  vars : ∀ y v, m.lookup y = some v → InL V.w G n σ v fun l => (s l).var y
  pool : ∀ k v, V.pool.lookup k = some v → InL V.w G n σ v fun _ => k
  iv : V.iv < n ∧ G V.iv ∧ σ.var V.iv = j
  ix : ∀ y ∈ i, ∀ l < LN V.w, (s l).var y = j + l
  arr : ∀ a c, x.acc a = some c → (∀ b ∈ c.base, b < n ∧ G b) ∧ c.base.elim d.fp σ.var + c.disp = d.ad.getD a 0 ∧
    ∃ A, Holds σ (d.ad.getD a 0) (x.h.arr a).w A ∧ ∀ l < LN V.w, (s l).arr a = A
  ends : ∀ r ∈ σ.read ++ σ.write, r.1 + r.2 + 2 ^ 33 ≤ 2 ^ 64
  fresh : ∀ v, n ≤ v → G v

variable {V : VCtx} {G : Nat → Prop} {x : Ctx} {i : Option Nat} {m : VMap} {n n' j : Nat} {d : Dyn} {s : Nat → Lang.St} {σ σ' σ'' : Ir.St}
theorem _root_.Small.Same.kept (h : Same n σ σ') : Kept G n σ σ' := ⟨h.mem, h.read, h.write, h.done, fun y hy _ => h.var y hy⟩
theorem Kept.refl : Kept G n σ σ := (Same.refl n σ).kept
theorem Kept.trans (h : Kept G n σ σ') (h' : Kept G n' σ' σ'') (hn : n ≤ n') : Kept G n σ σ'' :=
  ⟨h'.mem.trans h.mem, h'.read.trans h.read, h'.write.trans h.write, h'.done.trans h.done,
    fun y hy g => (h'.var y (by omega) g).trans (h.var y hy g)⟩
theorem InL.kept {w v f} (h : InL w G n σ v f) (k : Kept G n σ σ') (hn : n ≤ n') : InL w G n' σ' v f :=
  ⟨Nat.lt_of_lt_of_le h.1 hn, h.2.1, fun l hl => by rw [k.var v h.1 h.2.1]; exact h.2.2 l hl⟩
theorem InL.lt {w v f l} (h : InL w G n σ v f) (hl : l < LN w) : f l < 2 ^ w.bits := h.2.2 l hl ▸ lane_lt
theorem InL.congr {w v f g} (h : InL w G n σ v f) (e : ∀ l < LN w, f l = g l) : InL w G n σ v g :=
  ⟨h.1, h.2.1, fun l hl => (h.2.2 l hl).trans (e l hl)⟩
theorem _root_.Small.Holds.kept {a w A} (h : Holds σ a w A) (k : Kept G n σ σ') : Holds σ' a w A := by
  unfold Holds; rw [k.mem, k.read, k.write]; exact h
theorem _root_.Small.TabAt.kept {C base T} (h : TabAt C base σ T) (k : Kept G n σ σ') : TabAt C base σ' T := fun off ho => (h off ho).kept k
theorem Sees.kept (h : Sees V G x i m n d j s σ) (k : Kept G n σ σ') (hn : n ≤ n') : Sees V G x i m n' d j s σ' where
  vars y v e := (h.vars y v e).kept k hn
  pool y v e := (h.pool y v e).kept k hn
  iv := ⟨Nat.lt_of_lt_of_le h.iv.1 hn, h.iv.2.1, (k.var _ h.iv.1 h.iv.2.1).trans h.iv.2.2⟩
  ix := h.ix
  arr a c e := by
    obtain ⟨p, q, A, r, t⟩ := h.arr a c e
    refine ⟨fun b hb => ⟨Nat.lt_of_lt_of_le (p b hb).1 hn, (p b hb).2⟩, ?_, A, r.kept k, t⟩
    rw [← q]
    cases hb : c.base with
    | none => rfl
    | some b => exact congrArg (· + c.disp) (k.var b (p b hb).1 (p b hb).2)
  ends := by rw [k.read, k.write]; exact h.ends
  fresh v hv := h.fresh v (Nat.le_trans hn hv)
theorem InL.new {w : W} {v : Nat} {f : Nat → Nat} (hG : G n) (h : ∀ l < LN w, lane w.bits l v = f l) : InL w G (n + 1) (σ.set n v) n f :=
  ⟨Nat.lt_succ_self _, hG, fun l hl => by rw [var_set_same]; exact h l hl⟩

theorem offsetOf_eval {ix : Expr} {k : Nat} (h : offsetOf i ix = some k) :
    ∃ y, i = some y ∧ ∀ (t : Lang.St) v, ix.eval t = some v → v = t.var y + k := by
  unfold offsetOf at h
  split at h
  · split at h <;> cases h
    exact ⟨_, ‹_›, fun t v e => by cases e; rfl⟩
  all_goals first | cases h | skip
  all_goals
    split at h <;> cases h
    refine ⟨_, ‹_›, fun t v e => ?_⟩
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_some, Op.eval, given] at e
    split at e <;> cases e
    omega
theorem laneOp_eval {w : W} {op : Op} {o : Alu} {a b r : Nat} (h : laneOp w op = some o) (ha : a < 2 ^ w.bits) (hb : b < 2 ^ w.bits)
    (e : op.eval w a b = some r) : o.eval w.bits a b = r ∧ r < 2 ^ w.bits := by
  have p := Nat.two_pow_pos w.bits
  cases op <;> simp only [laneOp, reduceCtorEq, Option.some.injEq, Option.ite_none_right_eq_some] at h
  all_goals first | subst h | (obtain ⟨_, h⟩ := h; subst h)
  all_goals simp only [Op.eval, given, lim_eq, Option.ite_none_right_eq_some, Option.some.injEq] at e
  all_goals simp only [Alu.eval]
  · obtain ⟨e, rfl⟩ := e; exact ⟨Nat.mod_eq_of_lt e, e⟩
  · obtain ⟨e, rfl⟩ := e
    exact ⟨by rw [show a + 2 ^ w.bits - b = a - b + 2 ^ w.bits by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)], by omega⟩
  · obtain ⟨e, rfl⟩ := e; exact ⟨Nat.mod_eq_of_lt e, e⟩
  · subst e; exact ⟨rfl, Nat.mod_lt _ p⟩
  · subst e; exact ⟨rfl, Nat.mod_lt _ p⟩
  · subst e; exact ⟨rfl, Nat.mod_lt _ p⟩
  · subst e; exact ⟨rfl, and_lt_left ha⟩
  · subst e; exact ⟨rfl, Nat.or_lt_two_pow ha hb⟩
  · subst e; exact ⟨rfl, Nat.xor_lt_two_pow ha hb⟩
theorem laneShift_eval {w : W} {op : Op} {o : Alu} {a b r : Nat} (h : laneShift op = some o) (ha : a < 2 ^ w.bits)
    (e : op.eval w a b = some r) : o.eval w.bits a b = r ∧ r < 2 ^ w.bits := by
  have p := Nat.two_pow_pos w.bits
  cases op <;> simp only [laneShift, reduceCtorEq, Option.some.injEq] at h
  all_goals subst h
  all_goals simp only [Op.eval, given, lim_eq, Option.ite_none_right_eq_some, Option.some.injEq] at e
  all_goals simp only [Alu.eval]
  · obtain ⟨⟨e, e'⟩, rfl⟩ := e; rw [Nat.mod_eq_of_lt e]; exact ⟨Nat.mod_eq_of_lt e', e'⟩
  · obtain ⟨e, rfl⟩ := e; rw [Nat.mod_eq_of_lt e]; exact ⟨rfl, Nat.mod_lt _ p⟩
  · obtain ⟨e, rfl⟩ := e; rw [Nat.mod_eq_of_lt e]; exact ⟨rfl, Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) ha⟩

variable {E : Env} {enter : Fn → Nat → Ir.St → Out} {fp frame : Nat}
def leaks1 (l : List Nat) : Events := l.map fun a => .leak [a]
theorem leaks1_append (a b : List Nat) : leaks1 (a ++ b) = leaks1 a ++ leaks1 b := List.map_append
theorem exec_add {v : Nat} {a b : Opd} : exec E enter fp frame (.ins (.alu .add 64 v a b)) σ =
    some ([], false, σ.set v ((a.val σ % 2 ^ 64 + b.val σ % 2 ^ 64) % 2 ^ 64)) := by
  rw [Ir.exec]; rfl
theorem exec_mul {v : Nat} {a b : Opd} : exec E enter fp frame (.ins (.alu .mul 32 v a b)) σ =
    some ([], false, σ.set v (a.val σ % 2 ^ 32 * (b.val σ % 2 ^ 32) % 2 ^ 32)) := by
  rw [Ir.exec]; rfl
theorem exec_dup {w v a : Nat} : exec E enter fp frame (.ins (.dup w v a)) σ = some ([], false, σ.set v (splat w (σ.var a % 2 ^ w) (128 / w))) := by
  rw [Ir.exec]; rfl
theorem exec_tab {v a : Nat} : exec E enter fp frame (.ins (.tab v a)) σ = some ([], false, σ.set v (E.base + a)) := by
  rw [Ir.exec]; rfl
theorem exec_low {k v a : Nat} : exec E enter fp frame (.ins (.low k v a)) σ = some ([], false, σ.set v (σ.var a % 2 ^ (8 * k))) := by
  rw [Ir.exec]; rfl
theorem exec_get {k v a : Nat} {r : Ref} (hr : r.at fp σ = a) (h : inside (σ.read ++ σ.write) a k = true) :
    exec E enter fp frame (.ins (.get k v r)) σ = some ([.leak [a]], false, σ.set v (load σ.mem a k)) := by
  rw [Ir.exec, Ins.run, hr, if_pos h]; rfl
theorem exec_put {k a : Nat} {o : Opd} {r : Ref} (hr : r.at fp σ = a) (h : inside σ.write a k = true) :
    exec E enter fp frame (.ins (.put k r o)) σ = some ([.leak [a]], false, { σ with mem := store σ.mem a (o.val σ) k }) := by
  rw [Ir.exec, Ins.run, hr, if_pos h]; rfl
theorem vplace_sound {both : Bool} {base : Option Nat} {disp sf v k : Nat} {p : Code} {r : Ref} (h : vplace both base disp sf v k n = (p, r, n'))
    (hl : base.elim fp σ.var + disp + (σ.var v + k) <<< sf < 2 ^ 64) : n ≤ n' ∧ ∃ σ', exec E enter fp frame p σ = some ([], false, σ') ∧
      Same n σ σ' ∧ r.at fp σ' = base.elim fp σ.var + disp + (σ.var v + k) <<< sf := by
  simp only [Nat.shiftLeft_eq, Nat.add_mul] at hl ⊢
  unfold vplace at h
  split at h <;> cases h
  · exact ⟨Nat.le_refl _, σ, exec_skip, .refl _ _, by simp only [Ref.at, Option.elim, Nat.shiftLeft_eq]; omega⟩
  · have e : Ref.at fp σ ⟨base, some v, sf, 0⟩ = base.elim fp σ.var + σ.var v * 2 ^ sf := by simp only [Ref.at, Option.elim, Nat.shiftLeft_eq]; omega
    refine ⟨Nat.le_succ _, σ.set n (base.elim fp σ.var + σ.var v * 2 ^ sf), by rw [Ir.exec, Ins.run, e, if_pos (by omega)]; rfl,
      .set (Nat.le_refl _), ?_⟩
    simp only [Ref.at, Option.elim, var_set_same, Nat.shiftLeft_eq]; omega
/-- Sixteen bytes of an array. -/
theorem exec_lanes {w : W} {A : Array Nat} {a k v : Nat} {r : Ref} (h : Holds σ a w A) (hk : k + LN w ≤ A.size)
    (hr : r.at fp σ = a + k <<< sh w) : exec E enter fp frame (.ins (.get 16 v r)) σ =
      some ([.leak [a + k <<< sh w]], false, σ.set v (load σ.mem (a + k <<< sh w) 16)) ∧
    ∀ l < LN w, lane w.bits l (load σ.mem (a + k <<< sh w) 16) = rd A (k + l) := by
  have e := LN_nb w
  have b : (k + LN w) * nb w ≤ A.size * nb w := Nat.mul_le_mul_right _ hk
  rw [Nat.add_mul, Nat.mul_comm (LN w), e] at b
  refine ⟨?_, fun l hl => ?_⟩
  · exact exec_get hr (inside_sub h.1 (Nat.le_add_right _ _) (by rw [shl_sh]; omega))
  · rw [← e, bits_nb, lane_load hl, ← h.2 (k + l) (by omega), shl_sh, shl_sh, Nat.add_mul, Nat.mul_comm l, Nat.add_assoc]
theorem exec_vec {o : Alu} {w : W} {v a b : Nat} {f g h : Nat → Nat} (ha : ∀ l < LN w, lane w.bits l (σ.var a) = f l)
    (hb : ∀ l < LN w, lane w.bits l (σ.var b) = g l) (e : ∀ l < LN w, o.eval w.bits (f l) (g l) = h l ∧ h l < 2 ^ w.bits) :
    ∃ r, exec E enter fp frame (.ins (.vec o (laneW o w) v a (.var b))) σ = some ([], false, σ.set v r) ∧ ∀ l < LN w, lane w.bits l r = h l := by
  refine ⟨lanes (o.eval (laneW o w)) (laneW o w) (128 / laneW o w) (σ.var a) (σ.var b), by rw [Ir.exec]; rfl, fun l hl => ?_⟩
  have k : w.bits * (64 / w.bits) = 64 ∧ l < 64 / w.bits * 2 := by cases w <;> exact ⟨rfl, hl⟩
  rw [← (e l hl).1, ← ha l hl, ← hb l hl]
  have same : laneW o w = w.bits → lane w.bits l (lanes (o.eval (laneW o w)) (laneW o w) (128 / laneW o w) (σ.var a) (σ.var b)) =
      o.eval w.bits (lane w.bits l (σ.var a)) (lane w.bits l (σ.var b)) := fun q => by
    rw [q, LN_bits, lane_lanes (fun j hj => by rw [ha j hj, hb j hj, (e j hj).1]; exact (e j hj).2) hl]
  cases o
  case and => simp only [laneW, Alu.eval, Nat.reduceDiv]; exact lane_bits (a := σ.var a) (b := σ.var b) (f := (· &&& ·)) (fun _ _ _ _ => lane_and) (fun _ _ p _ => and_lt_left p) k.1 k.2
  case or => simp only [laneW, Alu.eval, Nat.reduceDiv]; exact lane_bits (a := σ.var a) (b := σ.var b) (f := (· ||| ·)) (fun _ _ _ _ => lane_or) (fun _ _ => Nat.or_lt_two_pow) k.1 k.2
  case xor => simp only [laneW, Alu.eval, Nat.reduceDiv]; exact lane_bits (a := σ.var a) (b := σ.var b) (f := (· ^^^ ·)) (fun _ _ _ _ => lane_xor) (fun _ _ => Nat.xor_lt_two_pow) k.1 k.2
  all_goals exact same rfl
theorem exec_shift {o : Alu} {w : W} {v a k : Nat} {f h : Nat → Nat} (ha : ∀ l < LN w, lane w.bits l (σ.var a) = f l)
    (e : ∀ l < LN w, o.eval w.bits (f l) k = h l ∧ h l < 2 ^ w.bits) :
    ∃ r, exec E enter fp frame (.ins (.vec o w.bits v a (.lit k))) σ = some ([], false, σ.set v r) ∧ ∀ l < LN w, lane w.bits l r = h l := by
  refine ⟨lanes (fun x _ => o.eval w.bits x k) w.bits (128 / w.bits) (σ.var a) 0, by rw [Ir.exec]; rfl, fun l hl => ?_⟩
  rw [LN_bits, lane_lanes (f := fun x _ => o.eval w.bits x k) (fun j hj => by rw [ha j hj, (e j hj).1]; exact (e j hj).2) hl, ha l hl, (e l hl).1]
theorem bytesMul_sound {u v : Nat} (hu : u < n) (hv : v < n) (h : ∀ l < 16, lane 8 l (σ.var u) * lane 8 l (σ.var v) < 256) :
    ∃ σ', exec E enter fp frame (bytesMul u v n) σ = some ([], false, σ') ∧ Same n σ σ' ∧
      ∀ l < 16, lane 8 l (σ'.var n) = lane 8 l (σ.var u) * lane 8 l (σ.var v) := by
  have sl : ∀ {σ : Ir.St} {d a : Nat} {f : Nat → Nat}, (∀ l < 8, lane 16 l (σ.var a) = f l) → ∃ r,
      exec E enter fp frame (.ins (.vec .shl 16 d a (.lit 8))) σ = some ([], false, σ.set d r) ∧ ∀ l < 8, lane 16 l r = f l % 256 * 256 := fun p =>
    exec_shift (w := .u16) p fun l _ => by
      show Alu.shl.eval 16 _ 8 = _ ∧ _ < 2 ^ 16
      simp only [Alu.eval, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
  have sr : ∀ {σ : Ir.St} {d a : Nat} {f : Nat → Nat}, (∀ l < 8, lane 16 l (σ.var a) = f l) → ∃ r,
      exec E enter fp frame (.ins (.vec .shr 16 d a (.lit 8))) σ = some ([], false, σ.set d r) ∧ ∀ l < 8, lane 16 l r = f l / 256 := fun p =>
    exec_shift (w := .u16) p fun l hl => by
      have := p l hl ▸ lane_lt (w := 16) (l := l)
      show Alu.shr.eval 16 _ 8 = _ ∧ _ < 2 ^ 16
      simp only [Alu.eval, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow, true_and] at this ⊢; omega
  have ml : ∀ {σ : Ir.St} {d a b : Nat} {f g : Nat → Nat}, (∀ l < 8, lane 16 l (σ.var a) = f l) → (∀ l < 8, lane 16 l (σ.var b) = g l) →
      (∀ l < 8, f l * g l < 256) → ∃ r, exec E enter fp frame (.ins (.vec .mul 16 d a (.var b))) σ = some ([], false, σ.set d r) ∧
      ∀ l < 8, lane 16 l r = f l * g l := fun p q t =>
    exec_vec (o := .mul) (w := .u16) p q fun l hl => by
      have := t l hl
      show Alu.mul.eval 16 _ _ = _ ∧ _ < 2 ^ 16
      simp only [Alu.eval]; omega
  have lo : ∀ l < 8, lane 16 l (σ.var u) % 256 * (lane 16 l (σ.var v) % 256) < 256 := fun l hl => by
    have := h (2 * l) (by omega); rwa [lane_bytes.1, lane_bytes.1] at this
  have hi : ∀ l < 8, lane 16 l (σ.var u) / 256 * (lane 16 l (σ.var v) / 256) < 256 := fun l hl => by
    have := h (2 * l + 1) (by omega); rwa [lane_bytes.2, lane_bytes.2] at this
  have n1 : n ≠ n + 1 := by omega
  have n2 : n ≠ n + 2 := by omega
  have n3 : n + 1 ≠ n + 2 := by omega
  have u0 : u ≠ n ∧ u ≠ n + 1 ∧ v ≠ n ∧ v ≠ n + 1 := by omega
  obtain ⟨r1, e1, a1⟩ := sl (σ := σ) (d := n) (a := u) fun _ _ => rfl
  obtain ⟨r2, e2, a2⟩ := sr (σ := σ.set n r1) (d := n) (a := n) (by rw [var_set_same]; exact a1)
  obtain ⟨r3, e3, a3⟩ := sl (σ := (σ.set n r1).set n r2) (d := n + 1) (a := v) (f := fun l => lane 16 l (σ.var v))
    (by simp only [var_set_ne _ _ u0.2.2.1]; exact fun _ _ => trivial)
  obtain ⟨r4, e4, a4⟩ := sr (σ := ((σ.set n r1).set n r2).set (n + 1) r3) (d := n + 1) (a := n + 1) (by rw [var_set_same]; exact a3)
  obtain ⟨r5, e5, a5⟩ := ml (σ := (((σ.set n r1).set n r2).set (n + 1) r3).set (n + 1) r4) (d := n) (a := n) (b := n + 1)
    (f := fun l => lane 16 l (σ.var u) % 256) (g := fun l => lane 16 l (σ.var v) % 256)
    (fun l hl => by rw [var_set_ne _ _ n1, var_set_ne _ _ n1, var_set_same, a2 l hl]; omega)
    (fun l hl => by rw [var_set_same, a4 l hl]; omega) lo
  generalize hs : ((((σ.set n r1).set n r2).set (n + 1) r3).set (n + 1) r4).set n r5 = s5 at e5
  have k5 : Same n σ s5 := hs ▸ ((((Same.set (Nat.le_refl _)).trans (.set (Nat.le_refl _)) (Nat.le_refl _)).trans (.set (Nat.le_succ _))
    (Nat.le_refl _)).trans (.set (Nat.le_succ _)) (Nat.le_refl _)).trans (.set (Nat.le_refl _)) (Nat.le_refl _)
  have v5 : s5.var n = r5 := hs ▸ var_set_same ..
  obtain ⟨r6, e6, a6⟩ := sr (σ := s5) (d := n + 1) (a := u) (f := fun l => lane 16 l (σ.var u)) fun _ _ => by rw [k5.var u hu]
  obtain ⟨r7, e7, a7⟩ := sr (σ := s5.set (n + 1) r6) (d := n + 2) (a := v) (f := fun l => lane 16 l (σ.var v))
    fun _ _ => by rw [var_set_ne _ _ u0.2.2.2, k5.var v hv]
  obtain ⟨r8, e8, a8⟩ := ml (σ := (s5.set (n + 1) r6).set (n + 2) r7) (d := n + 1) (a := n + 1) (b := n + 2)
    (f := fun l => lane 16 l (σ.var u) / 256) (g := fun l => lane 16 l (σ.var v) / 256)
    (fun l hl => by rw [var_set_ne _ _ n3, var_set_same, a6 l hl]) (fun l hl => by rw [var_set_same, a7 l hl]) hi
  obtain ⟨r9, e9, a9⟩ := sl (σ := ((s5.set (n + 1) r6).set (n + 2) r7).set (n + 1) r8) (d := n + 1) (a := n + 1) (by rw [var_set_same]; exact a8)
  obtain ⟨r, e10, a10⟩ := exec_vec (E := E) (enter := enter) (fp := fp) (frame := frame)
    (σ := (((s5.set (n + 1) r6).set (n + 2) r7).set (n + 1) r8).set (n + 1) r9) (o := .add) (w := .u16) (v := n) (a := n) (b := n + 1)
    (f := fun l => lane 16 l (σ.var u) % 256 * (lane 16 l (σ.var v) % 256))
    (g := fun l => lane 16 l (σ.var u) / 256 * (lane 16 l (σ.var v) / 256) % 256 * 256)
    (h := fun l => lane 16 l (σ.var u) % 256 * (lane 16 l (σ.var v) % 256) + lane 16 l (σ.var u) / 256 * (lane 16 l (σ.var v) / 256) * 256)
    (fun l hl => by rw [var_set_ne _ _ n1, var_set_ne _ _ n1, var_set_ne _ _ n2, var_set_ne _ _ n1, v5]; exact a5 l hl)
    (fun l hl => by rw [var_set_same]; exact a9 l hl) fun l hl => by
      have := lo l hl
      have := hi l hl
      show Alu.add.eval 16 _ _ = _ ∧ _ < 2 ^ 16
      simp only [Alu.eval]; omega
  refine ⟨_, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 (exec_seq e5 (exec_seq e6 (exec_seq e7 (exec_seq e8 (exec_seq e9 e10)))))))),
    ((((k5.trans (.set (Nat.le_succ _)) (Nat.le_refl _)).trans (.set (Nat.le_add_right _ _)) (Nat.le_refl _)).trans (.set (Nat.le_succ _))
      (Nat.le_refl _)).trans (.set (Nat.le_succ _)) (Nat.le_refl _)).trans (.set (Nat.le_refl _)) (Nat.le_refl _), fun l hl => ?_⟩
  have a : lane 16 (l / 2) r = _ := a10 (l / 2) (show l / 2 < 8 by omega)
  have := lo (l / 2) (by omega)
  have := hi (l / 2) (by omega)
  rw [var_set_same]
  rcases Nat.mod_two_eq_zero_or_one l with p | p
  · rw [show l = 2 * (l / 2) by omega, lane_bytes.1, lane_bytes.1, lane_bytes.1, a]; omega
  · rw [show l = 2 * (l / 2) + 1 by omega, lane_bytes.2, lane_bytes.2, lane_bytes.2, a]; omega

end Small.Vec
