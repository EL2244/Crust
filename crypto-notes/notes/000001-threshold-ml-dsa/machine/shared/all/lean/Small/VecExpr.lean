import Small.VecBase
/-! Expressions in lanes. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir
variable {V : VCtx} {G : Nat → Prop} {x : Ctx} {i : Option Nat} {m : VMap} {j : Nat} {d : Dyn} {s : Nat → Lang.St}
  {E : Env} {enter : Fn → Nat → Ir.St → Out} {frame : Nat}

/-- The tables of e are in place, if a table can be read here. -/
def Tabs (V : VCtx) (i : Option Nat) (d : Dyn) (σ : Ir.St) (l : List Table) : Prop := i.isSome → ∀ T ∈ l, TabAt V.C d.base σ T
theorem Tabs.kept {n σ σ' l} (h : Tabs V i d σ l) (k : Kept G n σ σ') : Tabs V i d σ' l := fun a T b => (h a T b).kept k
theorem Tabs.sub {σ l l'} (h : Tabs V i d σ l) (k : ∀ T ∈ l', T ∈ l) : Tabs V i d σ l' := fun a T b => h a T (k T b)
theorem index_lt {A : Array Nat} {ix : Expr} {k n : Nat} {σ : Ir.St} {val : Nat → Nat} (hs : Sees V G x i m n d j s σ)
    (ho : offsetOf i ix = some k) (h : ∀ l < LN V.w, ∃ q, ix.eval (s l) = some q ∧ q < A.size ∧ val l = rd A q) :
    j + k + LN V.w ≤ A.size ∧ ∀ l < LN V.w, rd A (j + k + l) = val l := by
  obtain ⟨y, hy, e⟩ := offsetOf_eval ho
  have q : ∀ l < LN V.w, j + k + l < A.size ∧ rd A (j + k + l) = val l := fun l hl => by
    obtain ⟨q, a, b, c⟩ := h l hl
    have := e _ _ a
    rw [hs.ix y hy l hl] at this
    rw [c, show j + k + l = q by omega]
    exact ⟨b, rfl⟩
  have := LN_pos V.w
  have := (q (LN V.w - 1) (by omega)).1
  exact ⟨by omega, fun l hl => (q l hl).2⟩

theorem vecE_sound (hb : d.base = E.base) (e : Expr) : ∀ {n p v n' f σ} {val : Nat → Nat}, vecE V x i m e n = some (p, v, n', f) →
    Sees V G x i m n d j s σ → Tabs V i d σ e.tables → (∀ l < LN V.w, e.eval (s l) = some (val l)) →
    n ≤ n' ∧ ∃ σ', exec E enter d.fp frame p σ = some (leaks1 (f d j), false, σ') ∧ Same n σ σ' ∧ InL V.w G n' σ' v val := by
  induction e with
  | lit k =>
    intro n p v n' f σ val h hs _ he
    have hv : ∀ l < LN V.w, k = val l := fun l hl => Option.some.inj (he l hl)
    simp only [vecE] at h
    split at h
    · cases h
      exact ⟨by omega, _, exec_mov _ _, .set (Nat.le_refl _), .new (hs.fresh _ (Nat.le_refl _)) fun l hl => by
        rw [← hv l hl]; subst k; exact lane_nought⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨u, hu, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, σ, exec_skip, .refl _ _, (hs.pool k _ hu).congr hv⟩
  | var y =>
    intro n p v n' f σ val h hs _ he
    simp only [vecE, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨u, hu, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, σ, exec_skip, .refl _ _, (hs.vars y _ hu).congr fun l hl => Option.some.inj (he l hl)⟩
  | get a ix _ =>
    intro n p v n' f σ val h hs _ he
    simp only [vecE, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
    obtain ⟨c, hc, k, hk, _, hw, h⟩ := h
    split at hw <;> cases hw
    rename_i hw
    generalize hp : vplace V.C.both c.base c.disp (sh V.w) V.iv k n = q at h
    obtain ⟨q, r, n1⟩ := q
    cases h
    dsimp only
    obtain ⟨h1, h2, A, h3, h4⟩ := hs.arr a c hc
    obtain ⟨b1, b2⟩ := index_lt (A := A) (val := val) hs hk fun l hl => by
      have := he l hl
      simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, given, h4 l hl, Option.ite_none_right_eq_some,
        Option.some.injEq] at this
      obtain ⟨q, a, b, c⟩ := this
      exact ⟨q, a, b, c.symm⟩
    rw [hw] at h3
    have lim := inside_le (k := 2 ^ 64 - 2 ^ 33) h3.1 fun r hr => by have := hs.ends r hr; omega
    have b3 : (j + k) * nb V.w ≤ A.size * nb V.w := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨a1, σ1, a2, a3, a4⟩ := vplace_sound (E := E) (enter := enter) (fp := d.fp) (frame := frame) (σ := σ) hp
      (by rw [h2, hs.iv.2.2, shl_sh]; omega)
    rw [h2, hs.iv.2.2] at a4
    obtain ⟨c1, c2⟩ := exec_lanes (E := E) (enter := enter) (frame := frame) (v := n1) (h3.same a3) b1 a4
    exact ⟨by omega, _, exec_seq a2 c1, a3.trans (.set (Nat.le_refl _)) a1,
      .new (hs.fresh _ a1) fun l hl => (c2 l hl).trans (b2 l hl)⟩
  | tab T ix _ =>
    intro n p v n' f σ val h hs ht he
    simp only [vecE, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
    obtain ⟨off, ho, k, hk, _, hw, h⟩ := h
    split at hw <;> cases hw
    rename_i hw
    generalize hp : vplace V.C.both (some n) 0 (sh V.w) V.iv 0 (n + 1) = q at h
    obtain ⟨q, r, n1⟩ := q
    cases h
    dsimp only
    obtain ⟨y, hy, _⟩ := offsetOf_eval hk
    have h3 := ht (by rw [hy]; rfl) T (by simp [Expr.tables]) off ho
    obtain ⟨b1, b2⟩ := index_lt (A := T.data) (val := val) hs hk fun l hl => by
      have := he l hl
      simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, given, Option.ite_none_right_eq_some, Option.some.injEq] at this
      obtain ⟨q, a, b, c⟩ := this
      exact ⟨q, a, b, c.symm⟩
    rw [hw] at h3
    have a3 : Same n σ (σ.set n (E.base + (off + k <<< sh V.w))) := .set (Nat.le_refl _)
    have lim := inside_le (k := 2 ^ 64 - 2 ^ 33) h3.1 fun r hr => by have := hs.ends r hr; omega
    have b3 : (j + k) * nb V.w ≤ T.data.size * nb V.w := Nat.mul_le_mul_right _ (by omega)
    have at_ : (some n).elim d.fp (σ.set n (E.base + (off + k <<< sh V.w))).var + 0 +
        ((σ.set n (E.base + (off + k <<< sh V.w))).var V.iv + 0) <<< sh V.w = d.base + off + (j + k) <<< sh V.w := by
      simp only [Option.elim, var_set_same]
      rw [a3.var _ hs.iv.1, hs.iv.2.2, hb, shl_sh, shl_sh, shl_sh, Nat.add_zero j, Nat.add_mul]; omega
    obtain ⟨a1, σ1, a2, a5, a4⟩ := vplace_sound (E := E) (enter := enter) (fp := d.fp) (frame := frame) hp (by rw [at_, shl_sh]; omega)
    obtain ⟨c1, c2⟩ := exec_lanes (E := E) (enter := enter) (frame := frame) (v := n1) ((h3.same a3).same a5) b1 (a4.trans at_)
    exact ⟨by omega, _, exec_seq exec_tab (exec_seq a2 c1), a3.trans (a5.trans (.set (Nat.le_refl _)) a1) (by omega),
      .new (hs.fresh _ (by omega)) fun l hl => (c2 l hl).trans (b2 l hl)⟩
  | bin op w a b iha ihb =>
    intro n p v n' f σ val h hs ht he
    simp only [vecE, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
    obtain ⟨_, hw, ⟨p1, u, n1, f1⟩, h1, h⟩ := h
    split at hw <;> cases hw
    subst w
    dsimp only at h
    have ev : ∀ l < LN V.w, a.eval (s l) = some ((a.eval (s l)).getD 0) ∧ b.eval (s l) = some ((b.eval (s l)).getD 0) ∧
        op.eval V.w ((a.eval (s l)).getD 0) ((b.eval (s l)).getD 0) = some (val l) := fun l hl => by
      have := he l hl
      simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at this
      obtain ⟨u, a, v, b, c⟩ := this
      rw [a, b]; exact ⟨rfl, rfl, c⟩
    obtain ⟨a1, σ1, a2, a3, a4⟩ := iha h1 hs (ht.sub fun T hT => by simp [Expr.tables, hT]) fun l hl => (ev l hl).1
    split at h
    · rename_i o ho
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨k, hk, rfl, rfl, rfl, rfl⟩ := h
      have : b = .lit k := by cases b <;> cases hk; rfl
      subst this
      obtain ⟨r, c1, c2⟩ := exec_shift (E := E) (enter := enter) (fp := d.fp) (frame := frame) (o := o) (v := n1) (k := k) a4.2.2
        fun l hl => laneShift_eval ho (a4.lt hl) (ev l hl).2.2
      exact ⟨by omega, _, (exec_seq a2 c1).trans (by rw [List.append_nil]), a3.trans (.set (Nat.le_refl _)) a1, .new (hs.fresh _ a1) c2⟩
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨p2, u2, n2, f2⟩, h2, h⟩ := h
      dsimp only at h
      obtain ⟨b1, σ2, b2, b3, b4⟩ := ihb h2 (hs.kept a3.kept a1) ((ht.sub fun T hT => by simp [Expr.tables, hT]).kept (G := G) a3.kept)
        fun l hl => (ev l hl).2.1
      have a5 := a4.kept b3.kept b1
      split at h
      · rename_i hm
        cases h
        obtain ⟨rfl, w8⟩ := hm
        have pr : ∀ l < 16, lane 8 l (σ2.var u) * lane 8 l (σ2.var u2) = val l ∧ val l < 256 := fun l hl => by
          have x1 := a5.2.2 l (w8 ▸ hl)
          have x2 := b4.2.2 l (w8 ▸ hl)
          have x3 := (ev l (w8 ▸ hl)).2.2
          dsimp only at x1 x2
          rw [← x1, ← x2, w8] at x3
          simp only [Op.eval, given, Option.ite_none_right_eq_some, Option.some.injEq] at x3
          exact ⟨x3.2, x3.2 ▸ x3.1⟩
        obtain ⟨σ3, c1, c2, c3⟩ := bytesMul_sound (E := E) (enter := enter) (fp := d.fp) (frame := frame) a5.1 b4.1
          fun l hl => (pr l hl).1 ▸ (pr l hl).2
        exact ⟨by omega, σ3, (exec_seq a2 (exec_seq b2 c1)).trans (by rw [List.append_nil, Adrs.seq, leaks1_append]),
          a3.trans (b3.trans c2 b1) a1, by omega, hs.fresh _ (by omega), fun l hl => by
            rw [w8] at hl ⊢; exact (c3 l hl).trans (pr l hl).1⟩
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨o, ho, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨r, c1, c2⟩ := exec_vec (E := E) (enter := enter) (fp := d.fp) (frame := frame) (o := o) (v := n2) a5.2.2 b4.2.2
        fun l hl => laneOp_eval ho (a5.lt hl) (b4.lt hl) (ev l hl).2.2
      exact ⟨by omega, _, (exec_seq a2 (exec_seq b2 c1)).trans (by rw [List.append_nil, Adrs.seq, leaks1_append]),
        a3.trans (b3.trans (.set (Nat.le_refl _)) b1) a1, .new (hs.fresh _ (by omega)) c2⟩
  | fit w e ih =>
    intro n p v n' f σ val h hs ht he
    refine ih h hs ht fun l hl => ?_
    have := he l hl
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, given, Option.ite_none_right_eq_some, Option.some.injEq] at this
    obtain ⟨q, a, _, rfl⟩ := this
    exact a
  | _ => intro n p v n' f σ val h; simp [vecE] at h

theorem vecArgs_sound (hb : d.base = E.base) (es : List Expr) : ∀ {n p vs n' f σ} {val : Nat → List Nat},
    vecArgs V x i m es n = some (p, vs, n', f) → Sees V G x i m n d j s σ → Tabs V i d σ (es.flatMap (·.tables)) →
    (∀ l < LN V.w, es.mapM (Expr.eval (s l)) = some (val l)) →
    n ≤ n' ∧ vs.length = es.length ∧ ∃ σ', exec E enter d.fp frame p σ = some (leaks1 (f d j), false, σ') ∧ Same n σ σ' ∧
      ∀ k v, vs[k]? = some v → InL V.w G n' σ' v fun l => (val l).getD k 0 := by
  induction es with
  | nil => intro n p vs n' f σ val h _ _ _; cases h; exact ⟨Nat.le_refl _, rfl, σ, exec_skip, .refl _ _, nofun⟩
  | cons e es ih =>
    intro n p vs n' f σ val h hs ht he
    simp only [vecArgs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, v, n1, f1⟩, h1, ⟨p2, vs', n2, f2⟩, h2, rfl, rfl, rfl, rfl⟩ := h
    dsimp only at h2 ⊢
    have ev : ∀ l < LN V.w, e.eval (s l) = some ((val l).getD 0 0) ∧ es.mapM (Expr.eval (s l)) = some (val l).tail := fun l hl => by
      have := he l hl
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at this
      obtain ⟨u, a, w, b, c⟩ := this
      rw [← c]; exact ⟨a, b⟩
    obtain ⟨a1, σ1, a2, a3, a4⟩ := vecE_sound (enter := enter) (frame := frame) hb e h1 hs (ht.sub fun T hT => by simp [hT]) fun l hl => (ev l hl).1
    obtain ⟨b1, b0, σ2, b2, b3, b4⟩ := ih h2 (hs.kept a3.kept a1)
      ((ht.sub fun T hT => by rw [List.flatMap_cons]; exact List.mem_append_right _ hT).kept (G := G) a3.kept) fun l hl => (ev l hl).2
    refine ⟨by omega, by simp [b0], σ2, (exec_seq a2 b2).trans (by rw [Adrs.seq, leaks1_append]), a3.trans b3 a1, fun k u hu => ?_⟩
    cases k with
    | zero => cases hu; exact a4.kept b3.kept b1
    | succ k => exact (b4 k u hu).congr fun l _ => by cases val l <;> simp

end Small.Vec
