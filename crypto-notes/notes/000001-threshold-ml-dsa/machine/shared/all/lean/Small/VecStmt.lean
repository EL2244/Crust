import Small.VecExpr
/-! The body of a round in lanes. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir
variable {V : VCtx} {j : Nat} {d : Dyn} {E : Env} {enter : Fn → Nat → Ir.St → Out} {frame : Nat}

/-- The variables of the sums are apart from each other, below n and not kept. -/
structure Sums (G : Nat → Prop) (acc : VMap) (n : Nat) : Prop where
  own : ∀ y a, acc.lookup y = some a → a < n ∧ ¬G a
  inj : ∀ y z a, acc.lookup y = some a → acc.lookup z = some a → y = z
def Off (acc : VMap) (v : Nat) : Prop := ∀ y, acc.lookup y ≠ some v
theorem Kept.off {G acc n n' σ σ'} (h : Kept (Off acc) n σ σ') (k : Sums G acc n') : Kept G n σ σ' :=
  ⟨h.mem, h.read, h.write, h.done, fun v hv g => h.var v hv fun y e => (k.own y v e).2 g⟩
/-- In each lane, the sum of the program and the lane of its variable have gained the same. -/
def Gains (w : W) (acc : VMap) (s s' : Nat → Lang.St) (σ σ' : Ir.St) : Prop :=
  ∀ y a, acc.lookup y = some a → ∀ l < LN w,
    ((s' l).var y + lane w.bits l (σ.var a)) % 2 ^ w.bits = ((s l).var y + lane w.bits l (σ'.var a)) % 2 ^ w.bits ∧
      ((s l).var y < 2 ^ w.bits → (s' l).var y < 2 ^ w.bits)
theorem Gains.trans {w acc s s' s'' σ σ' σ''} (h : Gains w acc s s' σ σ') (h' : Gains w acc s' s'' σ' σ'') : Gains w acc s s'' σ σ'' :=
  fun y a e l hl => by
    obtain ⟨a1, a2⟩ := h y a e l hl
    obtain ⟨b1, b2⟩ := h' y a e l hl
    refine ⟨mod_cancel (c := (s' l).var y + lane w.bits l (σ'.var a)) ?_, fun k => b2 (a2 k)⟩
    rw [show ∀ p q r t : Nat, p + q + (r + t) = (p + t) + (r + q) by omega, Nat.add_mod, a1, b1, ← Nat.add_mod]
    congr 1; omega
theorem Gains.same {w acc} {s s' : Nat → Lang.St} {σ σ' : Ir.St} (h : ∀ y a, acc.lookup y = some a → σ'.var a = σ.var a ∧ ∀ l < LN w, (s' l).var y = (s l).var y) :
    Gains w acc s s' σ σ' := fun y a e l hl => by rw [(h y a e).1, (h y a e).2 l hl]; exact ⟨rfl, id⟩
theorem lookup_cons_ne {m : VMap} {y z v : Nat} (h : z ≠ y) : List.lookup z ((y, v) :: m) = List.lookup z m := by
  rw [List.lookup_cons, show (z == y) = false by simpa using h]
theorem added_eval {w : W} {y : Nat} {e e' : Expr} (h : added w y e = some e') {t : Lang.St} {v : Nat} (he : e.eval t = some v) :
    (∀ T ∈ e'.tables, T ∈ e.tables) ∧ ∃ q, e'.eval t = some q ∧ v = (t.var y + q) % 2 ^ w.bits := by
  unfold added at h
  split at h <;> try cases h
  split at h <;> cases h
  rename_i k
  obtain ⟨k, rfl, rfl⟩ := k
  simp only [Expr.eval, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at he
  obtain ⟨q, a, b⟩ := he
  refine ⟨fun T hT => by simp [Expr.tables, hT], q, a, ?_⟩
  rcases k with rfl | rfl <;> simp only [Op.eval, given, lim_eq, Option.ite_none_right_eq_some, Option.some.injEq] at b
  · rw [← b.2, Nat.mod_eq_of_lt b.1]
  · exact b.symm
/-- Variable y of the program gets the values in the lanes of v. -/
theorem Sees.assign {G x i m n s σ} {y v : Nat} {val : Nat → Nat} (h : Sees V G x i m n d j s σ) (hv : InL V.w G n σ v val)
    (hi : i ≠ some y) (hy : ∀ l < LN V.w, y < (s l).vars.size) : Sees V G x i ((y, v) :: m) n d j (fun l => (s l).set y (val l)) σ where
  vars z u e := by
    by_cases hz : z = y
    · subst hz
      rw [List.lookup_cons_self] at e
      cases e
      exact hv.congr fun l hl => (rd_wr_same (hy l hl)).symm
    · rw [lookup_cons_ne hz] at e
      exact (h.vars z u e).congr fun l _ => (rd_wr_ne hz).symm
  pool := h.pool
  iv := h.iv
  ix z hz l hl := (rd_wr_ne fun e => hi (by rw [← e]; exact hz)).trans (h.ix z hz l hl)
  arr := h.arr
  ends := h.ends
  fresh := h.fresh
theorem Sees.congr {G x i m n s s' σ} (h : Sees V G x i m n d j s σ) (e : ∀ l < LN V.w, s' l = s l) : Sees V G x i m n d j s' σ :=
  ⟨fun y v k => (h.vars y v k).congr fun l hl => by rw [e l hl], h.pool, h.iv, fun y k l hl => by rw [e l hl]; exact h.ix y k l hl,
    fun a c k => by
      obtain ⟨p, q, A, r, t⟩ := h.arr a c k
      exact ⟨p, q, A, r, fun l hl => by rw [e l hl]; exact t l hl⟩, h.ends, h.fresh⟩
theorem lookup_zip {vs : List Nat} {y v : Nat} (h : ((List.range vs.length).zip vs).lookup y = some v) : vs[y]? = some v := by
  have : ∀ (vs : List Nat) k, ((List.range' k vs.length).zip vs).lookup y = some v → k ≤ y ∧ vs[y - k]? = some v := fun vs => by
    induction vs with
    | nil => nofun
    | cons a vs ih =>
      intro k h
      rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.lookup_cons] at h
      split at h
      · rename_i e; cases h; rw [beq_iff_eq.1 e]; simp
      · obtain ⟨a, b⟩ := ih _ h
        exact ⟨by omega, by rw [show y - k = y - (k + 1) + 1 by omega]; exact b⟩
  exact (this vs 0 (by rwa [← List.range_eq_range'])).2

theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], _, h => by cases h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, _, k, rfl⟩ := h
    simp [mapM_length k]

theorem vecS_sound (hb : d.base = E.base) (c : Stmt) : ∀ {G x i acc m n p m' n' f σ} {s s' : Nat → Lang.St},
    vecS V c x i acc m n = some (p, m', n', f) → Sees V G x i m n d j s σ → Sums G acc n → (∀ y a, acc.lookup y = some a → m.lookup y = none) →
    Tabs V i d σ (c.exprs.flatMap (·.tables)) → (∀ l < LN V.w, x.h.vars.length ≤ (s l).vars.size ∧ ∃ u, prun c (s l) = some (s' l, u)) →
    flat c = true ∧ n ≤ n' ∧ (∀ y a, acc.lookup y = some a → m'.lookup y = none) ∧
      ∃ σ', exec E enter d.fp frame p σ = some (leaks1 (f d j), false, σ') ∧ Kept (Off acc) n σ σ' ∧ Sees V G x i m' n' d j s' σ' ∧
        Gains V.w acc s s' σ σ' := by
  induction c with
  | skip =>
    intro G x i acc m n p m' n' f σ s s' h hs _ hm _ he
    cases h
    have e : ∀ l < LN V.w, s' l = s l := fun l hl => by obtain ⟨_, u, k⟩ := he l hl; exact (Prod.mk.inj (Option.some.inj k)).1.symm
    exact ⟨rfl, Nat.le_refl _, hm, σ, exec_skip, .refl, hs.congr e, .same fun y a _ => ⟨rfl, fun l hl => by rw [e l hl]⟩⟩
  | seq a b iha ihb =>
    intro G x i acc m n p m' n' f σ s s' h hs ha hm ht he
    simp only [vecS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, m1, n1, f1⟩, h1, ⟨p2, m2, n2, f2⟩, h2, rfl, rfl, rfl, rfl⟩ := h
    dsimp only at h2 ⊢
    let t : Nat → Lang.St := fun l => ((prun a (s l)).map (·.1)).getD (s l)
    have ev : ∀ l < LN V.w, (∃ u, prun a (s l) = some (t l, u)) ∧ ∃ u, prun b (t l) = some (s' l, u) := fun l hl => by
      obtain ⟨_, u, k⟩ := he l hl
      simp only [prun, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at k
      obtain ⟨r1, k1, r2, k2, e, _⟩ := k
      simp only [t, k1, Option.map_some, Option.getD_some, ← e]
      exact ⟨⟨_, rfl⟩, _, k2⟩
    obtain ⟨a0, a1, a2, σ1, a3, a4, a5, a6⟩ := iha (s' := t) h1 hs ha hm (ht.sub fun T hT => by simp [Stmt.exprs, List.flatMap_append, hT])
      fun l hl => ⟨(he l hl).1, (ev l hl).1⟩
    obtain ⟨b0, b1, b2, σ2, b3, b4, b5, b6⟩ := ihb (s' := s') h2 a5 ⟨fun y a e => ⟨Nat.lt_of_lt_of_le (ha.own y a e).1 a1, (ha.own y a e).2⟩, ha.inj⟩ a2
      ((ht.sub fun T hT => by simp [Stmt.exprs, List.flatMap_append, hT]).kept (a4.off ha)) fun l hl => by
        obtain ⟨u, k⟩ := (ev l hl).1
        rw [(prun_flat a a0 k).2.1]
        exact ⟨(he l hl).1, (ev l hl).2⟩
    exact ⟨by simp [flat, a0, b0], by omega, b2, σ2, (exec_seq a3 b3).trans (by rw [Adrs.seq, leaks1_append]), a4.trans b4 a1, b5, a6.trans b6⟩
  | set y e =>
    intro G x i acc m n p m' n' f σ s s' h hs ha hm ht he
    simp only [vecS, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
    obtain ⟨_, hw, h⟩ := h
    split at hw <;> cases hw
    rename_i hw
    have ev : ∀ l < LN V.w, e.eval (s l) = some ((e.eval (s l)).getD 0) ∧ s' l = (s l).set y ((e.eval (s l)).getD 0) := fun l hl => by
      obtain ⟨_, u, k⟩ := he l hl
      simp only [prun, Option.map_eq_some_iff, Prod.mk.injEq] at k
      obtain ⟨v, k, e, _⟩ := k
      rw [k]; exact ⟨rfl, e.symm⟩
    have hy : ∀ l < LN V.w, y < (s l).vars.size := fun l hl => Nat.lt_of_lt_of_le hw.1 (he l hl).1
    split at h
    · rename_i a hacc
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨e', h0, ⟨p1, v, n1, f1⟩, h1, rfl, rfl, rfl, rfl⟩ := h
      dsimp only
      have ad := fun l hl => added_eval h0 (ev l hl).1
      obtain ⟨a1, σ1, a2, a3, a4⟩ := vecE_sound (enter := enter) (frame := frame) (val := fun l => (e'.eval (s l)).getD 0) hb e' h1 hs
        (ht.sub fun T hT => by simpa [Stmt.exprs] using (ad 0 (LN_pos _)).1 T hT) fun l hl => by
          obtain ⟨q, k, _⟩ := (ad l hl).2; rw [k]; rfl
      obtain ⟨r, c1, c2⟩ := exec_vec (E := E) (enter := enter) (fp := d.fp) (frame := frame) (o := .add) (v := a) (a := a) (σ := σ1)
        (h := fun l => (lane V.w.bits l (σ1.var a) + (e'.eval (s l)).getD 0) % 2 ^ V.w.bits)
        (fun _ _ => rfl) a4.2.2 fun l _ => ⟨rfl, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      have kp : Kept (Off acc) n1 σ1 (σ1.set a r) := ⟨rfl, rfl, rfl, rfl, fun z _ g => var_set_ne _ _ fun e => g y (e ▸ hacc)⟩
      have s1 := (hs.kept a3.kept a1).kept (kp.off ha) (Nat.le_refl _)
      refine ⟨rfl, a1, hm, _, (exec_seq a2 c1).trans (by rw [List.append_nil]), a3.kept.trans kp a1, ⟨fun z u k => ?_, s1.pool, s1.iv,
        fun z k l hl => ?_, fun a c k => ?_, s1.ends, s1.fresh⟩, fun z b k l hl => ?_⟩
      · refine (s1.vars z u k).congr fun l hl => ?_
        rw [(ev l hl).2]
        exact (rd_wr_ne fun e => by rw [e, hm y a hacc] at k; cases k).symm
      · rw [(ev l hl).2]
        exact (rd_wr_ne fun e => hw.2 (by rw [← e]; exact k)).trans (s1.ix z k l hl)
      · obtain ⟨p, q, A, r, t⟩ := s1.arr a c k
        exact ⟨p, q, A, r, fun l hl => by rw [(ev l hl).2]; exact t l hl⟩
      · rw [(ev l hl).2]
        by_cases hz : z = y
        · subst hz
          rw [hacc] at k; cases k
          obtain ⟨q, k, k'⟩ := (ad l hl).2
          rw [var_set, if_pos ⟨rfl, hy l hl⟩, var_set_same, c2 l hl, a3.var a (ha.own _ _ hacc).1, k', k, Option.getD_some]
          refine ⟨?_, fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)⟩
          rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
        · rw [var_set, if_neg fun e => hz e.1, var_set_ne _ _ (show b ≠ a from fun e => hz (ha.inj _ _ _ k (by rw [e]; exact hacc))), a3.var b (ha.own _ _ k).1]
          exact ⟨rfl, id⟩
    · rename_i hacc
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨p1, v, n1, f1⟩, h1, rfl, rfl, rfl, rfl⟩ := h
      dsimp only
      obtain ⟨a1, σ1, a2, a3, a4⟩ := vecE_sound (enter := enter) (frame := frame) hb e h1 hs
        (ht.sub fun T hT => by simpa [Stmt.exprs] using hT) fun l hl => (ev l hl).1
      have ne : ∀ z a, acc.lookup z = some a → z ≠ y := fun z a k e => by rw [e, hacc] at k; cases k
      exact ⟨rfl, a1, fun z a k => by rw [lookup_cons_ne (ne z a k)]; exact hm z a k, σ1, a2, a3.kept,
        ((hs.kept a3.kept a1).assign a4 hw.2 hy).congr fun l hl => (ev l hl).2,
        .same fun z a k => ⟨a3.var a (ha.own z a k).1, fun l hl => by rw [(ev l hl).2]; exact rd_wr_ne (ne z a k)⟩⟩
  | call g body res dst args arrs ih =>
    intro G x i acc m n p m' n' f σ s s' h hs ha hm ht he
    simp only [vecS, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
    obtain ⟨_, hw, ⟨p1, vs, n1, f1⟩, h1, ⟨p2, m2, n2, f2⟩, h2, ⟨p3, v, n3, f3⟩, h3, m3, h4, h⟩ := h
    split at hw <;> cases hw
    rename_i hw
    cases h
    dsimp only at h2 h3 h4 ⊢
    let as : Nat → List Nat := fun l => (args.mapM (Expr.eval (s l))).getD []
    let t : Nat → Lang.St := fun l => ((prun body (g.frame (as l) [])).map (·.1)).getD (s l)
    have ev : ∀ l < LN V.w, args.mapM (Expr.eval (s l)) = some (as l) ∧ (as l).length = g.nargs ∧ (∃ u, prun body (g.frame (as l) []) = some (t l, u)) ∧
        res.eval (t l) = some ((res.eval (t l)).getD 0) ∧ s' l = (s l).setO dst ((res.eval (t l)).getD 0) := fun l hl => by
      obtain ⟨_, u, k⟩ := he l hl
      simp only [prun, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.mk.injEq] at k
      obtain ⟨a, k1, k2, r, k3, q, k4, k5, _⟩ := k
      simp only [t, as, k1, Option.getD_some, k3, Option.map_some, k4]
      exact ⟨trivial, k2, ⟨_, rfl⟩, trivial, k5.symm⟩
    obtain ⟨a1, a0, σ1, a2, a3, a4⟩ := vecArgs_sound (enter := enter) (frame := frame) hb args h1 hs
      (ht.sub fun T hT => by simp only [Stmt.exprs, List.flatMap_append]; exact List.mem_append_left _ hT) fun l hl => (ev l hl).1
    have s1 := hs.kept a3.kept a1
    have len : ∀ l < LN V.w, (as l).length = vs.length := fun l hl => by
      rw [a0]; exact (mapM_length (ev l hl).1)
    have s2 : Sees V G { x with h := g, arr := [] } none ((List.range vs.length).zip vs) n1 d j (fun l => g.frame (as l) []) σ1 :=
      ⟨fun z u k => (a4 z u (lookup_zip k)).congr fun l hl => by
        have : z < (as l).length := by rw [len l hl]; exact (List.getElem?_eq_some_iff.1 (lookup_zip k)).1
        simp only [Lang.St.var, Head.frame, rd_toArray, List.getD_eq_getElem?_getD, List.getElem?_append_left this],
        s1.pool, s1.iv, nofun, fun a c k => by simp [Ctx.acc] at k, s1.ends, s1.fresh⟩
    obtain ⟨b0, b1, _, σ2, b2, b3, b4, _⟩ := ih (s' := t) h2 s2 ⟨nofun, nofun⟩ nofun nofun fun l hl =>
      ⟨by have := len l hl; have := (ev l hl).2.1; simp only [Head.frame, List.size_toArray, List.length_append, List.length_replicate]; omega,
        (ev l hl).2.2.1⟩
    obtain ⟨c1, σ3, c2, c3, c4⟩ := vecE_sound (enter := enter) (frame := frame) hb res h3 b4 nofun fun l hl => (ev l hl).2.2.2.1
    have same : Same n σ σ3 := a3.trans (Same.trans ⟨b3.mem, b3.read, b3.write, b3.done, fun y hy => b3.var y hy nofun⟩ c3 b1) a1
    have s3 := hs.kept same.kept (show n ≤ n3 by omega)
    refine ⟨b0, by omega, ?_⟩
    have run := (exec_seq a2 (exec_seq b2 c2)).trans (show _ = some (leaks1 (f1.seq (f2.seq f3) d j), false, σ3) by
      rw [Adrs.seq, Adrs.seq, leaks1_append, leaks1_append])
    cases dst with
    | none =>
      cases h4
      exact ⟨hm, σ3, run, same.kept, s3.congr fun l hl => (ev l hl).2.2.2.2,
        .same fun z a k => ⟨same.var a (ha.own z a k).1, fun l hl => by rw [(ev l hl).2.2.2.2]; rfl⟩⟩
    | some y =>
      simp only [result, Option.ite_none_right_eq_some, Option.some.injEq] at h4
      obtain ⟨h5, rfl⟩ := h4
      have ne : ∀ z a, acc.lookup z = some a → z ≠ y := fun z a k e => by rw [e, h5.2.2] at k; cases k
      exact ⟨fun z a k => by rw [lookup_cons_ne (ne z a k)]; exact hm z a k, σ3, run, same.kept,
        (s3.assign c4 h5.2.1 fun l hl => Nat.lt_of_lt_of_le h5.1 (he l hl).1).congr fun l hl => (ev l hl).2.2.2.2,
        .same fun z a k => ⟨same.var a (ha.own z a k).1, fun l hl => by rw [(ev l hl).2.2.2.2]; exact rd_wr_ne (ne z a k)⟩⟩
  | _ => intro G x i acc m n p m' n' f σ s s' h; simp [vecS] at h

end Small.Vec
