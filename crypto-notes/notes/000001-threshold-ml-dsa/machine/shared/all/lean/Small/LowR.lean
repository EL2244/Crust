import Small.LowM
/-! The relation on states. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe} {x : Ctx} {d : Dyn} {bl : List Blk} {ρ : Places} {m m' : Lang.St} {s s' s'' : Ir.St} {n n' lim fp a v : Nat}
  {r : Region} {w : W}

theorem Rel.view (hG : G.Ok) (h : Rel G x n d bl ρ m s) : View x n d (fun _ => True) (ρ.view m) s := by
  refine ⟨fun y _ hy => h.vars y hy, h.nv.2, fun a c hc => ?_, h.mem.ends hG⟩
  obtain ⟨a1, -, a2, -⟩ := h.arr a c hc
  obtain ⟨b1, b2, -⟩ := h.mem.holds a2
  rw [view_arr, b1]; exact ⟨a1, b2⟩
theorem Rel.mono (h : Rel G x n d bl ρ m s) (hn : n ≤ n') : Rel G x n' d bl ρ m s := by
  have o : ∀ y, x.other n y → x.other n' y := fun y p => ⟨Nat.lt_of_lt_of_le p.1 hn, p.2⟩
  refine ⟨h.dyn, h.mem, h.io, ⟨h.nv.1, Nat.le_trans h.nv.2 hn⟩, h.vars, fun a c hc => ?_, h.alias, h.lens⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.arr a c hc
  exact ⟨a1.mono hn, a2, a3, fun y p => o y (a4 y p), fun y p => o y (a5 y p)⟩
/-- New memory and new variables, with the paths to the arrays left alone. -/
theorem Rel.update (h : Rel G x n d bl ρ m s) (hm : Mem G bl m' s' (d.fp + x.frame)) (hk : ∀ y, x.other n y → s'.var y = s.var y)
    (hn : m'.vars.size = m.vars.size) (hv : ∀ y < x.h.vars.length, s'.var (x.vb + y) = m'.var y ∧ m'.var y < (x.h.var y).w.lim) :
    Rel G x n d bl ρ m' s' := by
  have z := h.io.2
  have nv := h.nv.2
  refine ⟨h.dyn, hm, ⟨(hk 0 ⟨by omega, .inl z⟩).trans h.io.1, z⟩, ⟨hn.trans h.nv.1, nv⟩, hv, fun a c hc => ?_,
    ⟨fun a => h.mem.size_eq hm _ ▸ h.alias.inb a, h.alias.sep⟩, h.lens⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.arr a c hc
  refine ⟨⟨?_, ?_, a1.low⟩, a2, a3, a4, a5⟩
  · rw [← a1.at_]
    cases hb : c.base with
    | none => rfl
    | some y => exact congrArg (· + _) (hk y (a4 y hb))
  · rw [← a1.len]
    cases hl : c.len with
    | lit _ => rfl
    | var y => exact hk y (a5 y hl)
theorem Rel.same (h : Rel G x n d bl ρ m s) (k : Same n' s s') (hn : n ≤ n') : Rel G x n d bl ρ m s' := by
  have nv := h.nv.2
  exact h.update (h.mem.same k) (fun y p => k.var y (Nat.lt_of_lt_of_le p.1 hn)) rfl fun y hy => by
    rw [k.var _ (by omega)]; exact h.vars y hy
/-- The paths of a relation at n' lie below n if they do in another state. -/
theorem Rel.back (h : Rel G x n d bl ρ m s) (h' : Rel G x n' d bl ρ m' s') : Rel G x n d bl ρ m' s' := by
  refine ⟨h'.dyn, h'.mem, h'.io, ⟨h'.nv.1, h.nv.2⟩, h'.vars, fun a c hc => ?_, h'.alias, h'.lens⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.arr a c hc
  obtain ⟨b1, -⟩ := h'.arr a c hc
  exact ⟨⟨b1.at_, b1.len, a1.low⟩, a2, a3, a4, a5⟩
theorem Keeps.refl : Keeps G x n fp bl s s := ⟨.refl, rfl, fun _ _ => rfl⟩
theorem Keeps.trans (h : Keeps G x n fp bl s s') (h' : Keeps G x n fp bl s' s'') : Keeps G x n fp bl s s'' :=
  ⟨h.mem.trans h'.mem, h'.write.trans h.write, fun y p => (h'.var y p).trans (h.var y p)⟩
theorem Keeps.mono (h : Keeps G x n' fp bl s s') (hn : n ≤ n') : Keeps G x n fp bl s s' :=
  ⟨h.mem, h.write, fun y p => h.var y ⟨Nat.lt_of_lt_of_le p.1 hn, p.2⟩⟩
theorem Keeps.of_same (k : Same n' s s') (hn : n ≤ n') : Keeps G x n fp bl s s' :=
  ⟨.of_mem k.mem, k.write, fun y p => k.var y (Nat.lt_of_lt_of_le p.1 hn)⟩
theorem assign_sound {y : Nat} {o : Opd} {p : Code} {enter frame} (h : Rel G x n d bl ρ m s) (ha : assign x y w o = some p)
    (hv : o.val s < w.lim) : ∃ s', exec G.E enter fp frame p s = some ([], false, s') ∧ s'.done = s.done ∧
      Rel G x n d bl ρ (m.set y (o.val s)) s' ∧ Keeps G x n d.fp bl s s' := by
  unfold assign at ha
  split at ha <;> cases ha
  rename_i hy
  have k : ∀ z, x.other n z → (s.set (x.vb + y) (o.val s)).var z = s.var z := fun z p => var_set_ne _ _ (by have := p.2; omega)
  refine ⟨_, exec_mov .., rfl, h.update (m' := m.set y (o.val s)) ((h.mem.same (Same.set (Nat.le_refl _))).vars rfl) k size_wr fun z hz => ?_, .of_mem rfl, rfl, k⟩
  by_cases e : z = y
  · subst e
    have : (m.set z (o.val s)).var z = o.val s := rd_wr_same (h.nv.1 ▸ hz)
    rw [this]; exact ⟨var_set_same .., Nat.lt_of_lt_of_le hv (lim_mono hy.2)⟩
  · have : (m.set y (o.val s)).var z = m.var z := rd_wr_ne e
    rw [this, var_set_ne _ _ (by omega)]; exact h.vars z hz
theorem Scratch.keeps (h : Scratch x d bl s) (k : s'.write = s.write) : Scratch x d bl s' := by
  unfold Scratch; rw [k]; exact h
theorem Fit.left {dep : Nat} {a b : Code} (h : Fit G dep lim (.seq a b)) : Fit G dep lim a := fun g hg => h g (List.mem_append_left _ hg)
theorem Fit.right {dep : Nat} {a b : Code} (h : Fit G dep lim (.seq a b)) : Fit G dep lim b := fun g hg => h g (List.mem_append_right _ hg)
/-- A slice of an array of the running procedure. -/
theorem Rel.slice (h : Rel G x n d bl ρ m s) (ha : (x.acc r.a).isSome) (hr : r.off + r.len ≤ ((ρ.view m).arr r.a).size) :
    Lies bl (ρ.ptr r) (x.h.arr r.a).w (x.h.writable r.a) (spot x d r).1 := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ha
  rw [h.alias.size] at hr
  exact (h.arr _ c hc).2.2.1.sub hr

/-- Code that ends normally, then code that follows the rest of the run. -/
theorem Follows.after {dep : Nat} {p q : Code} {f g : Nat → K Nat} {t0 u0 t : Events} {r : End}
    (e : exec G.E (run G.E dep) d.fp x.frame p s = some (u0, false, s')) (nl : noLeak u0 = noLeak t0) (k : Keeps G x n d.fp bl s s')
    (tn : ∀ κ, Turns (f s.done κ) t0 u0 (g s'.done κ)) (h : Follows G x n dep d bl ρ q g s' t r) :
    Follows G x n dep d bl ρ (.seq p q) f s (t0 ++ t) r := by
  obtain ⟨u, b, s2, e2, nl2, h⟩ := h
  refine ⟨u0 ++ u, b, s2, exec_seq e e2, by rw [noLeak_append, noLeak_append, nl, nl2], ?_⟩
  match r, h with
  | some (m', k'), ⟨h1, h2, h3, h4, h5⟩ => exact ⟨h1, h2, h3, k.trans h4, fun κ => (tn κ).trans (h5 κ)⟩
  | none, ⟨h1, h2, h3⟩ => exact ⟨h1, h2, fun κ => (tn κ).trans (h3 κ)⟩
/-- The same after code of expressions. -/
theorem Follows.plain {dep : Nat} {p q : Code} {f g : Nat → K Nat} {t0 t : Events} {u0 : List (List Nat)} {r : End}
    (e : exec G.E (run G.E dep) d.fp x.frame p s = some (u0.map .leak, false, s')) (nl : noLeak t0 = []) (k : Same n' s s') (hn : n ≤ n')
    (tn : ∀ κ, Turns (f s.done κ) t0 (u0.map .leak) (g s.done κ)) (h : Follows G x n dep d bl ρ q g s' t r) :
    Follows G x n dep d bl ρ (.seq p q) f s (t0 ++ t) r :=
  h.after e (by rw [nl, noLeak_leaks]) (.of_same k hn) (by rw [k.done]; exact tn)
theorem Follows.last {dep : Nat} {p : Code} {f : Nat → K Nat} {t u : Events} {k' : Nat}
    (e : exec G.E (run G.E dep) d.fp x.frame p s = some (u, false, s')) (nl : noLeak u = noLeak t) (hd : s'.done = k')
    (hr : Rel G x n d bl ρ m' s') (k : Keeps G x n d.fp bl s s') (tn : ∀ κ, Turns (f s.done κ) t u (κ k')) :
    Follows G x n dep d bl ρ p f s t (some (m', k')) := ⟨u, false, s', e, nl, rfl, hd, hr, k, tn⟩
theorem Follows.cast {dep : Nat} {p : Code} {f : Nat → K Nat} {t t' : Events} {r : End} (h : Follows G x n dep d bl ρ p f s t r) (e : t = t') :
    Follows G x n dep d bl ρ p f s t' r := e ▸ h
theorem Rel.tabs (hG : G.Ok) (h : Rel G x n d bl ρ m s) {c : Stmt} (hk : Known G c) {e : Expr} (he : e ∈ c.exprs) :
    ∀ T ∈ e.tables, TabAt G.C d.base s T := fun T hT => h.dyn.1 ▸ h.mem.tab hG (hk.tabs e he T hT)
theorem exec_put {E enter frame k} {q : Ref} {o : Opd} (h : inside s.write (q.at fp s) k = true) :
    exec E enter fp frame (.ins (.put k q o)) s =
      some ([.leak [q.at fp s]], false, { s with mem := store s.mem (q.at fp s) (o.val s) k }) := by
  rw [Ir.exec]; simp only [Ins.run, h, if_true]; rfl

end Small
