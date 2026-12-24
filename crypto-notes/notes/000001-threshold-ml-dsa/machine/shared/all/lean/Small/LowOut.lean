import Small.LowX
/-! Reveals of scalars, replies and hash functions. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe}

theorem at_frame (fp k : Nat) (s : Ir.St) : Ref.at fp s ⟨none, none, 0, k⟩ = fp + k := by simp [Ref.at]
theorem scratch_put (hG : G.Ok) {x n d bl ρ m enter} {s : Ir.St} {o : Opd} (hr : Rel G x n d bl ρ m s) (hs : Scratch x d bl s)
    (hv : o.val s < 2 ^ 64) : ∃ s', exec G.E enter d.fp x.frame (.ins (.put 8 ⟨none, none, 0, x.scr⟩ o)) s =
      some ([.leak [d.fp + x.scr]], false, s') ∧ Rel G x n d bl ρ m s' ∧ Keeps G x n d.fp bl s s' ∧ s'.done = s.done ∧
      load s'.mem (d.fp + x.scr) 8 = o.val s := by
  obtain ⟨c1, c2, c3⟩ := hs
  have sp := hr.mem.span
  obtain ⟨m2, ld⟩ := hr.mem.scratch (v := o.val s) hG c1 c3
  have e2 := exec_put (E := G.E) (enter := enter) (frame := x.frame) (o := o) (fp := d.fp) (s := s) (k := 8) (q := ⟨none, none, 0, x.scr⟩)
    (by rw [at_frame]; exact inside_sub c1 (Nat.le_refl _) (by omega))
  rw [at_frame] at e2
  rw [Nat.mod_eq_of_lt hv] at ld
  have fr : ∀ a, a < d.fp + x.scr ∨ d.fp + x.scr + 8 ≤ a → rd (store s.mem (d.fp + x.scr) (o.val s) 8) a = rd s.mem a := fun _ p => rd_store_out p
  generalize store s.mem (d.fp + x.scr) (o.val s) 8 = M at m2 ld e2 fr
  exact ⟨_, e2, hr.update m2 (fun _ _ => rfl) rfl hr.vars, ⟨fun a _ p => fr a (by omega), rfl, fun _ _ => rfl⟩, rfl, ld⟩
theorem scratch_out (hG : G.Ok) {x n n1 d bl ρ m enter v} {s : Ir.St} (hr : Rel G x n d bl ρ m s) (hs : Scratch x d bl s) (l1 : n ≤ n1)
    (ho : G.E.P 2 = some (.out 2)) (hv : load s.mem (d.fp + x.scr) 8 = v) {k : Code} {u b s'}
    (hk : exec G.E enter d.fp x.frame k ((s.set n1 (d.fp + x.scr)).set n1 v) = some (u, b, s')) :
    exec G.E enter d.fp x.frame (.seq (.ins (.lea n1 ⟨none, none, 0, x.scr⟩)) (.seq (.call 2 [.var 0, .var n1, .lit 8, .lit 8] none)
      (.seq (.ins (.get 8 n1 ⟨none, none, 0, x.scr⟩)) k))) s =
      some (.leak [d.io, d.fp + x.scr, 8, 8] :: .reveal [v] :: .leak [d.fp + x.scr] :: u, b, s') := by
  obtain ⟨c1, c2, -⟩ := hs
  have sp := hr.mem.span
  have sz := hG.size
  have e3 := exec_lea (E := G.E) (enter := enter) (frame := x.frame) (y := n1) (s := s) (r := ⟨none, none, 0, x.scr⟩) (fp := d.fp)
    (by rw [at_frame]; omega)
  rw [at_frame] at e3
  have r3 := hr.same (Same.set (v := d.fp + x.scr) (Nat.le_refl n1)) l1
  have v3 : (s.set n1 (d.fp + x.scr)).var n1 = d.fp + x.scr := var_set_same ..
  have i3 : inside ((s.set n1 (d.fp + x.scr)).read ++ (s.set n1 (d.fp + x.scr)).write) (d.fp + x.scr) 8 = true :=
    inside_right (inside_sub c1 (Nat.le_refl _) (by omega))
  have l3 : load (s.set n1 (d.fp + x.scr)).mem (d.fp + x.scr) 8 = v := hv
  generalize s.set n1 (d.fp + x.scr) = s3 at e3 r3 v3 i3 l3 hk
  have e4 := exec_out (enter := enter) (fp := d.fp) (frame := x.frame) (args := [.var 0, .var n1, .lit 8, .lit 8]) (s := s3) ho
  simp only [List.map_cons, List.map_nil, Opd.val, r3.io.1, v3] at e4
  rw [out_reveal ⟨sz.2.2, by omega, by omega, by omega⟩ i3 (Nat.mod_self 8), ← hr.dyn.2.1, Nat.div_self (by omega), List.range_one,
    List.map_cons, List.map_nil, Nat.mul_zero, Nat.add_zero, l3] at e4
  have e5 := exec_get (E := G.E) (enter := enter) (frame := x.frame) (y := n1) (fp := d.fp) (k := 8) (r := ⟨none, none, 0, x.scr⟩)
    (s := s3) (by rw [at_frame]; exact i3)
  rw [at_frame, l3] at e5
  exact exec_seq e3 (exec_seq e4 (exec_seq e5 hk))
theorem claim_reveal (hG : G.Ok) (y : Nat) (e : Expr) : Claim G (.reveal y e) := by
  intro x n code f h hk dep d bl ρ m s t r hf hr hs hg
  simp only [lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨p, o, n1, f1, h1, q, h2, rfl, rfl⟩ := h
  obtain ⟨v, ev, rfl, rfl⟩ := hg
  obtain ⟨l1, b1, x1, u, s1, e1, k1, v1, w1⟩ := lowE_sound (enter := run G.E dep) (frame := x.frame) hr.dyn.1 e h1 (Nat.le_refl _) (hr.view hG)
    (only_true _) (hr.tabs hG hk (by simp [Stmt.exprs])) ev
  simp only [Bool.false_eq_true, if_false, Nat.add_zero] at v1
  have c1 := (hs rfl).keeps k1.write
  obtain ⟨s2, e2, r2, k2, d2, ld⟩ := scratch_put (enter := run G.E dep) (o := o) hG (hr.same k1 (Nat.le_refl _)) c1
    (by rw [v1]; exact Nat.lt_of_lt_of_le x1 (lim_64 _))
  rw [v1] at ld
  have k5 : Same n1 s2 ((s2.set n1 (d.fp + x.scr)).set n1 v) := (Same.set (Nat.le_refl _)).trans (.set (Nat.le_refl _)) (Nat.le_refl _)
  have v5 : Opd.val ((s2.set n1 (d.fp + x.scr)).set n1 v) (.var n1) = v := var_set_same ..
  obtain ⟨s6, e6, d6, r6, k6⟩ := assign_sound (fp := d.fp) (enter := run G.E dep) (frame := x.frame) (r2.same k5 l1) h2 (by rw [v5]; exact x1)
  rw [v5] at r6
  have e3 := scratch_out hG r2 (c1.keeps k2.write) l1 (hk.outs rfl 2 (by simp)) ld e6
  refine Follows.plain (t0 := [_]) e1 rfl k1 (Nat.le_refl _) (fun κ => Words.run_turns w1 _)
    (g := fun k κ => .put [d.fp + x.scr] (.put [d.io, d.fp + x.scr, 8, 8] (K.get fun _ => .put [d.fp + x.scr] (κ k)))) ?_
  refine .last (exec_seq e2 e3) rfl (d6.trans (k5.done.trans (d2.trans k1.done))) r6 (k2.trans ((Keeps.of_same k5 l1).trans k6)) fun κ => ?_
  rw [k1.done]
  exact Turns.put _ (Turns.put _ (Turns.get_mark (by exact fun _ => nofun) (Turns.put_one _ _)))
theorem claim_reply (hG : G.Ok) (y z : Slice) : Claim G (.reply y z) := by
  intro x n code f h hk dep d bl ρ m s t r hf hr hs hg
  simp only [lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨_, gd, p, a, n1, f1, h1, q, b, n2, f2, h2, rfl, rfl⟩ := h
  obtain ⟨g1, g2⟩ := guard_some gd
  simp only [bytesArr, Bool.and_eq_true, decide_eq_true_eq] at g1 g2
  obtain ⟨ra, rb, t1, t2, x1, x2, rfl, rfl⟩ := hg
  obtain ⟨l, -, -, s2, k2, a1, b1, a2, b2, fin⟩ := two_slices (enter := run G.E dep) hG hr hk (fun _ h => h) h1 h2 x1 x2
  rw [g1.1] at a2
  rw [g2.1] at b2
  have r2 := hr.same k2 (Nat.le_refl _)
  obtain ⟨y1, y2, -⟩ := r2.mem.holds a2
  obtain ⟨z1, z2, -⟩ := r2.mem.holds b2
  have tu := y2.end_lt (r2.mem.ends hG)
  have tv := z2.end_lt (r2.mem.ends hG)
  have y1 : (m.read (ρ.ptr ra)).size = ra.len := y1
  have z1 : (m.read (ρ.ptr rb)).size = rb.len := z1
  rw [y1, show nb .u8 = 1 from rfl] at tu
  rw [z1, show nb .u8 = 1 from rfl] at tv
  have e4 := ptr_sound (E := G.E) (enter := run G.E dep) (frame := x.frame) (n := n2) a1 (by omega)
  have k4 : Same n2 s2 _ := Same.set (v := (spot x d ra).1) (Nat.le_refl n2)
  have e5 := ptr_sound (E := G.E) (enter := run G.E dep) (frame := x.frame) (n := n2 + 1) (b1.same k4 (Nat.le_refl _)) (by omega)
  have k5 := k4.trans (Same.set (n := n2 + 1) (v := (spot x d rb).1) (Nat.le_refl _)) (by omega)
  have r5 := r2.same k5 l
  have y3 := (y2.same k5).bytes
  have z3 := (z2.same k5).bytes
  rw [y1] at y3
  rw [z1] at z3
  have e6 := exec_out (enter := run G.E dep) (fp := d.fp) (frame := x.frame) (args := [.var 0, .var n2, a.len, .var (n2 + 1), b.len])
    (s := (s2.set n2 (spot x d ra).1).set (n2 + 1) (spot x d rb).1) (hk.outs rfl 3 (by simp))
  simp only [List.map_cons, List.map_nil, (a1.same k5 (Nat.le_refl _)).len, (b1.same k5 (Nat.le_refl _)).len] at e6
  simp only [Opd.val, r5.io.1, var_set_same, var_set_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self n2))] at e6
  rw [out_reply ⟨hG.size.2.2, by omega, by omega, by omega, by omega⟩ y3 z3] at e6
  refine fin (F := fun u v k => do K.put [d.io, u.1, u.2, v.1, v.2]; let _ ← K.get; pure k) rfl ?_
  refine .last (exec_seq e4 (exec_seq e5 e6)) rfl (k5.done.trans k2.done) r5 (.of_same k5 l) fun κ => ?_
  rw [k2.done, hr.dyn.2.1]
  exact (Turns.get_mark (by exact fun _ => nofun) (.refl _)).put _
theorem claim_xof (hG : G.Ok) (d : Dom) (dst : Slice) (parts : List Slice) : Claim G (.xof d dst parts) := by
  intro x n code f h hk dep e bl ρ m s t r hf hr hs hg
  simp only [lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨_, gd, p, cs, n1, f1, h1, rfl, rfl⟩ := h
  have gd := guard_some gd
  obtain ⟨rs, q, t1, hrs, hlen, rfl, rfl⟩ := hg
  obtain ⟨l1, nl1, inb, u1, s1, e1, k1, pa, w1⟩ := lowArrs_sound (enter := run G.E dep) (frame := x.frame) hr.dyn.1 h1 (Nat.le_refl _) (hr.view hG)
    (fun y hy => hr.tabs hG hk (by simp only [Stmt.exprs, List.flatMap_append, List.flatMap_cons, List.mem_append] at hy ⊢; simpa [or_comm] using hy)) hrs
  generalize hp : (hasher d parts.length).head.params = as at *
  obtain ⟨as', o, rfl, la, wa, sa, ow, oo⟩ : ∃ as' o, as = as' ++ [o] ∧ as'.length = parts.length ∧ (∀ a ∈ as', a.w = .u8) ∧
      (∀ a ∈ as, a.size = none) ∧ o.w = .u8 ∧ o.out = true := by
    subst hp
    refine ⟨_, _, rfl, by simp, fun a ha => ?_, fun a ha => ?_, rfl, rfl⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha; rfl
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha; rfl
      · rw [List.mem_singleton.1 ha]
  obtain ⟨pl, pz⟩ := pa.zip
  rw [List.zip_append (hlen.trans la.symm)] at pz
  obtain ⟨qa, qw, qo⟩ := pz (q, o) (by simp)
  dsimp only at qa qw qo
  have ra : ∀ r ∈ rs, (x.acc r.a).isSome ∧ (x.h.arr r.a).w = .u8 := fun r h => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    have := pz (rs[j], as'[j]'(by omega)) (List.mem_append_left _ (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩))
    exact ⟨this.1, this.2.1.trans (wa _ (List.getElem_mem _))⟩
  have ar := hrs.arrs
  rw [List.map_append, List.map_append] at ar
  obtain ⟨ar1, ar2⟩ := List.append_inj ar (by simp [hlen])
  have ar2 : q.a = dst.a := by simpa using ar2
  have ne : ∀ r ∈ rs, q.a ≠ r.a := fun r h z => by
    have on := List.all_eq_true.1 gd (dst, o) (by rw [List.zip_append la.symm]; simp)
    obtain ⟨y, hy, ey⟩ : ∃ y ∈ parts, y.a = r.a := List.mem_map.1 (ar1 ▸ List.mem_map_of_mem (f := fun r : Region => r.a) h)
    have := List.length_pos_of_mem ((List.mem_filter (p := fun y : Slice => y.a == dst.a)).2 ⟨hy, show (y.a == dst.a) = true by simp [ey, ← z, ar2]⟩)
    simp [oo, List.filter_append] at on
    rw [List.filter_eq_nil_iff.2 (by simpa using on)] at this
    cases this
  have r1 := hr.same k1 (Nat.le_refl _)
  have lq := r1.slice qa (inb q (by simp))
  rw [qw, ow, qo oo] at lq
  have lr : ∀ r ∈ rs, Lies bl (ρ.ptr r) .u8 (x.h.writable r.a) (spot x e r).1 := fun r h => (ra r h).2 ▸ r1.slice (ra r h).1 (inb r (by simp [h]))
  have top : ∀ {r : Region} {wr a}, Lies bl (ρ.ptr r) .u8 wr a → a + r.len + 2 ^ 33 ≤ 2 ^ 64 := fun k => by
    obtain ⟨x1, x2, -⟩ := r1.mem.holds k
    have := x2.end_lt (r1.mem.ends hG)
    rwa [x1, show nb .u8 = 1 from rfl, Nat.mul_one] at this
  rcases hq : pass cs (as' ++ [o]) n1 with ⟨pp, os, n2⟩
  obtain ⟨l2, s2, e2, k2, -, v2⟩ := pass_sound (E := G.E) (enter := run G.E dep) (frame := x.frame) hq pa fun r h => by
    rcases List.mem_append.1 h with h | h
    · have := top (lr r h); omega
    · rw [List.mem_singleton.1 h]; have := top lq; omega
  have r2 := r1.same k2 l1
  have ps : passed ((rs ++ [q]).map (spot x e)) (as' ++ [o]) = (rs.map (spot x e)).flatMap (fun r => [r.1, r.2]) ++ [(spot x e q).1, q.len] := by
    rw [passed_any _ _ (by rw [List.length_map]; exact pl) sa, List.map_append, List.flatMap_append]; rfl
  have tq := top lq
  have e3 : exec G.E (run G.E dep) e.fp x.frame (.call (key (hasher d parts.length).head.name) (.var 0 :: os) none) s2 =
      some ([.leak (G.E.io :: ((rs.map (spot x e)).flatMap (fun r => [r.1, r.2]) ++ [(spot x e q).1, q.len])),
        .hash d (rs.map fun r => (spot x e r).2) q.len], false,
        { s2 with mem := splice s2.mem (spot x e q).1 (stream G.E.O d (rs.flatMap fun r => (m.read (ρ.ptr r)).toList) q.len).toArray }) := by
    rw [Ir.exec]
    simp only [hk.hooks (d, parts.length) (by simp [Stmt.hashes]), if_true, List.map_cons, v2, ps]
    rw [show Opd.val s2 (.var 0) = G.E.io from r2.io.1, ← hlen]
    exact hook_ok d rs q (spot x e) (fun r => (m.read (ρ.ptr r)).toList) ⟨hG.size.2.2, by omega, by omega⟩
      (by have := (r2.mem.holds lq).2.2 rfl; rwa [show nb .u8 = 1 from rfl, Nat.mul_one] at this) fun r h => by
        obtain ⟨x1, x2, -⟩ := r2.mem.holds (lr r h)
        have := top (lr r h)
        have x3 := x2.bytes
        rw [x1] at x3
        exact ⟨by omega, show r.len < _ by omega, x3, by rw [Array.length_toList]; exact x1, r2.mem.sep (r := ρ.ptr q) (q := ρ.ptr r) lq (lr r h) fun c i p p' =>
          hr.alias.sep q.a r.a c i (qo oo) (ne r h) (ptr_has hr.alias (inb q (by simp)) p).1 (ptr_has hr.alias (inb r (by simp [h])) p').1⟩
  obtain ⟨m3, fr⟩ := r2.mem.splice (fp := e.fp) hG lq (y := stream G.E.O d (rs.flatMap fun r => (m.read (ρ.ptr r)).toList) q.len)
    (length_stream ..) (stream_lt _ _ _ _)
  have dn := k2.done.trans k1.done
  refine Follows.plain (u0 := []) (t0 := []) exec_skip rfl (.refl n s) (Nat.le_refl _) (fun _ => .refl _) ?_
  refine Follows.plain e1 nl1 k1 (Nat.le_refl _) (fun κ => w1 _)
    (g := fun k κ => .put (e.io :: passed ((rs ++ [q]).map (spot x e)) (as' ++ [o])) (K.get fun _ => κ k)) ?_
  refine Follows.plain (u0 := []) (t0 := []) e2 rfl k2 l1 (fun _ => .refl _)
    (g := fun k κ => .put (e.io :: passed ((rs ++ [q]).map (spot x e)) (as' ++ [o])) (K.get fun _ => κ k)) ?_
  refine .last (exec_seq e3 exec_skip) rfl dn (r2.update m3 (fun _ _ => rfl) rfl r2.vars) ⟨fr, rfl, fun _ _ => rfl⟩ fun κ => ?_
  rw [dn, ps, hr.dyn.2.1]
  exact (Turns.get_mark (by exact fun _ => nofun) (.refl _)).put _

end Small
