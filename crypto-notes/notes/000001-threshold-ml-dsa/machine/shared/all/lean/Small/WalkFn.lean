import Small.WalkLoop
import Small.WalkCall
/-! Functions. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store
variable {x : Scope} {y : World}

theorem walks_code (ok : x.Ok) (hy : Callees x y) (c : Code) : Walked x y c := by
  induction c with
  | skip => exact walks_skip
  | seq a b ha hb => exact walks_seq ha hb
  | ins i => exact walks_ins ok i
  | ite c a b p q hp hq => exact walks_ite ok c a b hp hq
  | loop i hi step body hb => exact walks_loop ok i hi step hb
  | zero off len => exact walks_zero ok off len
  | call f args dst => exact walks_call ok hy f args dst
  | exit => exact walks_exit ok

/-- The first operations of a function. -/
theorem prologue_sound (ok : x.Ok) {vs : List Nat} (en : Enters x.c x.m0 x.me x.fp x.sp x.ra vs x.s0 x.mE) {L0 L : List (Mop × Nat)} {pc : Nat}
    {f : Frag} (hc : Chain x.c x.m0 x.me.at_ L0)
    (e : enterStep x.c.T x.me.at_ L0 = some (pc, L, f)) :
    ∃ n, ∃ ls : List (List Nat), ∃ m, n ≤ 1 ∧ Steps x.N n x.mE (ls.map .leak) m ∧ Chain x.c x.m0 pc L ∧ Base x x.s0 m ∧
      m.ip = x.c.P.code + pc ∧ (∀ a, x.c.P.work ≤ a → a < x.c.P.work + x.c.work → rd m.mem a = rd x.mE.mem a) ∧
      ∀ ex k, Turns (f (x.site ex) k) [] (ls.map .leak) (k ()) := by
  have sp := ok.spb
  have st := ok.lay.stack
  have sz := ok.lay.size
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := ok.T.regs
  unfold enterStep at e
  split at e
  · rename_i j
    cases e
    have o : x.c.over = 8 := if_pos j
    have e : x.spb = x.sp := by omega
    exact ⟨0, [], x.mE, by decide, .refl _, hc, ⟨⟨en.regs.1, en.regs.2.1, e ▸ en.regs.2.2⟩, en.others, by rw [e, ← en.back.1, if_pos j], en.size,
      en.read, ⟨fun _ => .inl, fun _ => id⟩, en.agree, en.fixed, fun _ _ _ _ _ => rfl⟩, en.ip, fun _ _ _ => rfl, fun _ _ => .refl _⟩
  · rename_i j
    split at e
    · rename_i n l
      obtain ⟨rfl, e'⟩ := ite_some.1 e
      cases e'
      have o : x.c.over = 0 := if_neg j
      have dp := en.deep
      have r30 : x.mE.reg 30 = x.ra := by rw [← en.back.1, if_neg j]
      have rs := fun r => reg_set (m := x.mE) (d := x.c.T.sp) (v := x.spb) (r := r) en.regs.1.1 (by omega)
      have out : ∀ a, inside (x.c.rights.read ++ x.c.rights.write) a 1 = true → rd (store x.mE.mem x.spb x.ra 8) a = rd x.mE.mem a :=
        fun a k => rd_store_out (Decidable.byContradiction fun g => ok.lay.st (by omega) (by omega) k)
      have b0 : Base x x.s0 { x.mE.set x.c.T.sp x.spb with mem := store x.mE.mem x.spb x.ra 8, ip := x.c.P.code + (x.me.at_ + n) } :=
        ⟨⟨en.regs.1.set (low_fits (by omega)), ((rs _).trans (if_neg t1.symm)).trans en.regs.2.1, (rs _).trans (if_pos rfl)⟩,
          fun r a b c => ((rs r).trans (if_neg b)).trans (en.others r a b c),
          (load_store (by rw [en.size]; omega)).trans (Nat.mod_eq_of_lt en.back.2), size_store.trans en.size, en.read,
          ⟨fun _ => .inl, fun _ => id⟩, ⟨en.agree.1.trans size_store.symm, en.agree.2.1, fun a k => by
            rw [en.agree.2.2 a k]
            refine congrArg (· % 256) (out a ?_).symm
            rw [inside_append, Bool.or_eq_true] at k
            rcases k with k | k
            · exact inside_left (en.read ▸ k)
            · obtain ⟨r, hr, u, v⟩ := inside_iff.1 k
              rcases en.write r hr with w | w
              · exact inside_right (inside_iff.2 ⟨r, mem_drop_write w, u, v⟩)
              · have := en.room; exact inside_right (inside_work (by omega) (by omega))⟩,
          fun a k => by rw [← en.fixed a k]; exact congrArg (· % 256) (out a (inside_left k)), fun a _ _ k _ => rd_store_out (by omega)⟩
      refine ⟨1, [_], _, by decide, hc.1.step ok.covers en.ip en.fixed (w := [x.spb, x.ra]) ?_ (.inr (.inl rfl)), hc.2, b0, rfl,
        fun a u v => out a (inside_right (inside_work u (by omega))), fun _ _ => .put_one _ _⟩
      have g : State.reg { x.mE with ip := x.c.P.code + (x.me.at_ + n) } x.c.T.sp = x.sp := en.regs.2.2
      have g' : State.reg { x.mE with ip := x.c.P.code + (x.me.at_ + n) } 30 = x.ra := r30
      simp only [Mop.run, pushed, g, g', show x.sp - 16 = x.spb by omega, inside_stack (c := x.c) (a := x.spb) (k := 16) sp.1 (by omega),
        show 16 ≤ x.sp by omega, and_self, if_true]; rfl
    · cases e
theorem bind_at {ps vs : List Nat} {i v : Nat} (hn : ps.Nodup) (hl : vs.length = ps.length) (h : ps[i]? = some v) :
    Ir.bind ps vs v = vs.getD i 0 := by
  unfold Ir.bind
  induction ps generalizing vs i with
  | nil => cases h
  | cons p ps ih =>
    match vs, hl with
    | w :: vs, hl =>
      rw [List.zip_cons_cons, List.lookup_cons]
      cases i with
      | zero => cases h; simp
      | succ i =>
        have g : v ≠ p := fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_of_getElem? h)
        rw [beq_false_of_ne g]
        exact ih (List.nodup_cons.1 hn).2 (Nat.succ.inj hl) h
theorem start_nums (ps : List Nat) (hb : ps.length < 2 ^ 32) (l : List Nat) (j : Nat) (E : Num) (hl : ∀ i, l[i]? = ps[j + i]?)
    (hj : j + l.length = ps.length) (hn : E.n = 4 + 4 * j) (hA : ∀ v, fget E.A v = 0 ∨ ∃ i < j, fget E.A v = 4 + 4 * i ∧ ps[i]? = some v)
    (hB : ∀ c, fget E.B c = 0 ∨ ∃ i < j, c = 96 + i ∧ fget E.B c = 4 + 4 * i) :
    let E' := (l.zipIdx j).foldl (fun E (v, j) => (⟨fset E.A v E.n, fset E.B (96 + j) E.n, E.n + 4⟩ : Num)) E
    E'.n = 4 + 4 * ps.length ∧ (∀ v, fget E'.A v = 0 ∨ ∃ i < ps.length, fget E'.A v = 4 + 4 * i ∧ ps[i]? = some v) ∧
      ∀ c, fget E'.B c = 0 ∨ ∃ i < ps.length, c = 96 + i ∧ fget E'.B c = 4 + 4 * i := by
  induction l generalizing j E with
  | nil => cases hj; exact ⟨hn, hA, hB⟩
  | cons a l ih =>
    rw [List.length_cons] at hj
    have g : E.n < 2 ^ 72 := by omega
    refine ih (j + 1) _ (fun i => (hl (i + 1)).trans (by rw [Nat.add_right_comm, Nat.add_assoc])) (by omega) (by show E.n + 4 = _; omega)
      (fun v => ?_) fun c => ?_
    · show fget (fset _ _ _) v = 0 ∨ ∃ i < j + 1, fget (fset _ _ _) v = _ ∧ _
      rw [fget_fset g]
      split
      · rename_i e; exact .inr ⟨j, by omega, hn, e ▸ (hl 0).symm⟩
      · exact (hA v).imp id fun ⟨i, p, q⟩ => ⟨i, by omega, q⟩
    · show fget (fset _ _ _) c = 0 ∨ ∃ i < j + 1, _ ∧ fget (fset _ _ _) c = _
      rw [fget_fset g]
      split
      · rename_i e; exact .inr ⟨j, by omega, e, hn⟩
      · exact (hB c).imp id fun ⟨i, p, q⟩ => ⟨i, by omega, q⟩
/-- The numbers at the start: each parameter is in its word of the frame. -/
theorem start_inv (ok : x.Ok) {m : State} (b : Base x x.s0 m) {ps vs : List Nat} (hl : vs.length = ps.length)
    (hv : x.s0.var = Ir.bind ps vs) (hn : ps.Nodup) (hg : 8 * ps.length ≤ x.gap) (hb : ps.length < 2 ^ 32)
    (ha : ∀ j < vs.length, load m.mem (x.fp + 8 * j) 8 = vs.getD j 0) :
    Inv x (ps.zipIdx.foldl (fun E (v, j) => ⟨fset E.A v E.n, fset E.B (96 + j) E.n, E.n + 4⟩) ⟨0, 0, 4⟩) x.s0 m := by
  obtain ⟨p, q, r⟩ := start_nums ps hb ps 0 ⟨0, 0, 4⟩ (fun _ => by rw [Nat.zero_add]) (Nat.zero_add _) rfl (fun _ => .inl fget_zero)
    fun _ => .inl fget_zero
  generalize ps.zipIdx.foldl _ _ = E at p q r
  have dn : ∀ i, x.den (fun k => vs.getD (k / 4 - 1) 0) (4 + 4 * i) = vs.getD i 0 := fun i => by
    rw [Scope.den, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact congrArg (vs.getD · 0) (by omega)
  refine ⟨b, fun k => vs.getD (k / 4 - 1) 0, fun v k => ?_, fun l k => ?_, by omega, fun v => ⟨fget_lt, fun _ => ?_⟩, fun l => ⟨fget_lt, fun _ => ?_⟩⟩
  · obtain ⟨i, a1, a2, a3⟩ := (q v).resolve_left k
    rw [a2, dn, hv, bind_at hn hl a3]
  · obtain ⟨i, a1, rfl, a3⟩ := (r l).resolve_left k
    rw [a3, dn, Scope.loc, if_neg (by omega), Scope.word, if_neg (by omega), Nat.add_sub_cancel_left]
    exact ⟨ha i (by omega), fun _ => by omega⟩
  · rcases q v with k | ⟨i, a1, a2, -⟩ <;> omega
  · rcases r l with k | ⟨i, a1, -, a2⟩ <;> omega
theorem fn_sound {q : Fn} {count len w H : Nat} {g : Frag} {vs : List Nat} {t : Events} {b : Bool} {s' : Ir.St}
    (hL : Lay x.c x.m0.size) (hN : Covers x.c x.N) (hT : x.c.T.Ok) (hy : Callees x y) (e1 : x.gap = q.gap) (e2 : x.frame = q.frame)
    (e3 : x.mask = maskOf x.c.T) (e : walkFn y.tbl x.me x.c.T q count len w H = some g)
    (hc : x.c.T.pushes = true ∨ x.me.at_ % 4 = 0 → Chain x.c x.m0 x.me.at_ (decodes x.c.T count len w))
    (en : Enters x.c x.m0 x.me x.fp x.sp x.ra vs x.s0 x.mE) (hl : vs.length = q.ps.length) (hv : x.s0.var = Ir.bind q.ps vs)
    (r : y.exec x q.body x.s0 = some (t, b, s')) :
    ∃ n u m', n ≤ x.me.cost ∧ Ends x.N x.Fin b n x.mE u m' ∧ Leaves x.c x.fp x.sp x.ra x.s0 s' x.mE m' ∧
      (b = false → m'.reg x.c.T.fp = x.fp ∧ m'.reg 0 = q.res.val s') ∧ ∀ k, Turns (g (x.site (k ())) k) t u (k ()) := by
  simp only [walkFn, force_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq, ← e1, ← e2, ← e3] at e
  obtain ⟨⟨pc, L, f0⟩, a0, _, ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩, ⟨p1, f1, c1⟩, a1, ⟨p2, f2, c2⟩, a2, _, g8, e⟩ := e
  dsimp only at g8 a1 a2 e
  have ok : x.Ok := ⟨hL, hN, hT, fun {d w} k => okd_mask x.c.T x.gap x.frame d w (e3 ▸ k), ⟨g3, g4, g5, en.room⟩,
    ⟨en.deep.1, en.deep.2.1, en.deep.2.2.1, en.deep.2.2.2, g7, en.back.2⟩, ⟨en.size, en.read, en.others⟩, en.write⟩
  obtain ⟨n0, ls, m1, t1, t2, ch, b1, ip1, hm, tn⟩ := prologue_sound ok en (hc g0) a0
  have i1 := start_inv ok b1 (ps := q.ps) (vs := vs) hl hv g1 g2 (by omega) fun j hj => by
    have := congrArg (·.getD j 0) en.args
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some] at this
    rw [List.getD_eq_getElem?_getD, this]
    have fr := ok.frame
    exact load_same fun a u v => congrArg (· % 256) (hm a (by omega) (by omega))
  have s1 := walks_code ok hy q.body (p := ⟨_, pc, L, H⟩) ch rfl ⟨i1, ip1⟩ a1 r
  have c1' := walk_chain q.body (p := ⟨_, pc, L, H⟩) ch a1
  cases b
  · obtain ⟨n2, u2, m2, d1, d2, d3, E, d4, d5⟩ := s1.seq fun E m' u v => tail_sim ok c1' u v a2
    rw [d4] at e
    simp only [Option.bind_eq_some_iff, guard_eq] at e
    obtain ⟨_, g9, ⟨_, f3⟩, a3, e⟩ := e
    cases e
    obtain ⟨n3, ls', m3, k1, k2, k3, k4, k5, k6⟩ := leave_sound ok (tail_chain c1' a2) d5.1.1 d5.2 a3
    obtain ⟨val, z⟩ := d5.1.2
    exact ⟨n0 + (n2 + n3), _, m3, by omega, .inl (t2.trans (d2.steps.trans k2)), k3, fun _ => ⟨k4, k5.trans (z.isReg d5.1.1 g9)⟩,
      fun k => ((tn _ _).trans ((d3 (k ()) fun _ => f3 (x.site (k ())) k).trans (k6 _ k))).cast (by simp) rfl⟩
  · obtain ⟨n2, u2, m2, d1, d2, d3, d4⟩ := s1
    refine ⟨n0 + n2, _, m2, by omega, t2.ends d2, d4, nofun, fun k => ?_⟩
    split at e
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨_, -, _, -, e⟩ := e
      cases e; exact (tn _ _).trans (d3 _ _)
    · cases e; exact (tn _ _).trans (d3 _ _)

theorem walks : Walks := by
  intro c N Fin O P tbl G S s0 ins hR hb hT hN hP hO hH d
  induction d with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ e => nomatch e
  | succ d ih =>
    intro f q i vs fp s t b s' pf ti hl hv r sp ra up m en _
    obtain ⟨i', g, a1, a2, ⟨count, len, H, a3, a4, a5⟩, a6⟩ := hP f q pf
    cases ti.symm.trans a1
    have lk : ∀ f, G f = none → leaks c.T c.P.code G S d f = S f := fun f e => by
      cases d with
      | zero => rfl
      | succ d => funext ex fp sp ra; simp only [leaks, e]
    obtain ⟨n, u, m', b1, b2, b3, b4, b5⟩ := fn_sound (x := ⟨c, N, Fin, s0.mem, q.gap, q.frame, maskOf c.T, i, fp, sp, ra, s, m, leaks c.T c.P.code G S d⟩)
      (y := ⟨O, P, tbl, run (c.env O P) d⟩) hR.lay hN hT
      ⟨fun f q i a b vs fp s t z s' e1 e2 e3 => ih f q i vs fp s t z s' a b e1 e2 e3,
        fun f k i a b vs fp s r e => by have := (hO f k a).2 i b vs fp s r e; rwa [← lk f (hO f k a).1] at this,
        fun f e k i a b vs fp s r g => by have := (hH f e k a).2 i b vs fp s r g; rwa [← lk f (hH f e k a).1] at this⟩
      rfl rfl rfl a3 (fun j => chain_decodes hR.image.1 hb hT count a4 a5 a6 (j.imp id fun j => by have := hR.image.2; omega)) en hl hv r
    refine ⟨n, u, m', b1, b2, ?_⟩
    simp only [Bool.and_false, Bool.false_eq_true, if_false]
    exact ⟨b3, fun e => ⟨(b4 e).1, fun v hv _ => by cases hv; exact (b4 e).2⟩, fun ex k => by simp only [leaks, a2]; exact b5 k⟩

end Small
