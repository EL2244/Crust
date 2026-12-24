import Small.WalkRealB
/-! Instructions with code. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store
variable {x : Scope} {E E' : Num} {s s' : Ir.St} {m : State} {l : List Mop} {os : List (List Nat)} {ws : List Nat}

variable {pc H : Nat} {L : List (Mop × Nat)} {i : Ins}
/-- What real_sim says. -/
def Done (x : Scope) (i : Ins) (pc : Nat) (L : List (Mop × Nat)) (E' : Num) (os : List (List Nat)) (s' : Ir.St) (ws : List Nat) (m : State)
    (H : Nat) : Prop :=
  Sim x m os.length (if i.loud then [.leak ws] else []) (Frag.steps i.loud pc L os) false s'
    ⟨some E', (adv pc os.length L).1, (adv pc os.length L).2, H⟩
theorem adv_one {o : Mop} {n : Nat} {α : Type} {a : α} : (adv pc [a].length ((o, n) :: L)).1 = pc + n := by
  simp only [List.length_cons, List.length_nil, adv, force_eq]
theorem map_cons {o : Mop} {l : List Mop} (h : L.map (·.1) = o :: l) : ∃ n L', L = (o, n) :: L' ∧ L'.map (·.1) = l := by
  match L, h with
  | (_, n) :: L', h => cases h; exact ⟨n, L', rfl, rfl⟩
theorem set_twice {e p q : Nat} (hs : m.r.size = 64) (he : e < 64) (h : p % 256 = q) {i j : Nat} {f : Option (Nat × Nat)} :
    State.set { State.set { m with ip := i, flag := f } e p with ip := j } e (State.reg { State.set { m with ip := i, flag := f } e p with ip := j } e % 2 ^ (8 * 1)) =
      State.set { m with ip := j, flag := f } e q := by
  simp [State.set, State.reg, wr, rd, Array.setIfInBounds_setIfInBounds, hs, he, h]
/-- The comparison. -/
theorem cmp_step (ok : x.Ok) {u n : Nat} {v : Src} {c k : Cond} {a b : Opd} {val : Nat → Nat} (hd : Dec x.c x.m0 pc (.cmp u v) n)
    (h : At x E pc s m) (y : Val x val E s m) (e : E.isCmp x.F u v c a b = some k) (ha : a.val s < 2 ^ 64) (hb : b.val s < 2 ^ 64) :
    ∃ m1 z, Steps x.N 1 m [.leak ((x.c.P.code + pc) :: (E.offs x.F v).map (x.fp + ·))] m1 ∧ Inv x E s m1 ∧ m1.flag = some z ∧
      m1.ip = x.c.P.code + (pc + n) ∧ m1.r = m.r ∧ k.holds z.1 z.2 = c.holds (a.val s) (b.val s) := by
  obtain ⟨z, p, q⟩ := (y.ip (x.c.P.code + (pc + n)) m.flag).isCmp ok (h.1.1.ip _ _) e ha hb
  have b1 := h.1.ip (x.c.P.code + (pc + n)) (some (m.reg u, z))
  exact ⟨_, _, hd.go ok h.1.1 h.2 (by simp only [Mop.run, p]; rfl) b1.1, b1, rfl, rfl, rfl, q⟩
theorem One.done (ok : x.Ok) {o : Mop} {n : Nat} (hc : Chain x.c x.m0 pc ((o, n) :: L)) (h : At x E pc s m)
    (k : One x i o E' os s' ws { m with ip := x.c.P.code + (pc + n) }) : Done x i pc ((o, n) :: L) E' os s' ws m H := by
  obtain ⟨off, rfl, k⟩ := k
  obtain ⟨m', a, b, c⟩ := k m.flag
  refine ⟨1, _, m', Nat.le_refl _, .inl (hc.1.go ok h.1.1 h.2 a b.1), fun ex j => ?_, E', rfl, b, by rw [c, adv_one]⟩
  cases i.loud
  · exact .put_one _ _
  · exact Turns.get_leak (k := fun w => .put (_ ++ w) (j ())) _ (.put_one _ _)
variable {c c' : Cond} {d u e e' e'' n1 n2 n3 p q z : Nat} {a b : Opd} {v : Src}
theorem bit_lt (p : Prop) [Decidable p] : bit p < 2 := by unfold bit; split <;> decide
theorem real_setb (ok : x.Ok)  (hc : Chain x.c x.m0 pc ((.cmp u v, n1) :: (.setb c' e, n2) :: (.get 1 e' (.reg e''), n3) :: L)) (h : At x E pc s m)
    (he : E.real x.F (.set c d a b) (.cmp u v :: .setb c' e :: .get 1 e' (.reg e'') :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.set c d a b).run x.c.P.code x.fp s = some (s', ws)) : Done x (.set c d a b) pc ((.cmp u v, n1) :: (.setb c' e, n2) :: (.get 1 e' (.reg e''), n3) :: L) E' os s' ws m H := by
  simp only [Ins.run] at r
  split at r <;> cases r
  rename_i g
  obtain ⟨val, y⟩ := h.1.2
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  obtain ⟨k1, k2, rfl, rfl⟩ := k
  obtain ⟨m1, z, t1, b1, f1, ip1, r1, hz⟩ := cmp_step ok hc.1 h y k1 g.1 g.2
  have bt := bit_lt (c.holds (a.val s) (b.val s) = true)
  have e32 : e'' < 32 := Nat.not_le.1 fun j => nomatch (ok.okd k2).2.2.2.2.2.2 j
  have sz := reg_lt b1.1.regs.1 e32
  have b2 := (b1.ip (x.c.P.code + (pc + n1 + n2)) m1.flag).1.set ok k2 (v := m1.reg e'' / 256 * 256 + bit (c.holds (a.val s) (b.val s) = true))
    (low_fits (by omega))
  have t2 := hc.2.1.go ok b1.1 ip1 (w := []) (by simp only [Mop.run, f1, Option.bind_eq_bind, Option.bind_some, hz]; rw [← f1]; rfl) b2
  have b3 := (b1.ip (x.c.P.code + (pc + n1 + n2 + n3)) m1.flag).new ok k2 (v := bit (c.holds (a.val s) (b.val s) = true))
    (low_fits (by omega)) (new_lt hn) (y := d)
  have t3 := hc.2.2.1.go ok b2 rfl (w := []) (by
    simp only [Mop.run, Src.val, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq, and_true]
    exact set_twice b1.1.regs.1.1 (by omega) (by omega)) b3.1
  exact ⟨3, _, _, Nat.le_refl _, .inl (t1.trans (t2.trans t3)), fun ex j => .put _ (.put _ (.put_one _ _)), _, rfl, b3,
    by simp only [List.length_cons, List.length_nil, adv, force_eq]; rfl⟩
theorem real_cset (ok : x.Ok)  (hc : Chain x.c x.m0 pc ((.cmp u v, n1) :: (.pick c' e (.imm 1) (.imm 0), n2) :: L)) (h : At x E pc s m)
    (he : E.real x.F (.set c d a b) (.cmp u v :: .pick c' e (.imm 1) (.imm 0) :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.set c d a b).run x.c.P.code x.fp s = some (s', ws)) : Done x (.set c d a b) pc ((.cmp u v, n1) :: (.pick c' e (.imm 1) (.imm 0), n2) :: L) E' os s' ws m H := by
  simp only [Ins.run] at r
  split at r <;> cases r
  rename_i g
  obtain ⟨val, y⟩ := h.1.2
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  obtain ⟨m1, z, t1, b1, f1, ip1, r1, hz⟩ := cmp_step ok hc.1 h y k.1 g.1 g.2
  have bt := bit_lt (c.holds (a.val s) (b.val s) = true)
  have b3 := (b1.ip (x.c.P.code + (pc + n1 + n2)) m1.flag).new ok k.2 (v := bit (c.holds (a.val s) (b.val s) = true))
    (low_fits (by omega)) (new_lt hn) (y := d)
  have t2 := hc.2.1.go ok b1.1 ip1 (w := []) (by
    simp only [Mop.run, Src.val, f1, hz, Option.bind_eq_bind, Option.bind_some, bit]; rw [← f1]; rfl) b3.1
  exact ⟨2, _, _, Nat.le_refl _, .inl (t1.trans t2), fun ex j => .put _ (.put_one _ _), _, rfl, b3,
    by simp only [List.length_cons, List.length_nil, adv, force_eq]; rfl⟩
theorem real_sel (ok : x.Ok)  (hc : Chain x.c x.m0 pc ((.cmp u (.imm 0), n1) :: (.pick c' e (.reg p) (.reg q), n2) :: L)) (h : At x E pc s m)
    (he : E.real x.F (.sel d z a b) (.cmp u (.imm 0) :: .pick c' e (.reg p) (.reg q) :: l) = some (E', os)) (hn : E'.n < 2 ^ 64)
    (r : (Ins.sel d z a b).run x.c.P.code x.fp s = some (s', ws)) : Done x (.sel d z a b) pc ((.cmp u (.imm 0), n1) :: (.pick c' e (.reg p) (.reg q), n2) :: L) E' os s' ws m H := by
  simp only [Ins.run] at r
  split at r <;> cases r
  rename_i g
  obtain ⟨val, y⟩ := h.1.2
  simp only [Num.real, ite_some, Prod.mk.injEq] at he
  obtain ⟨k, rfl, rfl⟩ := he
  obtain ⟨-, k1, k2, k3⟩ := k
  have b1 := h.1.ip (x.c.P.code + (pc + n1)) (some (s.var z, 0))
  have t1 := hc.1.go ok h.1.1 h.2 (w := []) (by
    have e : State.reg { m with ip := x.c.P.code + (pc + n1) } u = s.var z := y.isReg h.1.1 k1
    simp only [Mop.run, Src.val, Option.bind_eq_bind, Option.bind_some, e]; rfl) b1.1
  have b3 := (h.1.ip (x.c.P.code + (pc + n1 + n2)) (some (s.var z, 0))).new ok k2 (y := d)
    (v := if s.var z = 0 then b.val s else a.val s) (low_fits (by split; exact g.2.2; exact g.2.1)) (new_lt hn)
  have t2 := hc.2.1.go ok b1.1 rfl (w := []) (by
    have p1 : a.val s % 2 ^ (8 * 8) = a.val s := Nat.mod_eq_of_lt g.2.1
    have p2 : b.val s % 2 ^ (8 * 8) = b.val s := Nat.mod_eq_of_lt g.2.2
    rcases k3 with ⟨rfl, i, j⟩ | ⟨rfl, i, j⟩ <;>
    · have i := y.isReg h.1.1 i
      have j := y.isReg h.1.1 j
      simp only [State.reg] at i j
      by_cases w : s.var z = 0 <;> simp [Mop.run, Src.val, State.reg, i, j, p1, p2, Cond.holds, w]) b3.1
  exact ⟨2, _, _, Nat.le_refl _, .inl (t1.trans t2), fun ex j => .put _ (.put_one _ _), _, rfl, b3,
    by simp only [List.length_cons, List.length_nil, adv, force_eq]; rfl⟩
theorem real_sim (ok : x.Ok) (hc : Chain x.c x.m0 pc L) (h : At x E pc s m) (he : E.real x.F i (L.map (·.1)) = some (E', os))
    (hn : E'.n < 2 ^ 64) (r : i.run x.c.P.code x.fp s = some (s', ws)) : Done x i pc L E' os s' ws m H := by
  generalize hl : L.map (·.1) = l at he
  have e := he
  have h' := fun n => h.1.ip (x.c.P.code + (pc + n)) m.flag
  unfold Num.real at e
  split at e
  case h_16 => cases e
  all_goals obtain ⟨n1, L1, rfl, h1⟩ := map_cons hl
  · exact (real_alu ok (h' _) he hn r).done ok hc h
  · exact (real_add ok (h' _) he hn r).done ok hc h
  · exact (real_sub ok (h' _) he hn r).done ok hc h
  · exact (real_mul2 ok (h' _) he hn r).done ok hc h
  · exact (real_div2 ok (h' _) he hn r).done ok hc h
  · exact (real_low ok (h' _) he hn r).done ok hc h
  · obtain ⟨n2, L2, rfl, h2⟩ := map_cons h1
    obtain ⟨n3, L3, rfl, -⟩ := map_cons h2
    exact real_setb ok hc h he hn r
  · obtain ⟨n2, L2, rfl, -⟩ := map_cons h1
    exact real_cset ok hc h he hn r
  · obtain ⟨n2, L2, rfl, -⟩ := map_cons h1
    exact real_sel ok hc h he hn r
  · exact (real_lea ok (h' _) he hn r).done ok hc h
  · exact (real_get ok (h' _) he hn r).done ok hc h
  · exact (real_put ok (h' _) he hn r).done ok hc h
  · exact (real_shift ok (h' _) he hn r).done ok hc h
  · exact (real_vec ok (h' _) he hn r).done ok hc h
  · exact (real_dup ok (h' _) he hn r).done ok hc h

end Small
