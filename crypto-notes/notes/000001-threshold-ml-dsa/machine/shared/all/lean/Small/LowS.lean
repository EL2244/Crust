import Small.LowT
/-! Slices and arguments. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {C : Cfg} {x : Ctx} {d : Dyn} {v : Lang.St} {E : Env} {enter : Fn → Nat → Ir.St → Out} {frame fp n0 n n' : Nat} {s : Ir.St}
  {p : Code} {t : Events}

/-- Address and length of a region of the running procedure. -/
def spot (x : Ctx) (d : Dyn) (r : Region) : Nat × Nat := (d.ad.getD r.a 0 + r.off <<< sh (x.h.arr r.a).w, r.len)

theorem exec_lea {y : Nat} {r : Ref} (h : r.at fp s < 2 ^ 64) : exec E enter fp frame (.ins (.lea y r)) s = some ([], false, s.set y (r.at fp s)) := by
  rw [Ir.exec]; simp only [Ins.run, h, if_true]; rfl
theorem lowS_sound (hb : d.base = E.base) {y : Slice} {c f r} (h : lowS C x y n = some (p, c, n', f)) (hn : n0 ≤ n)
    (hv : View x n0 d (fun _ => True) v s) (ht : ∀ e ∈ [y.off, y.len], ∀ T ∈ e.tables, TabAt C d.base s T) (hr : Reg v y r t) :
    n ≤ n' ∧ (x.acc y.a).isSome ∧ noLeak t = [] ∧ ∃ u s', exec E enter d.fp frame p s = some (List.map .leak u, false, s') ∧ Same n s s' ∧
      Leads c n' d.fp s' (spot x d r).1 r.len ∧ ∀ κ, Turns (f d κ) t (u.map .leak) (κ (spot x d r)) := by
  obtain ⟨t1, t2, ⟨eo, rfl⟩, ⟨el, rfl⟩, ra, rb, rfl⟩ := hr
  simp only [lowS, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c0, hc, p1, o1, n1, f1, h1, p2, o2, n2, f2, h2, h⟩ := h
  obtain ⟨l1, b1, -, u1, s1, e1, k1, v1, w1⟩ := lowE_sound (enter := enter) (frame := frame) hb _ h1 hn hv (only_true _) (ht _ (by simp)) eo
  obtain ⟨l2, b2, -, u2, s2, e2, k2, v2, w2⟩ := lowE_sound (enter := enter) (frame := frame) hb _ h2 (Nat.le_trans hn l1) (hv.same k1 hn)
    (only_true _) (fun T hT => (ht _ (by simp) T hT).same k1) el
  simp only [if_true, Bool.false_eq_true, if_false, Nat.add_zero] at v1 v2
  have k12 := k1.trans k2 l1
  obtain ⟨a1, a2⟩ := (hv.same k12 hn).arr _ c0 hc
  have lt := a2.end_lt (hv.same k12 hn).ends
  have le : r.off <<< sh (x.h.arr y.a).w ≤ (v.arr y.a).size * nb (x.h.arr y.a).w := by rw [shl_sh]; exact Nat.mul_le_mul_right _ (by omega)
  rw [← k2.opd b1] at v1
  rcases hp : place C.both (c0.base) (c0.disp) (sh (x.h.arr y.a).w) o1 (split y.off) (n2) with ⟨pp, pr, pn⟩
  rw [hp] at h
  dsimp only at h
  obtain ⟨l3, q1, -, -, s3, e3, k3, r3⟩ := place_sound (E := E) (enter := enter) (frame := frame) (fp := d.fp) (s := s2) hp
    (fun z hz => by have := a1.low.1 z hz; omega) (b1.mono l2) (by rw [a1.at_, v1]; omega)
  rw [a1.at_, v1] at r3
  have tn : ∀ κ : Nat × Nat → Tr, Turns ((f1.shown d >>= fun j => f2.shown d >>= fun m => pure (d.ad.getD y.a 0 + j <<< sh (x.h.arr y.a).w, m)) κ)
      ([.leak (y.off.leak v), .leak [r.off]] ++ [.leak (y.len.leak v), .leak [r.len]]) ((u1 ++ u2).map .leak) (κ (spot x d r)) := fun κ => by
    rw [List.map_append, spot, ra]
    exact (Words.shown_turns w1 _ _).trans (Words.shown_turns w2 _ _)
  split at h
  · rename_i hi
    cases h
    have hi := Option.isNone_iff_eq_none.1 hi
    refine ⟨by omega, by rw [hc]; rfl, rfl, u1 ++ u2, s3, (exec_seq e1 (exec_seq e2 e3)).trans (by simp), k12.trans k3 (by omega),
      ⟨?_, (k3.opd b2).trans v2, q1, b2.mono l3⟩, tn⟩
    simp only [Ref.at, hi, Option.elim_none, Nat.zero_shiftLeft, Nat.add_zero] at r3
    rw [spot, ra]; exact r3
  · cases h
    have k4 : Same pn s3 (s3.set pn (d.ad.getD y.a 0 + r.off <<< sh (x.h.arr y.a).w)) := Same.set (Nat.le_refl _)
    refine ⟨by omega, by rw [hc]; rfl, rfl, u1 ++ u2, s3.set pn (d.ad.getD y.a 0 + r.off <<< sh (x.h.arr y.a).w), (exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_lea (by rw [r3]; omega))))).trans (by rw [r3]; simp),
      k12.trans (k3.trans k4 l3) (by omega), ⟨?_, (k4.opd (b2.mono l3)).trans ((k3.opd b2).trans v2), fun z hz => by cases hz; omega,
      b2.mono (by omega)⟩, tn⟩
    rw [spot, ra]; exact var_set_same ..
theorem lowArgs_sound (hb : d.base = E.base) {es : List Expr} {vars : List Var} {os f vs} (h : lowArgs C x es vars n = some (p, os, n', f))
    (hn : n0 ≤ n) (hv : View x n0 d (fun _ => True) v s) (ht : ∀ e ∈ es, ∀ T ∈ e.tables, TabAt C d.base s T) (hr : Vals v es vs t) :
    n ≤ n' ∧ vs.length = es.length ∧ (∀ o ∈ os, o.below n') ∧ (∀ j < vs.length, vs.getD j 0 < (vars.getD j ⟨"", .u64, .sec⟩).w.lim) ∧
      noLeak t = [] ∧ ∃ u s', exec E enter d.fp frame p s = some (List.map .leak u, false, s') ∧ Same n s s' ∧ os.map (·.val s') = vs ∧
      ∀ κ, Turns (f d κ) t (u.map .leak) (κ ()) := by
  induction es generalizing vars os f vs p n n0 s t with
  | nil =>
    cases h
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨Nat.le_refl _, rfl, nofun, nofun, rfl, [], s, exec_skip, .refl .., rfl, fun _ => .refl _⟩
  | cons e es ih =>
    cases vars with
    | nil => cases h
    | cons w vars =>
      obtain ⟨a, vs', t', ea, hr, rfl, rfl⟩ := hr
      simp only [lowArgs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨_, hg, p1, o1, n1, f1, h1, p2, os2, n2, f2, h2, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨l1, b1, x1, u1, s1, e1, k1, v1, w1⟩ := lowE_sound (enter := enter) (frame := frame) hb _ h1 hn hv (only_true _) (ht _ (by simp)) ea
      obtain ⟨l2, len, b2, x2, nl, u2, s2, e2, k2, v2, w2⟩ := ih h2 (Nat.le_trans hn l1) (hv.same k1 hn)
        (fun e he T hT => (ht e (List.mem_cons_of_mem _ he) T hT).same k1) hr
      simp only [Bool.false_eq_true, if_false, Nat.add_zero] at v1
      refine ⟨by omega, by simp [len], fun o ho => (List.mem_cons.1 ho).elim (· ▸ b1.mono l2) (b2 o), fun j hj => ?_, nl, u1 ++ u2, s2,
        by rw [List.map_append]; exact exec_seq e1 e2, k1.trans k2 l1, by rw [List.map_cons, k2.opd b1, v1, v2], fun κ => ?_⟩
      · cases j with
        | zero => exact Nat.lt_of_lt_of_le x1 (fits_lim (guard_some hg))
        | succ j => exact x2 j (by simpa using hj)
      · rw [List.map_append]; exact (Words.run_turns w1 _).trans (w2 κ)
/-- The paths cs lead to the regions rs, which suit the parameters as. -/
def Passes (x : Ctx) (d : Dyn) (n : Nat) (s : Ir.St) : List Acc → List Region → List Arr → Prop
  | c :: cs, r :: rs, a :: as => (Leads c n d.fp s (spot x d r).1 r.len ∧ (x.acc r.a).isSome ∧ (x.h.arr r.a).w = a.w ∧
      (a.out → x.h.writable r.a)) ∧ Passes x d n s cs rs as
  | [], [], [] => True
  | _, _, _ => False
theorem Passes.same {cs rs as} {s' : Ir.St} (h : Passes x d n s cs rs as) (k : Same n' s s') (hn : n ≤ n') : Passes x d n s' cs rs as := by
  induction cs generalizing rs as with
  | nil => cases rs <;> cases as <;> exact h
  | cons c cs ih =>
    cases rs <;> cases as <;> try exact h
    exact ⟨⟨h.1.1.same k hn, h.1.2⟩, ih h.2⟩
theorem Passes.mono {cs rs as} (h : Passes x d n s cs rs as) (hn : n ≤ n') : Passes x d n' s cs rs as := by
  induction cs generalizing rs as with
  | nil => cases rs <;> cases as <;> exact h
  | cons c cs ih =>
    cases rs <;> cases as <;> try exact h
    exact ⟨⟨h.1.1.mono hn, h.1.2⟩, ih h.2⟩
theorem lowArrs_sound (hb : d.base = E.base) {ys : List Slice} {as : List Arr} {cs f rs} (h : lowArrs C x ys as n = some (p, cs, n', f))
    (hn : n0 ≤ n) (hv : View x n0 d (fun _ => True) v s)
    (ht : ∀ e ∈ ys.flatMap fun y => [y.off, y.len], ∀ T ∈ e.tables, TabAt C d.base s T) (hr : Regs v ys rs t) :
    n ≤ n' ∧ noLeak t = [] ∧ (∀ r ∈ rs, r.off + r.len ≤ (v.arr r.a).size) ∧
      ∃ u s', exec E enter d.fp frame p s = some (List.map .leak u, false, s') ∧ Same n s s' ∧
      Passes x d n' s' cs rs as ∧ ∀ κ, Turns (f d κ) t (u.map .leak) (κ (rs.map (spot x d))) := by
  induction ys generalizing as cs f rs p n n0 s t with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hr
    cases as <;> cases h
    exact ⟨Nat.le_refl _, rfl, nofun, [], s, exec_skip, .refl .., trivial, fun _ => .refl _⟩
  | cons y ys ih =>
    cases as with
    | nil => cases h
    | cons a as =>
      obtain ⟨r, rs', t1, t2, hr1, hr, rfl, rfl⟩ := hr
      simp only [lowArrs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨_, hg, p1, c1, n1, f1, h1, p2, cs2, n2, f2, h2, rfl, rfl, rfl, rfl⟩ := h
      have hg := guard_some hg
      obtain ⟨l1, ac, nl1, u1, s1, e1, k1, v1, w1⟩ := lowS_sound (enter := enter) (frame := frame) hb h1 hn hv
        (fun e he => ht e (by rw [List.flatMap_cons]; exact List.mem_append_left _ he)) hr1
      obtain ⟨l2, nl2, inb, u2, s2, e2, k2, v2, w2⟩ := ih h2 (Nat.le_trans hn l1) (hv.same k1 hn)
        (fun e he T hT => (ht e (by rw [List.flatMap_cons]; exact List.mem_append_right _ he) T hT).same k1) hr
      obtain ⟨_, _, -, -, ra, rb, -⟩ := hr1
      refine ⟨by omega, by rw [noLeak_append, nl1, nl2]; rfl, fun q hq => (List.mem_cons.1 hq).elim (fun e => by rw [e, ra]; exact rb) (inb q),
        u1 ++ u2, s2, by rw [List.map_append]; exact exec_seq e1 e2, k1.trans k2 l1,
        ⟨⟨(v1.same k2 (Nat.le_refl _)).mono l2, by rw [ra]; exact ac, by rw [ra]; exact hg.1, fun ho => by rw [ra]; simpa [ho] using hg.2⟩, v2⟩, fun κ => ?_⟩
      rw [List.map_append]; exact (w1 _).trans (w2 _)
theorem ptr_sound {c : Acc} {a len : Nat} (h : Leads c n0 fp s a len) (ha : a < 2 ^ 64) :
    exec E enter fp frame (ptr c n) s = some ([], false, s.set n a) := by
  have e : Ref.at fp s ⟨c.base, none, 0, c.disp⟩ = a := by simpa [Ref.at] using h.at_
  rw [ptr, exec_lea (by rw [e]; exact ha), e]
theorem pass_sound {cs rs as os} (h : pass cs as n = (p, os, n')) (hp : Passes x d n s cs rs as) (ha : ∀ r ∈ rs, (spot x d r).1 < 2 ^ 64) :
    n ≤ n' ∧ ∃ s', exec E enter d.fp frame p s = some ([], false, s') ∧ Same n s s' ∧ (∀ o ∈ os, o.below n') ∧
      os.map (·.val s') = passed (rs.map (spot x d)) as := by
  induction cs generalizing rs as os p n n' s with
  | nil =>
    cases rs <;> cases as <;> first | cases hp | skip
    cases h
    exact ⟨Nat.le_refl _, s, exec_skip, .refl .., nofun, rfl⟩
  | cons c cs ih =>
    cases rs <;> cases as <;> first | exact hp.elim | skip
    rename_i r rs a as
    rcases hq : pass cs as (n + 1) with ⟨pp, po, pn⟩
    simp only [pass, hq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have k1 : Same n s (s.set n (spot x d r).1) := .set (Nat.le_refl _)
    obtain ⟨l2, s2, e2, k2, b2, v2⟩ := ih (n := n + 1) (s := s.set n (spot x d r).1) hq ((hp.2.same k1 (Nat.le_refl _)).mono (by omega))
      fun q hq => ha q (List.mem_cons_of_mem _ hq)
    have y1 : s2.var n = (spot x d r).1 := (k2.var n (by omega)).trans (var_set_same ..)
    have y2 : c.len.val s2 = r.len := ((k1.trans k2 (by omega)).opd hp.1.1.low.2).trans hp.1.1.len
    refine ⟨by omega, s2, exec_seq (ptr_sound hp.1.1 (ha r List.mem_cons_self)) e2, k1.trans k2 (by omega), fun o ho => ?_, ?_⟩
    · have b1 : Opd.below pn (.var n) := show n < _ by omega
      split at ho <;> simp only [List.mem_cons] at ho
      · exact ho.elim (· ▸ b1) (b2 o)
      · rcases ho with rfl | rfl | ho
        · exact b1
        · exact hp.1.1.low.2.mono (by omega)
        · exact b2 o ho
    · simp only [List.map_cons, passed]
      have y1 : Opd.val s2 (.var n) = (spot x d r).1 := y1
      split <;> simp only [List.map_cons, v2, y2, y1] <;> rfl
theorem movs_sound {os : List Opd} (ho : ∀ o ∈ os, o.below n) :
    ∃ s', exec E enter fp frame (movs n os) s = some ([], false, s') ∧ Same n s s' ∧
      ∀ j < os.length, s'.var (n + j) = (os.map (·.val s)).getD j 0 := by
  suffices ∀ (os : List Opd) (k : Nat) (s : Ir.St), n ≤ k → (∀ o ∈ os, o.below n) → ∃ s', exec E enter fp frame (movs k os) s = some ([], false, s') ∧
      Same k s s' ∧ ∀ j < os.length, s'.var (k + j) = (os.map (·.val s)).getD j 0 from this os n s (Nat.le_refl _) ho
  intro os
  induction os with
  | nil => exact fun k s _ _ => ⟨s, exec_skip, .refl .., nofun⟩
  | cons o os ih =>
    intro k s hk ho
    have k1 : Same k s (s.set k (o.val s)) := .set (Nat.le_refl _)
    obtain ⟨s2, e2, k2, v2⟩ := ih (k + 1) (s.set k (o.val s)) (by omega) fun q hq => ho q (List.mem_cons_of_mem _ hq)
    refine ⟨s2, exec_seq (exec_mov ..) e2, k1.trans k2 (by omega), fun j hj => ?_⟩
    cases j with
    | zero => exact (k2.var k (by omega)).trans (var_set_same ..)
    | succ j =>
      rw [show k + (j + 1) = k + 1 + j by omega, v2 j (by simpa using hj), List.map_cons, List.getD_cons_succ]
      congr 1
      exact List.map_congr_left fun q hq => k1.opd ((ho q (List.mem_cons_of_mem _ hq)).mono hk)

end Small
