import Small.LowOp
/-! Expressions. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {C : Cfg} {x : Ctx} {d : Dyn} {live : Nat → Prop} {v : Lang.St} {E : Env} {enter : Fn → Nat → Ir.St → Out} {frame : Nat}

theorem Holds.end_lt {s : Ir.St} {a : Nat} {w : W} {A : Array Nat} (h : Holds s a w A)
    (he : ∀ r ∈ s.read ++ s.write, r.1 + r.2 + 2 ^ 33 ≤ 2 ^ 64) : a + A.size * nb w + 2 ^ 33 ≤ 2 ^ 64 := by
  obtain ⟨r, hr, _, y⟩ := inside_iff.1 h.1
  have := he r hr; omega
theorem nb_pos (w : W) : 0 < nb w := Nat.two_pow_pos _
theorem Holds.entry {s : Ir.St} {a j : Nat} {w : W} {A : Array Nat} (h : Holds s a w A) (hj : j < A.size) :
    j <<< sh w + nb w ≤ A.size * nb w ∧ inside (s.read ++ s.write) (a + j <<< sh w) (nb w) = true ∧ rd A j < w.lim := by
  have e : j <<< sh w + nb w ≤ A.size * nb w := by rw [shl_sh, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  exact ⟨e, inside_sub h.1 (Nat.le_add_right ..) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left e _), by rw [← h.2 j hj, ← nb_bits]; exact load_lt⟩
theorem exec_get {fp k y : Nat} {r : Ref} {s : Ir.St} (h : inside (s.read ++ s.write) (r.at fp s) k = true) :
    exec E enter fp frame (.ins (.get k y r)) s = some ([.leak [r.at fp s]], false, s.set y (load s.mem (r.at fp s) k)) := by
  rw [Ir.exec]; simp only [Ins.run, h, if_true]; rfl
theorem split_lit {op : Op} {w : W} {a b : Expr} {k : Nat} (h : op = .add ∧ w = .u64) :
    (lit? b = some k → b = .lit k ∧ split (.bin op w a b) = k) ∧ (lit? b = none → lit? a = some k → a = .lit k ∧ split (.bin op w a b) = k) := by
  refine ⟨fun e => ⟨by cases b <;> cases e; rfl, by simp [split, h, e]⟩, fun e e' => ⟨by cases a <;> cases e'; rfl, by simp [split, h, e, e']⟩⟩
theorem split_none {ix : Bool} {op : Op} {w : W} {a b : Expr} (h1 : ¬(ix ∧ op = .add ∧ w = .u64 ∧ (lit? b).isSome))
    (h2 : ¬(ix ∧ op = .add ∧ w = .u64 ∧ (lit? a).isSome)) : (if ix then split (.bin op w a b) else 0) = 0 := by
  split
  · rename_i hi
    simp only [split]
    split
    · rename_i h
      cases e : lit? b <;> cases e' : lit? a <;> simp_all
    · rfl
  · rfl
theorem fits_lim {h : Head} {e : Expr} {w : W} (k : fits h e w = true) : (e.width h).lim ≤ w.lim := lim_mono (of_decide_eq_true k)

theorem lowE_sound (hb : d.base = E.base) (e : Expr) : ∀ {ix n0 n p o n' f s val}, lowE C x ix e n = some (p, o, n', f) → n0 ≤ n →
    View x n0 d live v s → e.only live → (∀ T ∈ e.tables, TabAt C d.base s T) → e.eval v = some val →
    n ≤ n' ∧ o.below n' ∧ val < (e.width x.h).lim ∧ ∃ u s', exec E enter d.fp frame p s = some (List.map .leak u, false, s') ∧
      Same n s s' ∧ o.val s' + (if ix then split e else 0) = val ∧ ∀ rest, f d (e.leak v ++ rest) = (u, rest) := by
  have up : ∀ n, Opd.below (n + 1) (.var n) := Nat.lt_succ_self
  induction e with
  | lit k =>
    intro ix n0 n p o n' f s val h _ _ _ _ he
    simp only [lowE] at h
    split at h <;> cases h
    cases he
    exact ⟨Nat.le_refl _, trivial, lt_least ‹_›, [], s, exec_skip, .refl .., by cases ix <;> rfl, fun _ => rfl⟩
  | var y =>
    intro ix n0 n p o n' f s val h hn hv ho _ he
    simp only [lowE] at h
    split at h <;> cases h
    cases he
    rename_i hy
    have := hv.low
    exact ⟨Nat.le_refl _, show _ < _ by omega, (hv.vars y ho hy).2, [], s, exec_skip, .refl .., by
      cases ix <;> exact (hv.vars y ho hy).1, fun _ => rfl⟩
  | len a =>
    intro ix n0 n p o n' f s val h hn hv _ _ he
    simp only [lowE, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    cases h; cases he
    obtain ⟨k1, k2⟩ := hv.arr a c hc
    have := k2.end_lt hv.ends
    have := Nat.le_mul_of_pos_right (v.arr a).size (nb_pos (x.h.arr a).w)
    exact ⟨Nat.le_refl _, k1.low.2.mono hn, show _ < 2 ^ 64 by omega, [], s, exec_skip, .refl .., by cases ix <;> exact k1.len, fun _ => rfl⟩
  | get a i ih =>
    intro ix n0 n p o n' f s val h hn hv ho ht he
    simp only [lowE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨c, hc, p1, o1, n1, f1, h1, rfl, rfl, rfl, rfl⟩ := h
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨j, hj, he⟩ := he
    obtain ⟨hl, rfl⟩ := given_eq he
    obtain ⟨l1, b1, -, u, s1, e1, k1, v1, w1⟩ := ih h1 hn hv ho ht hj
    obtain ⟨a1, a2⟩ := (hv.same k1 hn).arr a c hc
    have en := a2.entry hl
    have lt := a2.end_lt (hv.same k1 hn).ends
    simp only [if_true] at v1
    rcases hp : place C.both (c.base) (c.disp) (sh (x.h.arr a).w) o1 (split i) (n1) with ⟨pp, pr, pn⟩
    dsimp only
    obtain ⟨l2, q1, -, -, s2, e2, k2, r2⟩ := place_sound (E := E) (enter := enter) (frame := frame) (fp := d.fp) (s := s1) hp
      (fun y hy => by have := a1.low.1 y hy; omega) b1 (by rw [a1.at_, v1]; omega)
    rw [a1.at_, v1] at r2
    have a3 := a2.same k2
    refine ⟨by omega, up _, en.2.2, u ++ [[d.ad.getD a 0 + j <<< sh (x.h.arr a).w]], s2.set pn (rd (v.arr a) j), ?_, k1.trans (k2.trans (.set (Nat.le_refl _)) l2) l1, ?_,
      fun rest => ?_⟩
    · rw [List.map_append]
      refine exec_seq e1 ((exec_seq e2 (exec_get ?_)).trans ?_)
      · rw [r2]; exact (a3.entry hl).2.1
      · rw [r2, show load s2.mem _ (2 ^ sh (x.h.arr a).w) = _ from a3.2 j hl]; rfl
    · simp only [Opd.val, var_set_same, split, ite_self, Nat.add_zero]
    · simp only [Expr.leak, hj, Option.getD_some, List.append_assoc, Words.seq, w1]; rfl
  | tab T i ih =>
    intro ix n0 n p o n' f s val h hn hv ho ht he
    simp only [lowE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨off, hc, p1, o1, n1, f1, h1, rfl, rfl, rfl, rfl⟩ := h
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨j, hj, he⟩ := he
    obtain ⟨hl, rfl⟩ := given_eq he
    obtain ⟨l1, b1, -, u, s1, e1, k1, v1, w1⟩ := ih h1 hn hv ho (fun T hT => ht T (List.mem_cons_of_mem _ hT)) hj
    have a2 := ((ht T List.mem_cons_self).same k1) off hc
    have en := a2.entry hl
    have lt := a2.end_lt (hv.same k1 hn).ends
    simp only [if_true] at v1
    generalize hk : (if C.both = true then split i else 0) = k
    have kl : k ≤ split i := by rw [← hk]; split <;> omega
    have k1' : Same n1 s1 (s1.set n1 (E.base + (off + (split i - k) <<< sh T.w))) := .set (Nat.le_refl _)
    have ad : E.base + (off + (split i - k) <<< sh T.w) + 0 + (o1.val s1 + k) <<< sh T.w = d.base + off + j <<< sh T.w := by
      rw [hb, ← v1, shl_sh, shl_sh, shl_sh, show o1.val s1 + split i = split i - k + (o1.val s1 + k) by omega, Nat.add_mul (split i - k)]; omega
    rcases hp : place true (some n1) (0) (sh T.w) o1 (k) (n1 + 1) with ⟨pp, pr, pn⟩
    dsimp only
    obtain ⟨l2, q1, -, -, s2, e2, k2, r2⟩ := place_sound (E := E) (enter := enter) (frame := frame) (fp := d.fp) (s := s1.set n1 (E.base + (off + (split i - k) <<< sh T.w))) hp (fun y hy => by cases hy; omega) (b1.mono (by omega))
      (by simp only [Option.elim_some, var_set_same, k1'.opd b1, ad]; omega)
    simp only [Option.elim_some, var_set_same, k1'.opd b1, ad] at r2
    have a3 := (a2.same k1').same k2
    refine ⟨by omega, up _, en.2.2, u ++ [[d.base + off + j <<< sh T.w]], s2.set pn (rd T.data j), ?_,
      k1.trans (k1'.trans (k2.trans (.set (Nat.le_refl _)) l2) (by omega)) l1, ?_, fun rest => ?_⟩
    · rw [List.map_append]
      refine exec_seq e1 ((exec_seq (t := []) (by rw [Ir.exec]; rfl) (exec_seq e2 (exec_get ?_))).trans ?_)
      · rw [r2]; exact (a3.entry hl).2.1
      · rw [r2, a3.2 j hl]; rfl
    · simp only [Opd.val, var_set_same, split, ite_self, Nat.add_zero]
    · simp only [Expr.leak, hj, Option.getD_some, List.append_assoc, Words.seq, w1]; rfl
  | bin op w a b iha ihb =>
    intro ix n0 n p o n' f s val h hn hv ho ht he
    have ta : ∀ T ∈ a.tables, TabAt C d.base s T := fun T hT => ht T (List.mem_append_left _ hT)
    have tb : ∀ T ∈ b.tables, TabAt C d.base s T := fun T hT => ht T (List.mem_append_right _ hT)
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨va, ea, vb, eb, he⟩ := he
    rw [lowE] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, hc⟩ := hc
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hc
      obtain ⟨rfl, sp⟩ := (split_lit (a := a) ⟨rfl, rfl⟩).1 hk
      cases eb
      obtain ⟨lt, rfl⟩ := given_eq he
      obtain ⟨l1, b1, -, u, s1, e1, k1, v1, w1⟩ := iha h hn hv ho.1 ta ea
      exact ⟨l1, b1, lt, u, s1, e1, k1, by rw [sp]; simpa using v1, fun rest => by simpa [Expr.leak, Op.leak] using w1 rest⟩
    · rename_i hc1
      split at h
      · rename_i hc
        obtain ⟨rfl, rfl, rfl, hc⟩ := hc
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hc
        obtain ⟨rfl, sp⟩ := (split_lit (b := b) ⟨rfl, rfl⟩).2 (by simpa using hc1) hk
        cases ea
        obtain ⟨lt, rfl⟩ := given_eq he
        obtain ⟨l1, b1, -, u, s1, e1, k1, v1, w1⟩ := ihb h hn hv ho.2 tb eb
        exact ⟨l1, b1, lt, u, s1, e1, k1, by rw [sp]; simp at v1 ⊢; omega, fun rest => by simpa [Expr.leak, Op.leak] using w1 rest⟩
      · rename_i hc2
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨_, hg, p1, o1, n1, f1, h1, h⟩ := h
        have hg := guard_some hg
        obtain ⟨l1, b1, x1, u, s1, e1, k1, v1, w1⟩ := iha h1 hn hv ho.1 ta ea
        have x1 := Nat.lt_of_lt_of_le x1 (fits_lim hg.1)
        simp only [Bool.false_eq_true, if_false, Nat.add_zero] at v1
        rw [split_none hc1 hc2]
        split at h
        · rename_i hr
          obtain ⟨rfl, hr⟩ := hr
          cases h
          obtain rfl : b = .lit 0 := by cases b <;> cases hr; rfl
          cases eb
          obtain ⟨-, rfl⟩ := given_eq he
          have z : va >>> (w.bits - 0) = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.sub_zero, ← lim_eq]; exact Nat.div_eq_of_lt x1
          rw [z, Nat.shiftLeft_zero, Nat.mod_eq_of_lt x1, Nat.or_zero]
          refine ⟨l1, b1, x1, u, s1, e1, k1, v1, fun rest => ?_⟩
          simp only [Expr.leak, Op.leak, List.append_assoc, Words.seq, w1, List.nil_append]
          simp [Words.one]
        · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
          obtain ⟨p2, o2, n2, f2, h2, p3, o3, n3, h3, rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨l2, b2, x2, u2, s2, e2, k2, v2, w2⟩ := ihb h2 (Nat.le_trans hn l1) (hv.same k1 hn) ho.2 (fun T hT => (tb T hT).same k1) eb
          have x2 := Nat.lt_of_lt_of_le x2 (fits_lim hg.2)
          simp only [Bool.false_eq_true, if_false, Nat.add_zero] at v2
          have v1' := (k2.opd b1).trans v1
          obtain ⟨l3, b3, u3, s3, e3, k3, v3, w3⟩ := binary_sound (E := E) (enter := enter) (fp := d.fp) (frame := frame) h3 (b1.mono l2) b2
            (by rw [v1', v2]; exact he) (by rw [v1']; exact x1) (by rw [v2]; exact x2)
          refine ⟨by omega, b3, Op.eval_lt he x1 fun h => by rwa [h] at x2, u ++ (u2 ++ u3), s3, ?_, k1.trans (k2.trans k3 l2) l1, v3, fun rest => ?_⟩
          · rw [List.map_append, List.map_append]; exact exec_seq e1 (exec_seq e2 e3)
          · rw [v1', v2] at w3
            simp only [Expr.leak, ea, eb, Option.getD_some, List.append_assoc, Words.seq, w1, w2, w3]
  | sel c a b ihc iha ihb =>
    intro ix n0 n p o n' f s val h hn hv ho ht he
    simp only [lowE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨p1, o1, n1, f1, h1, p2, o2, n2, f2, h2, p3, o3, n3, f3, h3, rfl, rfl, rfl, rfl⟩ := h
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨vc, ec, va, ea, vb, eb, he⟩ := he
    obtain ⟨hc, rfl⟩ := given_eq he
    have tc := fun T (hT : T ∈ c.tables) => ht T (List.mem_append_left _ (List.mem_append_left _ hT))
    have ta := fun T (hT : T ∈ a.tables) => ht T (List.mem_append_left _ (List.mem_append_right _ hT))
    have tb := fun T (hT : T ∈ b.tables) => ht T (List.mem_append_right _ hT)
    obtain ⟨l1, b1, -, u1, s1, e1, k1, v1, w1⟩ := ihc h1 hn hv ho.1 tc ec
    rcases hp : inVar o1 n1 with ⟨pp, pr, pn⟩
    rw [hp] at h2
    dsimp only at h2 ⊢
    obtain ⟨l0, b0, s0, e0, k0, v0⟩ := inVar_sound (E := E) (enter := enter) (fp := d.fp) (frame := frame) (s := s1) hp b1
    have k0 := k1.trans k0 l1
    obtain ⟨l2, b2, x2, u2, s2, e2, k2, v2, w2⟩ := iha h2 (by omega) (hv.same k0 hn) ho.2.1 (fun T hT => (ta T hT).same k0) ea
    have k2' := k0.trans k2 (by omega)
    obtain ⟨l3, b3, x3, u3, s3, e3, k3, v3, w3⟩ := ihb h3 (by omega) (hv.same k2' hn) ho.2.2 (fun T hT => (tb T hT).same k2') eb
    simp only [Bool.false_eq_true, if_false, Nat.add_zero] at v1 v2 v3
    have c3 : s3.var pr = vc := by rw [k3.var _ (by omega), k2.var _ b0, v0, v1]
    have a3 := (k3.opd b2).trans v2
    have la := lim_64 (a.width x.h)
    have lb := lim_64 (b.width x.h)
    refine ⟨by omega, up _, ?_, u1 ++ (u2 ++ u3), s3.set n3 (if vc = 1 then va else vb), ?_, k2'.trans (k3.trans (.set (Nat.le_refl _)) l3) (by omega),
      by simp only [Opd.val, var_set_same, split, ite_self, Nat.add_zero], fun rest => ?_⟩
    · split
      · exact Nat.lt_of_lt_of_le x2 (le_max_left' ..)
      · exact Nat.lt_of_lt_of_le x3 (le_max_right' ..)
    · have e4 : exec E enter d.fp frame (.ins (.sel n3 pr o2 o3)) s3 = some ([], false, s3.set n3 (if vc = 1 then va else vb)) := by
        rw [Ir.exec]
        simp only [Ins.run, c3, a3, v3]
        rw [if_pos (by omega), show (if vc = 0 then vb else va) = if vc = 1 then va else vb by split <;> split <;> omega]; rfl
      exact (exec_seq e1 (exec_seq e0 (exec_seq e2 (exec_seq e3 e4)))).trans (by simp)
    · simp only [Expr.leak, List.append_assoc, Words.seq, w1, w2, w3]
  | low w e ih =>
    intro ix n0 n p o n' f s val h hn hv ho ht he
    simp only [lowE, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨p1, o1, n1, f1, h1, h⟩ := h
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨v1, ev, rfl⟩ := he
    obtain ⟨l1, b1, x1, u, s1, e1, k1, y1, w1⟩ := ih h1 hn hv ho ht ev
    simp only [Bool.false_eq_true, if_false, Nat.add_zero] at y1
    split at h
    · rename_i hf
      cases h
      have := Nat.lt_of_lt_of_le x1 (fits_lim hf)
      exact ⟨l1, b1, Nat.mod_lt _ (lim_pos _), u, s1, e1, k1, by simp only [split, ite_self, Nat.add_zero, Nat.mod_eq_of_lt this, y1], w1⟩
    · rcases hp : inVar o1 n1 with ⟨pp, pr, pn⟩
      rw [hp] at h
      dsimp only at h
      cases h
      obtain ⟨l0, b0, s0, e0, k0, v0⟩ := inVar_sound (E := E) (enter := enter) (fp := d.fp) (frame := frame) (s := s1) hp b1
      refine ⟨by omega, up _, Nat.mod_lt _ (lim_pos _), u, _, (exec_seq e1 (exec_seq e0 (exec_low ..))).trans (by rw [List.append_nil, List.append_nil]),
        k1.trans (k0.trans (.set (Nat.le_refl _)) l0) l1, ?_, w1⟩
      simp only [Opd.val, var_set_same, split, ite_self, Nat.add_zero, nb_bits, v0]
      exact congrArg (· % _) y1
  | fit w e ih =>
    intro ix n0 n p o n' f s val h hn hv ho ht he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨v1, ev, he⟩ := he
    obtain ⟨lt, rfl⟩ := given_eq he
    obtain ⟨l1, b1, -, u, s1, e1, k1, y1, w1⟩ := ih h hn hv ho ht ev
    exact ⟨l1, b1, lt, u, s1, e1, k1, by simpa [split] using y1, w1⟩

end Small
