import MoulinBinary.Settle
import Small.Mem
/-! Code that passes the test ends leaves the last commit in memory. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

theorem andThen_cases {x : Out} {k : Ir.St → Out} {t : Events} {b : Bool} {s : Ir.St} (h : x.andThen k = some (t, b, s)) :
    (x = some (t, true, s) ∧ b = true) ∨ ∃ t1 s1 t2, x = some (t1, false, s1) ∧ k s1 = some (t2, b, s) ∧ t = t1 ++ t2 := by
  unfold Out.andThen at h
  split at h
  · obtain ⟨⟨t2, b2, s2⟩, e, h⟩ := Option.map_eq_some_iff.1 h
    cases h; exact .inr ⟨_, _, _, rfl, e, rfl⟩
  · rename_i n
    cases b
    · exact absurd h (n _ _)
    · exact .inl ⟨h, rfl⟩
theorem ins_run {base fp : Nat} {s s' : Ir.St} {i : Ins} {w : List Nat} (h : i.run base fp s = some (s', w)) :
    (∃ d v, i.dst = some d ∧ s' = s.set d v) ∨ i.dst = none ∧ s'.var = s.var := by
  cases i
  case vec op w d a b => cases b <;> simp only [Ins.run] at h <;> cases h <;> exact .inl ⟨_, _, rfl, rfl⟩
  case put => simp only [Ins.run] at h; split at h <;> cases h; exact .inr ⟨rfl, rfl⟩
  case sel => simp only [Ins.run] at h; obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h; cases h; exact .inl ⟨_, _, rfl, rfl⟩
  all_goals simp only [Ins.run] at h; first
    | (cases h; exact .inl ⟨_, _, rfl, rfl⟩)
    | (split at h <;> cases h; exact .inl ⟨_, _, rfl, rfl⟩)

variable {E : Env} {enter : Fn → Nat → Ir.St → Out} {fp frame a n b m A N B M : Nat}
/-- The four variables have these values. -/
def Points (a n b m A N B M : Nat) (s : Ir.St) : Prop := s.var a = A ∧ s.var n = N ∧ s.var b = B ∧ s.var m = M
def holds (A N B M : Nat) (s : Ir.St) : Store := (bytes s.mem A N, bytes s.mem B M)
theorem Points.set {s : Ir.St} (h : Points a n b m A N B M s) {d : Nat} (hd : (![a, n, b, m].contains d) = true) (v : Nat) :
    Points a n b m A N B M (s.set d v) := by
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hd
  simp only [Points, Ir.St.set, Ir.upd, if_neg (Ne.symm hd.1), if_neg (Ne.symm hd.2.1), if_neg (Ne.symm hd.2.2.1), if_neg (Ne.symm hd.2.2.2)]
  exact h
theorem out_cases (hd : ∀ k, E.durable k = true) {k : Nat} {vs : List Nat} {s s' : Ir.St} {t : Events} {x : Bool}
    (h : out E k vs s = some (t, x, s')) : x = false ∧ s'.var = s.var ∧ s'.mem = s.mem ∧ (k = 3 → ∀ y, final y t = y) ∧
      (k = 1 → ∀ y, final y t = holds (vs.getD 1 0) (vs.getD 2 0) (vs.getD 3 0) (vs.getD 4 0) s) := by
  simp only [out, Option.bind_eq_bind, Option.bind_eq_some_iff, hd, if_true] at h
  obtain ⟨_, -, p, e1, h⟩ := h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, by omega, by omega⟩
  obtain ⟨q, e2, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> cases h
  · exact ⟨rfl, rfl, rfl, fun _ _ => rfl, by omega⟩
  · refine ⟨rfl, rfl, rfl, by omega, fun _ _ => ?_⟩
    unfold bytesOf at e1 e2
    obtain ⟨-, e1⟩ := Option.ite_none_right_eq_some.1 e1
    obtain ⟨-, e2⟩ := Option.ite_none_right_eq_some.1 e2
    cases e1; cases e2; rfl
theorem call_cases (hd : ∀ k, E.durable k = true) {f : Nat} {args : List Opd} {dst : Option Nat} {s s' : Ir.St} {t : Events} {x : Bool}
    (h : exec E enter fp frame (.call f args dst) s = some (t, x, s')) :
    x = false ∧ (s'.var = s.var ∨ ∃ d v, dst = some d ∧ s'.var = (s.set d v).var) ∧
      ∀ k, E.P f = some (.out k) → out E k (args.map (·.val s)) s = some (t, x, s') := by
  rw [Ir.exec] at h
  split at h
  · rename_i q e
    split at h
    · split at h <;> cases h
      refine ⟨rfl, ?_, fun k e' => by rw [e] at e'; cases e'⟩
      cases dst
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl, rfl⟩
    · cases h
  · rename_i d k e
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    simp only [hook, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    cases h
    exact ⟨rfl, .inl rfl, fun k e' => by rw [e] at e'; cases e'⟩
  · rename_i k e
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    exact ⟨(out_cases hd h).1, .inl (out_cases hd h).2.1, fun k' e' => by rw [e] at e'; cases e'; exact h⟩
  · cases h
theorem commits_run (hd : ∀ k, E.durable k = true) (h1 : E.P 1 = some (.out 1)) {x y : Code} (hc : isCommit a n b m x y = true)
    (hs : spares [a, n, b, m] (.seq x y) = true) {s s' : Ir.St} {t : Events} {z : Bool} (hp : Points a n b m A N B M s)
    (h : exec E enter fp frame (.seq x y) s = some (t, z, s')) :
    Points a n b m A N B M s' ∧ ∀ u, final u t = holds A N B M s' := by
  unfold isCommit at hc
  split at hc
  case h_2 => cases hc
  rename_i p a' p' b' io x n' x' m'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ne⟩ := hc
  simp only [spares, Ins.dst, Option.all_some, Bool.and_eq_true] at hs
  have lea : ∀ {d r : Nat} {s : Ir.St} {t z s'}, exec E enter fp frame (.ins (.lea d ⟨some r, none, 0, 0⟩)) s = some (t, z, s') →
      t = [] ∧ z = false ∧ s' = s.set d (s.var r) := fun h => by
    rw [Ir.exec] at h
    obtain ⟨⟨_, _⟩, e, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Ins.run] at e
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    cases e; cases h
    exact ⟨rfl, rfl, rfl⟩
  rw [Ir.exec] at h
  rcases andThen_cases h with ⟨e, -⟩ | ⟨t1, s1, t2, e1, h, rfl⟩
  · cases (lea e).2.1
  obtain ⟨rfl, -, rfl⟩ := lea e1
  rw [Ir.exec] at h
  rcases andThen_cases h with ⟨e, -⟩ | ⟨t1, s2, t3, e2, h, rfl⟩
  · cases (lea e).2.1
  obtain ⟨rfl, -, rfl⟩ := lea e2
  have p1 := hp.set hs.1 (s.var a')
  have p2 := p1.set hs.2.1 ((s.set x (s.var a')).var b')
  obtain ⟨-, k1, k2, -, k3⟩ := out_cases hd ((call_cases hd h).2.2 1 h1)
  refine ⟨by unfold Points; rw [k1]; exact p2, fun u => (k3 rfl u).trans ?_⟩
  have v1 : ((s.set x (s.var a')).set x' ((s.set x (s.var a')).var b')).var x = A := by simp [Ir.St.set, Ir.upd, ne, hp.1]
  have v2 : ((s.set x (s.var a')).set x' ((s.set x (s.var a')).var b')).var x' = B := by
    show Ir.upd _ x' _ x' = B
    rw [Ir.upd, if_pos rfl, p1.2.2.1]
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, Opd.val, v1, v2, p2.2.1, p2.2.2.2, holds, k2]

theorem after_run (hd : ∀ k, E.durable k = true) (h1 : E.P 1 = some (.out 1)) (h3 : E.P 3 = some (.out 3)) (c : Code) :
    ∀ {k k' : Bool} {s s' : Ir.St} {t : Events} {z : Bool} (u : Store), after a n b m c k = some k' → spares [a, n, b, m] c = true →
      Points a n b m A N B M s → (k = true → u = holds A N B M s) → exec E enter fp frame c s = some (t, z, s') →
      Points a n b m A N B M s' ∧ (z = true ∨ k' = true → final u t = holds A N B M s') := by
  induction c with
  | skip =>
    intro k k' s s' t z u ha _ hp hu h
    cases ha; cases h
    exact ⟨hp, fun e => hu (e.resolve_left nofun)⟩
  | seq x y ihx ihy =>
    intro k k' s s' t z u ha hs hp hu h
    rw [after] at ha
    split at ha
    · rename_i hc
      exact (commits_run hd h1 hc hs hp h).imp_right fun e _ => e u
    obtain ⟨j, a1, a2⟩ := Option.bind_eq_some_iff.1 ha
    simp only [spares, Bool.and_eq_true] at hs
    rw [Ir.exec] at h
    rcases andThen_cases h with ⟨e, -⟩ | ⟨t1, s1, t2, e1, e2, rfl⟩
    · exact (ihx u a1 hs.1 hp hu e).imp_right fun e _ => e (.inl rfl)
    · obtain ⟨p1, f1⟩ := ihx u a1 hs.1 hp hu e1
      rw [final_append]
      exact ihy _ a2 hs.2 p1 (fun e => f1 (.inr e)) e2
  | ins i =>
    intro k k' s s' t z u ha hs hp hu h
    rw [Ir.exec] at h
    obtain ⟨⟨s1, w⟩, e, h⟩ := Option.map_eq_some_iff.1 h
    cases ha; cases h
    have f : final u (if i.loud then [.leak w] else []) = u := by split <;> rfl
    rw [f]
    rcases ins_run e with ⟨d, v, e1, rfl⟩ | ⟨e1, e2⟩
    · rw [spares, e1] at hs
      exact ⟨hp.set hs v, fun e => hu (Bool.and_eq_true_iff.1 (e.resolve_left nofun)).1⟩
    · exact ⟨by unfold Points; rw [e2]; exact hp, fun e => by simp [e1] at e⟩
  | ite c x y p q ihp ihq =>
    intro k k' s s' t z u ha hs hp hu h
    obtain ⟨j, a1, ha⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨j', a2, rfl⟩ := Option.map_eq_some_iff.1 ha
    simp only [spares, Bool.and_eq_true] at hs
    rw [Ir.exec] at h
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨⟨t1, z1, s1⟩, e, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    split at e
    · exact (ihp u a1 hs.1 hp hu e).imp_right fun f g => f (g.imp_right fun g => (Bool.and_eq_true_iff.1 g).1)
    · exact (ihq u a2 hs.2 hp hu e).imp_right fun f g => f (g.imp_right fun g => (Bool.and_eq_true_iff.1 g).2)
  | loop i hi step body ih =>
    intro k k' s s' t z u ha hs hp hu h
    clear hu
    obtain ⟨j, a1, rfl⟩ := Option.map_eq_some_iff.1 ha
    rw [Ir.exec] at h
    replace h := (Option.ite_none_right_eq_some.1 h).2
    replace h := Option.map_eq_some_iff.1 h
    obtain ⟨⟨t1, z1, s1⟩, e, h⟩ := h
    cases h
    show _ ∧ (_ → final u t1 = _)
    generalize (hi.val s - s.var i + step - 1) / step = r at e
    induction r generalizing s t1 u with
    | zero => cases e
    | succ r ihr =>
      rw [rounds] at e
      rcases andThen_cases e with ⟨e, -⟩ | ⟨t2, s2, t3, e1, e2, rfl⟩
      · rcases andThen_cases e with ⟨e, -⟩ | ⟨_, _, _, -, e, -⟩
        · exact (ih u a1 hs hp nofun e).imp_right fun e _ => e (.inl rfl)
        · cases (Option.ite_none_right_eq_some.1 e).2
      · rcases andThen_cases e1 with ⟨-, e⟩ | ⟨t4, s4, _, e3, e4, rfl⟩
        · cases e
        cases (Option.ite_none_right_eq_some.1 e4).2
        have p2 := (ih u a1 hs hp nofun e3).1
        split at e2
        · rw [final_append]; apply ihr <;> first | exact p2 | exact e2
        · cases (Option.ite_none_right_eq_some.1 e2).2
          exact ⟨p2, fun e => by simp at e⟩
  | zero off len =>
    intro k k' s s' t z u ha _ hp _ h
    cases ha; cases h
    exact ⟨hp, fun e => by simp at e⟩
  | call f args dst =>
    intro k k' s s' t z u ha hs hp hu h
    cases ha
    obtain ⟨rfl, v, o⟩ := call_cases hd h
    refine ⟨?_, fun e => ?_⟩
    · unfold Points
      rcases v with v | ⟨d, w, rfl, v⟩ <;> rw [v]
      · exact hp
      · exact hp.set hs w
    · obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 (e.resolve_left nofun)
      obtain rfl := beq_iff_eq.1 e2
      obtain ⟨-, -, k2, k3, -⟩ := out_cases hd (o 3 h3)
      rw [k3 rfl, hu e1, holds, holds, k2]
  | exit =>
    intro k k' s s' t z u ha _ hp hu h
    cases h
    cases k
    · cases ha
    · exact ⟨hp, fun _ => hu rfl⟩

/-- The arguments are io, then address and length of pub and of sec. -/
theorem ends_run (hd : ∀ k, E.durable k = true) (h1 : E.P 1 = some (.out 1)) (h3 : E.P 3 = some (.out 3)) {q : Fn} (h : ends q = true)
    {io d : Nat} {vs : List Nat} {s s' : Ir.St} (hv : s.var = Ir.bind q.ps (io :: A :: N :: B :: M :: vs)) {t : Events} {z : Bool}
    (e : run E (d + 1) q fp s = some (t, z, s')) (u : Store) : final u t = holds A N B M s' := by
  unfold ends at h
  split at h
  case h_2 => cases h
  rename_i z' a n b m l hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨⟨⟨x1, x2, x3, x4⟩, ⟨x5, x6, x7⟩, ⟨x8, x9⟩, x10, -⟩, hs⟩, ha⟩ := h
  refine (after_run hd h1 h3 q.body u ha hs ?_ nofun e).2 (.inr rfl)
  have f : ∀ {x y : Nat}, x ≠ y → (y == x) = false := fun h => beq_eq_false_iff_ne.2 (Ne.symm h)
  simp only [Points, hv, hq, Ir.bind, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.getD_some, f x1, f x2, f x3, f x4, f x5,
    f x6, f x7, f x8, f x9, f x10, and_self]

end Small
