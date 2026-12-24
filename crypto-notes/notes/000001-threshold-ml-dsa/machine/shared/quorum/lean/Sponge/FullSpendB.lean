import Sponge.FullSpendA
/-! The hash function of ML-KEM on oracles. -/
namespace Threshold.Sponge.Full
open Skel Lang Processor KCode.Ora
variable {O : Oracle} {s : Lang.St}

def Three (s : Lang.St) : Prop := ∀ k < 3, Bnd (s.arr k) 256
theorem Three.put (h : Three s) {o n : Nat} {y : Vec} (hy : Bnd y 256) : Three (s.write ⟨0, o, n⟩ y) := fun k hk => by
  rw [St.write, arr_change]
  split
  · exact Bnd.splice (h 0 (by decide)) hy
  · exact h k hk
theorem Three.write (h : Three s) {o n : Nat} {y : Bytes} (hy : IsBytes y) : Three (s.write ⟨0, o, n⟩ y.toArray) :=
  h.put (Bnd.toArray (by decide) hy)
theorem bytes_two (h : Three s) : IsBytes ((s.arr 1).toList ++ (s.arr 2).toList) := fun _ hx =>
  (List.mem_append.1 hx).elim (h 1 (by decide)).mem (h 2 (by decide)).mem
/-- A function of the games on a and b. -/
theorem two_pays (h : Three s) (d : Dom) (hd : d ≠ .cshake) (hs : d = .shake128 → (s.arr 1).size + (s.arr 2).size < 168) :
    Pays O (kc (rate d) ((s.arr 1).size + (s.arr 2).size) (s.arr 0).size)
      (exec askP emitP (.xof d ⟨0, .lit 0, .len 0⟩ [⟨1, .lit 0, .len 1⟩, ⟨2, .lit 0, .len 2⟩]) s)
      fun u => Three u ∧ ∀ k, (u.arr k).size = (s.arr k).size := by
  refine z_xof fun rs r e1 e2 => ?_
  match rs, e1 with
  | [r1, r2], e1 =>
    cases e1.1.whole; cases e1.2.1.whole; cases e2.whole
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, read_whole]
    have l : ((s.arr 1).toList ++ (s.arr 2).toList).length = (s.arr 1).size + (s.arr 2).size := by simp
    refine ⟨⟨bytes_two h, fun z => .inl (l ▸ hs z)⟩, fun x n m _ => ?_, ?_,
      fun y hy => ⟨h.write hy, fun k => size_arr_change _ _ _ _ fun _ => size_splice' ..⟩⟩
    · cases List.mem_singleton.1 m
      have := hs rfl
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    · refine .inr ?_
      rw [calls_plain fun z => l ▸ hs z, calls_eq, l, if_neg hd]; exact Nat.le_refl _
theorem three_pays (h : Three s) {t : Nat} (ht : t ≤ 1) (h3 : (s.arr 3).toList = List.replicate 168 0 ++ [t]) :
    Pays O (kc (if t = 0 then 136 else 72) ((s.arr 1).size + (s.arr 2).size) (s.arr 0).size)
      (exec askP emitP (.xof .shake128 ⟨0, .lit 0, .len 0⟩ [⟨3, .lit 0, .len 3⟩, ⟨1, .lit 0, .len 1⟩, ⟨2, .lit 0, .len 2⟩]) s) Three := by
  refine z_xof fun rs r e1 e2 => ?_
  match rs, e1 with
  | [r0, r1, r2], e1 =>
    cases e1.1.whole; cases e1.2.1.whole; cases e1.2.2.1.whole; cases e2.whole
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, read_whole, h3, List.append_assoc, List.singleton_append]
    have l : ((s.arr 1).toList ++ (s.arr 2).toList).length = (s.arr 1).size + (s.arr 2).size := by simp
    refine ⟨⟨fun x hx => ?_, fun _ => .inr ⟨t, ht, _, rfl⟩⟩, fun x n m k => ?_, ?_, fun y hy => h.write hy⟩
    · rcases List.mem_append.1 hx with k | k
      · rw [List.eq_of_mem_replicate k]; decide
      · rcases List.mem_cons.1 k with k | k
        · omega
        · exact bytes_two h x k
    · cases List.mem_singleton.1 m
      exact absurd rfl k
    · refine .inr ?_
      rw [calls_sha, l]
attribute [local irreducible] kc zeros
theorem set_last (t : Nat) : ∀ n, (List.replicate (n + 1) 0).set n t = List.replicate n 0 ++ [t]
  | 0 => rfl
  | n + 1 => congrArg (0 :: ·) (set_last t n)
theorem ask_body {t : Nat} (ht : t ≤ 1) (h : Three s) (h0 : s.var 0 = t) (h3 : s.arr 3 = zeros 169) (h4 : 3 < s.arrs.size) :
    Pays O (kc (if t = 0 then 136 else 72) ((s.arr 1).size + (s.arr 2).size) (s.arr 0).size) (exec askP emitP kem_ask.body s) Three := by
  have a : ∀ k, k < 3 → (s.change 3 (wr · 168 t)).arr k = s.arr k := fun k hk => by rw [arr_change, if_neg (by omega)]
  refine (pay5 O).opt.bind0 (P := fun u => u = s.change 3 (wr · 168 t)) ((pay5 O).opt.bind0 (z_shown _ _) fun j ej =>
    (pay5 O).opt.bind0 (z_value _ _) fun v ev => (pay5 O).opt.bind0 (z_check _) fun _ _ => (pay5 O).opt.pure ?_) fun u hu => ?_
  · rw [← Option.some.inj ej, ← Option.some.inj ev, h0]
  · subst hu
    rw [← a 0 (by decide), ← a 1 (by decide), ← a 2 (by decide)]
    refine three_pays (fun k hk => by rw [a k hk]; exact h k hk) ht ?_
    rw [arr_change, if_pos ⟨rfl, h4⟩, h3, wr, Array.toList_setIfInBounds, toList_zeros]
    exact set_last t 168
theorem ask_frame {t : Nat} (ht : t ≤ 1) {o a b : Vec} (ho : Bnd o 256) (ha : Bnd a 256) (hb : Bnd b 256) :
    Pays O (kc (if t = 0 then 136 else 72) (a.size + b.size) o.size) (exec askP emitP kem_ask.body (kem_ask.head.frame [t] [o, a, b])) Three :=
  have h0 : (kem_ask.head.frame [t] [o, a, b]).var 0 = t := rfl
  have h3 : (kem_ask.head.frame [t] [o, a, b]).arr 3 = zeros 169 := rfl
  have h4 : 3 < (kem_ask.head.frame [t] [o, a, b]).arrs.size := Nat.le_refl 4
  have h : Three (kem_ask.head.frame [t] [o, a, b]) := fun k hk => match k, hk with | 0, _ => ho | 1, _ => ha | 2, _ => hb
  ask_body ht h h0 h3 h4
theorem ask_pays {t : Nat} (ht : t ≤ 1) (h : Three s) :
    Pays O (kc 136 ((s.arr 1).size + (s.arr 2).size) (s.arr 0).size +
      kc (if t = 0 then 136 else 72) ((s.arr 1).size + (s.arr 2).size) (s.arr 0).size) (exec askP emitP (.seq
      (.xof .shake256 ⟨0, .lit 0, .len 0⟩ [⟨1, .lit 0, .len 1⟩, ⟨2, .lit 0, .len 2⟩]) (.call kem_ask.head kem_ask.body kem_ask.res none [.lit t]
        [⟨0, .lit 0, .len 0⟩, ⟨1, .lit 0, .len 1⟩, ⟨2, .lit 0, .len 2⟩])) s) Three := by
  refine (pay5 O).opt.bind (two_pays h .shake256 nofun nofun) fun u hu => ?_
  rw [← hu.2 0, ← hu.2 1, ← hu.2 2]
  refine (pay5 O).opt.bind0 (z_values u _) fun vs ev => (pay5 O).opt.bind0 (z_regions u _) fun rs er => ?_
  match vs, rs, ev, er with
  | [_], [r0, r1, r2], ev, er =>
  cases ev; cases er.1.whole; cases er.2.1.whole; cases er.2.2.1.whole
  simp only [List.map_cons, List.map_nil, read_whole]
  exact (pay5 O).opt.bind0 (z_check _) fun _ _ => (pay5 O).opt.mono ((pay5 O).opt.bind (b := 0)
    (ask_frame ht (hu.1 0 (by decide)) (hu.1 1 (by decide)) (hu.1 2 (by decide)))
    fun w hw => (pay5 O).opt.bind0 (z_value _ _) fun _ _ => (pay5 O).opt.pure (P := Three) (hu.1.put (hw 0 (by decide))))
    (Nat.le_of_eq (Nat.add_zero _)) fun _ k => k
/-- SHA3 costs a call of SHAKE256 more. -/
def kd (r d l n : Nat) : Nat := (if d = 6 then kc 136 l n else 0) + kc r l n
theorem kd_mono (r d : Nat) {l l' n n' : Nat} (h : l ≤ l') (h' : n ≤ n') : kd r d l n ≤ kd r d l' n' :=
  Nat.add_le_add (by split; exact kc_mono _ h h'; exact Nat.le_refl _) (kc_mono _ h h')
theorem sha_state {r d : Nat} (h : Three s) (h0 : s.var 0 = r) (h1 : s.var 1 = d) :
    Pays O (kd r d ((s.arr 1).size + (s.arr 2).size) (s.arr 0).size) (exec askP emitP
      (match kem_sha.body with | .seq _ b => b | c => c) s) Three := by
  refine (pay5 O).opt.bind0 (z_shown _ _) fun v e => ?_
  simp only [Expr.eval, Op.eval, h0, h1, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at e
  split
  case isFalse hv =>
    have k : r = 168 ∧ (s.arr 1).size + (s.arr 2).size < 168 := by
      subst e
      unfold bit at hv
      repeat' split at hv
      all_goals first | exact absurd (by decide) hv | (simp only [W.lim, W.bits] at *; omega)
    rw [k.1]
    exact (pay5 O).opt.mono (two_pays h .shake128 nofun fun _ => k.2) (Nat.le_add_left ..) fun _ k => k.1
  clear e
  refine (pay5 O).opt.bind0 (z_shown _ _) fun v e => ?_
  simp only [Expr.eval, Op.eval, h0, h1, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at e
  split
  case isFalse hv =>
    have k : r = 136 := by
      subst e
      unfold bit at hv
      repeat' split at hv
      all_goals first | exact absurd (by decide) hv | assumption
    rw [k]
    exact (pay5 O).opt.mono (two_pays h .shake256 nofun nofun) (Nat.le_add_left ..) fun _ k => k.1
  clear e
  refine (pay5 O).opt.bind0 (z_shown _ _) fun v e => ?_
  simp only [Expr.eval, Op.eval, h0, h1, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at e
  split
  case isFalse hv =>
    have k : r = 136 ∧ d = 6 := by
      subst e
      unfold bit at hv
      repeat' split at hv
      all_goals first | exact absurd (by decide) hv | exact ⟨‹_›, ‹_›⟩
    rw [k.1, k.2]
    exact ask_pays (t := 0) (by decide) h
  clear e
  refine (pay5 O).opt.bind0 (z_shown _ _) fun v e => ?_
  simp only [Expr.eval, Op.eval, h0, h1, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at e
  split
  case isFalse hv =>
    have k : r = 72 ∧ d = 6 := by
      subst e
      unfold bit at hv
      repeat' split at hv
      all_goals first | exact absurd (by decide) hv | exact ⟨‹_›, ‹_›⟩
    rw [k.1, k.2]
    exact ask_pays (t := 1) (by decide) h
  exact (pay5 O).opt.mono ((pay5 O).opt.bind0 (z_value _ _) fun _ _ => (pay5 O).opt.pure (P := Three) h) (Nat.zero_le _) fun _ k => k
theorem sha_pays (r d : Nat) {o a b : Vec} (ho : Bnd o 256) (ha : Bnd a 256) (hb : Bnd b 256) :
    Pays O (kd r d (a.size + b.size) o.size) (exec askP emitP kem_sha.body (kem_sha.head.frame [r, d] [o, a, b])) Three :=
  (pay5 O).opt.bind0 (P := (· = (kem_sha.head.frame [r, d] [o, a, b]).set 2 0))
    ((pay5 O).opt.bind0 (z_value _ _) fun _ e => (pay5 O).opt.pure (by cases e; rfl)) fun _ e => e ▸
      sha_state (s := (kem_sha.head.frame [r, d] [o, a, b]).set 2 0) (fun k hk => match k, hk with | 0, _ => ho | 1, _ => ha | 2, _ => hb)
        rfl rfl
end Threshold.Sponge.Full
