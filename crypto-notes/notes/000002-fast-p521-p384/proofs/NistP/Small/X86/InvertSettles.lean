import NistP.Small.Settle
import NistP.Small.Check.Settle
import NistP.Small.X86.Invert
import NistP.Small.X86.Invert52
/-! # INVERT on public data, with all that it leaves in the memory -/
namespace NistP.Small.X86
variable [Routines]
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word NistP.Inversion NistP.Small.Inv NistP.Arith
set_option exponentiation.threshold 700
set_option maxRecDepth 8000

theorem Settles.ready_ok {C : Curve} {R : C.S} {X : Format C.p} {env p} {s : Settles} {G H : List W → List W} {m} (e : modulus s.x.1 s.x.2 = m)
    (v : Valid env p s.c (fun x => H (x.take (10 + s.takes.length))) fun _ => True) (h : ∀ x, ∀ i < 9, (H x).getD i 0 = (G (words x (List.range 9))).getD i 0) (l : ∀ a, (G a).length = 9)
    (g : ∀ a, a.length = 9 → number a < m → number (G a) = if m = C.n then (R / 2 / (number a : C.S)).val else ((number a : C.F)⁻¹).val) : s.ready.Ok X (ideal C R) env p := by
  refine ⟨H, v, fun x L hL => ?_⟩
  simp only [Settles.ready, Inverts.ready, List.mem_singleton, e] at hL
  subst hL
  intro fx vs hv ds pre o ho
  have := inverse_lane (X := X) (f := fun x => G (words x (List.range 9))) (fun _ => l _) (fun x => congrArg G (words_range fun i hi => List.mem_range.1 hi).symm) (fun a la lt => by
    show number (G (words a (List.range 9))) = _
    rw [show words a (List.range 9) = a from Cert.Inv.range_map_getD la]; exact g a la lt) x fx vs hv pre o ho
  cases List.mem_singleton.1 ho
  exact Out.holds_move (y := (List.range s.ready.nOut).map ((H x).getD · 0)) (k := 0) (n := 9) (by decide) (fun j hj => by
    rw [Nat.zero_add, getD_range (show j < s.ready.nOut from Nat.lt_add_right _ hj), getD_range hj, h x j hj]) this

namespace Invert
variable {t : Table}

theorem settles {C : Curve} {R : C.S} {X : Format C.p} {env p N s bits n} (hl : Loaded env p) (ok : tableOk t)
    (Hp : Parts n C.p (meaning t) 9 13 11) (Hn : Parts n C.n (meaning t) 10 14 12) (op : numbersOk n C.p 1 N bits) (oq : numbersOk n C.n s N bits) (hs : (s : C.S) = R / 2)
    (ht : t.drop 19 = [passFn 9, lessFn 19, passFn 10, lessFn 21,
      startFn C.p 1, moreFn 20, repeatFn 24 80 N, tailFn 13 11, thenFn 24 26 80 80 9, thenFn 25 26 80 80 9, thenFn 23 28 9 80 9,
      startFn C.n s, moreFn 22, repeatFn 31 80 N, tailFn 14 12, thenFn 31 33 80 80 9, thenFn 32 33 80 80 9, thenFn 30 35 9 80 9].map some ∧
      t[7]? = some (some inv521.high) ∧ t[8]? = some (some inv521.test) ∧ t[18]? = some (some testFn))
    {x : Settles} (h : x.ok p t C.toParams (N - 1) none) : x.ready.Ok X (ideal C R) env p := by
  obtain ⟨ht, h7, h8, h18⟩ := ht
  have T (i : ℕ) : t[19 + i]? = _ := List.getElem?_drop.symm.trans (congrArg (·[i]?) ht)
  simp only [Settles.ok, Settles.how, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨em, eN⟩, -⟩, hk⟩, hc⟩ := h
  have one {m md la rd sc b f g} (tf : t[f]? = some (some (passFn md))) (tg : t[g]? = some (some (lessFn f))) (H : Parts n m (meaning t) md la rd) (o : numbersOk n m sc N bits) [_root_.Fact m.Prime]
      (t0 : t[b]? = some (some (startFn m sc))) (t1 : t[b + 1]? = some (some (moreFn g)))
      (t3 : t[b + 3]? = some (some (tailFn la rd))) (t4 : t[b + 4]? = some (some (thenFn (b + 1) (b + 3) 80 80 9)))
      {j} (hj : j.nArg = 10 + x.takes.length) (k : settled p t (ids b) (N - 1) j x.pass x.c) :
      ∃ G H : List W → List W, Valid env p x.c (fun y => H (y.take (10 + x.takes.length))) (fun _ => True) ∧ (∀ y, ∀ i < 9, (H y).getD i 0 = (G (words y (List.range 9))).getD i 0) ∧ (∀ a, (G a).length = 9) ∧
        ∀ a, a.length = 9 → number a < m → number (G a) = ((sc : ZMod m) / number a).val := by
    have l0 (y) : ((meaning t).fn b y).length = 80 := (len_ ok t0 y).trans (by simp [startFn, nodes, o.2.1.1, o.2.2.1.1])
    have l1 (y) : ((meaning t).fn (b + 1) y).length = 80 := len_ ok t1 y
    have l3 (y) : ((meaning t).fn (b + 3) y).length = 9 := len_ ok t3 y
    have pass {a : List W} (lt : number a < m) (i y) (hi : i < N) (r : At n m (2 * (64 * sc % m)) (number a) i y) : At n m (2 * (64 * sc % m)) (number a) (i + 1) ((meaning t).fn (b + 1) y) :=
      through ok tf tg t1 r.length ▸ H.pass o.1.1 o.1.2.1 (by omega) (by omega) (by have := o.1.2.2.1; omega) r.mark
    have n1 := o.1.2.2.2.2.2
    have l4 (e : Bool) (y) : ((meaning t).fn (if e then b + 3 else b + 4) y).length = 9 := by cases e; exacts [len_ ok t4 y, l3 y]
    obtain ⟨G, K, g, v, k⟩ := settled_sound hl ok hk k l1 l0 (len_ ok h7) l4 (by have := (List.getElem?_eq_some_iff.1 t4).1; have := (List.getElem?_eq_some_iff.1 h18).1; simp [ids]; omega)
    refine ⟨G, K, hj ▸ v, k, fun a => ?_, fun a l lt => ?_⟩ <;> obtain ⟨y, mem, go, e⟩ := g a <;> rw [e]
    · exact l4 _ _
    have all : ∀ i ≤ N, At n m (2 * (64 * sc % m)) (number a) i (((meaning t).fn (b + 1))^[i] ((meaning t).fn b a)) := fun i => by
      induction i with
      | zero => exact fun _ => at_ ok t0 a ▸ H.first' o l lt
      | succ i ih => exact fun hi => by rw [Function.iterate_succ_apply']; exact pass lt _ _ hi (ih (by omega))
    simp only [paths, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at mem
    rcases mem with ⟨i, hi, rfl⟩ | rfl
    · have z := test_state ok h8 h18 _ ((go i (by simp)).2 (by simp))
      have A := all (i + 1) (by omega)
      refine (congrArg number (at_ ok t3 _)).trans (H.finish o lt (by omega) A (.inr ?_))
      obtain ⟨f, g, d, e, _, _, _, _, _, _, _, _, _, _, ey, ⟨a1, a2, a3, a4, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, last⟩ := A
      refine (last i rfl).2 ?_
      rw [ey, List.getD_append _ _ _ _ (by simp [a1.len, a2.len, a3.len, a4.len]), List.getD_append_right _ _ _ _ (by simp [a1.len, a2.len, a3.len, a4.len])] at z
      simpa [a1.len, a2.len, a3.len, a4.len] using z
    · have A := all (N - 1) (by omega)
      refine (congrArg number ((at_ ok t4 _).trans ((then_eval A.length (l1 _) l3).trans (at_ ok t3 _)))).trans ?_
      exact H.finish o lt (j := N - 1) (by omega) (pass lt _ _ (by omega) A) (.inl rfl)
  rw [eN] at hc
  by_cases b : (decode x.x.2).b = 0 <;> simp only [b, if_true, if_false] at hc
  · haveI : _root_.Fact C.p.Prime := ⟨C.p_prime⟩
    obtain ⟨G, K, v, h, l, g⟩ := one (T 0) (T 1) Hp op (b := 23) (T 4) (T 5) (T 7) (T 8) rfl hc
    refine x.ready_ok (em.trans (if_pos b)) v h l fun a la lt => ?_
    rw [if_neg C.n_lt_p.ne', g a la lt]; simp
  · haveI : _root_.Fact C.n.Prime := ⟨C.n_prime⟩
    obtain ⟨G, K, v, h, l, g⟩ := one (T 2) (T 3) Hn oq (b := 30) (T 11) (T 12) (T 14) (T 15) rfl hc
    refine x.ready_ok (em.trans (if_neg b)) v h l fun a la lt => ?_
    rw [if_pos rfl, g a la lt, ← hs]

theorem settles384 {env p} {x : Settles} {X : Format P384.p} (hl : Loaded env p) (h : x.ok p table384 params384 34 none) : x.ready.Ok X (ideal P384 (2 ^ 384)) env p :=
  settles (C := P384) (N := 35) (s := 2 ^ 383) (bits := 384) hl table384_ok parts_p384 parts_n384 (by decide +kernel) (by decide +kernel) (by rw [eq_div_iff two_ne, Nat.cast_pow, Nat.cast_two, ← pow_succ]) (by decide +kernel) h

theorem settles521 {env p} {x : Settles} {X : Format P521.p} (hl : Loaded env p) (h : x.ok p table521 params521 45 none) : x.ready.Ok X (ideal P521 (2 ^ 576)) env p :=
  settles (C := P521) (N := 46) (s := 2 ^ 575) (bits := 521) hl table521_ok parts_p521 parts_n521 (by decide +kernel) (by decide +kernel) (by rw [eq_div_iff two_ne, Nat.cast_pow, Nat.cast_two, ← pow_succ]) (by decide +kernel) h

end Invert
namespace Inv52
open Invert (at_ len_ then_eval)

theorem settles {C : Curve} {R : C.S} {X : Format C.p} {env p narrow N s} {x : Settles} (hl : Loaded env p) (ok : tableOk (table narrow N C.p C.n s))
    (op : numbersOk C.p 1 N) (oq : numbersOk C.n s N) (hs : (s : C.S) = R / 2) (h : x.ok p (table narrow N C.p C.n s) C.toParams N (some narrow)) : x.ready.Ok X (ideal C R) env p := by
  have T (i : ℕ) (f) (h : (parts ++ partsOf narrow N 28 C.p 1 ++ partsOf narrow N 35 C.n s)[i]? = some f) : (table narrow N C.p C.n s)[i]? = some (some f) := by rw [table, List.getElem?_map, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]; rfl
  generalize table narrow N C.p C.n s = t at *
  have I : Fixed (meaning t) := fun i f h => at_ ok (T i f (by
    rw [List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]))
  simp only [Settles.ok, Settles.how, base, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨em, eN⟩, -⟩, hk⟩, hc⟩ := h
  have one {m sc b} (o : numbersOk m sc N) [_root_.Fact m.Prime] (P : ∀ (i : ℕ) f, (partsOf narrow N b m sc)[i]? = some f → t[b + i]? = some (some f)) {j}
      (hj : j.nArg = 10 + x.takes.length) (q : settled p t (ids b) N j x.pass x.c) :
      ∃ G H : List W → List W, Valid env p x.c (fun y => H (y.take (10 + x.takes.length))) (fun _ => True) ∧ (∀ y, ∀ i < 9, (H y).getD i 0 = (G (words y (List.range 9))).getD i 0) ∧ (∀ a, (G a).length = 9) ∧
        ∀ a, a.length = 9 → number a < m → number (G a) = ((sc : ZMod m) / number a).val := by
    have t1 := P 1 _ rfl; have t2 := P 2 _ rfl; have t4 := P 4 _ rfl
    have l1 (y) : ((meaning t).fn (b + 1) y).length = 71 := (len_ ok t1 y).trans (by kernel_rfl)
    have l2 (y) : ((meaning t).fn (b + 2) y).length = 71 := (len_ ok t2 y).trans (by cases narrow <;> rfl)
    have l4 (y) : ((meaning t).fn (b + 4) y).length = 9 := (len_ ok t4 y).trans (by kernel_rfl)
    have pass {a : List W} (lt : number a < m) (i y) (hi : i < N) (r : At (meaning t) m (64 * sc % m : ℕ) (number a) i y) :
        At (meaning t) m (64 * sc % m : ℕ) (number a) (i + 1) ((meaning t).fn (b + 2) y) :=
      at_ ok t2 y ▸ passIn_spec I o (by omega) (by omega) (by have := o.1.2.2.2.1; omega) r
    have n1 := o.1.2.2.2.2.1
    have fin {a : List W} (lt : number a < m) {j y} (hj : j + 1 ≤ N) (r : At (meaning t) m (64 * sc % m : ℕ) (number a) (j + 1) y) f :
        number ((meaning t).fn (b + 4) y) = ((sc : ZMod m) / number a).val := (congrArg number (at_ ok t4 y)).trans (tail_spec I o (at_ ok (P 0 _ rfl)) lt hj r f)
    obtain ⟨G, K, g, v, k⟩ := settled_sound hl ok hk q l2 l1 (I 26 _ rfl · ▸ rfl) (fun e y => by cases e <;> exact l4 y)
      (by have := (List.getElem?_eq_some_iff.1 t4).1; have := (List.getElem?_eq_some_iff.1 (T 26 _ rfl)).1; simp [ids]; omega)
    refine ⟨G, K, hj ▸ v, k, fun a => ?_, fun a l lt => ?_⟩ <;> obtain ⟨y, mem, go, e⟩ := g a <;> rw [e] <;> simp only [ids, ite_self]
    · exact l4 _
    have all : ∀ i ≤ N, At (meaning t) m (64 * sc % m : ℕ) (number a) i (((meaning t).fn (b + 2))^[i] ((meaning t).fn (b + 1) a)) := fun i => by
      induction i with
      | zero => exact fun _ => at_ ok t1 a ▸ start_spec I o l lt
      | succ i ih => exact fun hi => by rw [Function.iterate_succ_apply']; exact pass lt _ _ hi (ih (by omega))
    simp only [paths, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at mem
    rcases mem with ⟨i, hi, rfl⟩ | rfl
    · have A := all (i + 1) (by omega)
      refine fin lt (by omega) A (.inr ?_)
      obtain ⟨-, -, _, _, _, _, _, -, -, ⟨-, lb, -⟩, -, -, -, -, -, -, -, last⟩ := A
      have z := (go i (by simp)).2 (by simp)
      simp only [Ids.exits, Ids.cond, ids, I 26 _ rfl, I 20 _ rfl, Bool.false_eq_true, if_false, show ∀ x, Fn.eval (meaning t) ⟨9, [], []⟩ x = [] from fun _ => rfl, List.append_nil] at z
      exact (last i rfl).2 ▸ test_spec lb z
    · exact fin lt (j := N - 1) (by omega) (by rw [Nat.sub_add_cancel n1]; exact all _ le_rfl) (.inl rfl)
  rw [eN] at hc
  by_cases b : (decode x.x.2).b = 0 <;> simp only [b, if_true, if_false] at hc
  · haveI : _root_.Fact C.p.Prime := ⟨C.p_prime⟩
    obtain ⟨G, K, v, h, l, g⟩ := one op (b := 28) (fun i f h => T _ f (by
      rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.1 h).1; simp [parts, partsOf] at *; omega), List.getElem?_append_right (by simp [parts]), ← h]; simp [parts])) rfl hc
    refine x.ready_ok (em.trans (if_pos b)) v h l fun a la lt => ?_
    rw [if_neg C.n_lt_p.ne', g a la lt]; simp
  · haveI : _root_.Fact C.n.Prime := ⟨C.n_prime⟩
    obtain ⟨G, K, v, h, l, g⟩ := one oq (b := 35) (fun i f h => T _ f (by rw [List.getElem?_append_right (by simp [parts, partsOf]), ← h]; simp [parts, partsOf])) rfl hc
    refine x.ready_ok (em.trans (if_neg b)) v h l fun a la lt => ?_
    rw [if_pos rfl, g a la lt, ← hs]

theorem settles384 {env p narrow} {x : Settles} {X : Format P384.p} (hl : Loaded env p) (h : x.ok p (table384 narrow) params384 21 (some narrow)) : x.ready.Ok X (ideal P384 (2 ^ 384)) env p :=
  settles (C := P384) (s := 2 ^ 383) hl (by cases narrow <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [eq_div_iff two_ne, Nat.cast_pow, Nat.cast_two, ← pow_succ]) h

theorem settles521 {env p narrow} {x : Settles} {X : Format P521.p} (hl : Loaded env p) (h : x.ok p (table521 narrow) params521 28 (some narrow)) : x.ready.Ok X (ideal P521 (2 ^ 576)) env p :=
  settles (C := P521) (s := 2 ^ 575) hl (by cases narrow <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [eq_div_iff two_ne, Nat.cast_pow, Nat.cast_two, ← pow_succ]) h

end Inv52
end NistP.Small.X86
