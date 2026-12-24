import NistP.Small.X86.InvertPass
import NistP.Small.X86.InvertCerts
import NistP.Small.Plan
import NistP.Arith.Sound
import NistP.Arith.SlpEquivSound
import NistP.Spec.P384
import NistP.Spec.P521
/-! # From the parts to INVERT in machine_x86_64.S -/
namespace NistP.Small.X86.Invert
variable [Routines]
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word NistP.Inversion NistP.Small.Inv NistP.Arith
set_option exponentiation.threshold 700
set_option maxRecDepth 8000
variable {t : Table}

theorem cert_ (ok : tableOk t) {i : ℕ} {f s c e} (h : t[i]? = some (some f)) (k : Arith.check s [] f c e = true) : ∃ P, s.Holds ((meaning t).fn i) P :=
  ⟨_, (funext (at_ ok h) : (meaning t).fn i = _) ▸ Arith.check_sound _ s [] f c e nofun k⟩

theorem halves_ (ok : tableOk t) {i : ℕ} {f} (h : t[i]? = some (some f)) (k : halvesOk f) : Halves ((meaning t).fn i) := by
  obtain ⟨g, e, c⟩ := (Option.any_eq_true _ _).1 k
  have v (x) : (meaning t).fn i x = f.eval (meaning t) ((cutTwo 36).map (·.val x)) := by
    rw [at_ ok h, ← sameFn_sound (Inlines.nil _) c, normAt_sound (Inlines.nil _) e]
  intro a b a' b' x ha hb
  have ha : a.toNat % 2 ^ 32 = a'.toNat % 2 ^ 32 := congrArg BitVec.toNat ha
  have hb : b.toNat % 2 ^ 32 = b'.toNat % 2 ^ 32 := congrArg BitVec.toNat hb
  rw [v, v]
  simp only [cutTwo, List.map_cons, List.map_map, Function.comp_def, Word.Arg.val, catEval_whole]
  simp only [catEval, catNat, Atom.eval, List.getD_cons_zero, List.getD_cons_succ, Nat.shiftRight_zero, ha, hb]

theorem parts (ok : tableOk t) {top n md la rd : ℕ} {ex mo fi re : Fn}
    (h : t.take 9 = [inv521.first, inv521.step, inv521.last, inv521.sign, ex, inv521.enter, inv521.leave, inv521.high, inv521.test].map some ∧
      (t.drop 15).take 4 = [orFn top, repeatFn 1 3 27, groupFn, testFn].map some ∧ t[md]? = some (some mo) ∧ t[la]? = some (some fi) ∧ t[rd]? = some (some re) ∧
      mo.outs.length = 20 ∧ fi.outs.length = 20 ∧ re.outs.length = 9 ∧ ex.outs.length = 19) (hh : halvesOk ex ∧ halvesOk mo ∧ halvesOk fi)
    {c e c0 e0 c1 e1 c2 e2 c3 e3 c4 e4 c5 e5} (k : Arith.check (exactSpec top) [] ex c e = true) (k0 : Arith.check (enterSpec top n) [] inv521.enter c0 e0 = true) (k1 : Arith.check (modSpec top n 0 tight loose) [] mo c1 e1 = true)
    (k2 : Arith.check (modSpec top n 0 loose tight) [] mo c2 e2 = true) (k3 : Arith.check (zeroSpec top) [] mo c3 e3 = true)
    (k4 : Arith.check (modSpec top n (2 ^ 29) tight loose) [] fi c4 e4 = true) (k5 : Arith.check (zeroSpec top) [] fi c5 e5 = true)
    {m : List W} (em : m.length = 9 ∧ number m = n) (red : ∀ y, y.length = 9 → re.eval (meaning t) y = List.zipWith (Op.eval .mux (borrows y m 0)) y (subs y m 0)) :
    Parts top n (meaning t) md la rd := by
  obtain ⟨a, b, hm, hl, hr, l1, l2, l3, l4⟩ := h
  have A (i : ℕ) (hi : i < 9) : t[i]? = _ := (List.getElem?_take_of_lt hi).symm.trans (congrArg (·[i]?) a)
  have B (i : ℕ) (hi : i < 4) : t[15 + i]? = _ := List.getElem?_drop.symm.trans ((List.getElem?_take_of_lt hi).symm.trans (congrArg (·[i]?) b))
  exact {
    first := at_ ok (A 0 (by omega)), last := at_ ok (A 2 (by omega)), group := at_ ok (B 2 (by omega)), or := at_ ok (B 0 (by omega))
    steps := fun r => by
      rw [at_ ok (B 1 (by omega))]
      exact repeat_keeps (f := 1) (w := 3) (t := 27) (fun i x => x = let z := Nat.repeat tenStep i r; [z.a, z.g, z.c]) (fun _ _ e => e ▸ rfl)
        (fun i x _ e => by rw [e, at_ ok (A 1 (by omega))]; exact step_eval ..) rfl
    sign := fun f => (at_ ok (A 3 (by omega)) _).trans (sign_eval f)
    exact := ⟨cert_ ok (A 4 (by omega)) k, halves_ ok (A 4 (by omega)) hh.1, fun y => l4 ▸ len_ ok (A 4 (by omega)) y⟩
    mod := ⟨cert_ ok hm k1, cert_ ok hm k2, cert_ ok hm k3, halves_ ok hm hh.2.1, fun y => l1 ▸ len_ ok hm y⟩
    fin := ⟨cert_ ok hl k4, cert_ ok hl k5, halves_ ok hl hh.2.2, fun y => l2 ▸ len_ ok hl y⟩
    enter := ⟨cert_ ok (A 5 (by omega)) k0, len_ ok (A 5 (by omega))⟩
    leave := ⟨cert_ ok (A 6 (by omega)) leave_ok, len_ ok (A 6 (by omega))⟩
    reduce := fun y => ⟨l3 ▸ len_ ok hr y, fun l lt => by rw [at_ ok hr, ← em.2]; exact reduce_of em.1 red y l (em.2 ▸ lt)⟩ }

theorem test_state (ok : tableOk t) (h8 : t[8]? = some (some inv521.test)) (h18 : t[18]? = some (some testFn)) (y) (h : ((meaning t).fn 18 y).getD 0 0 = 0) : y.getD 79 0 = 0 := by
  rw [at_ ok h18] at h
  obtain ⟨a, b, -⟩ := testFn.nodes_sat (meaning t) y (by decide)
  have a := a 0 (by decide)
  rw [at_ ok h8] at a
  rw [← testFn.nodes_in (meaning t) y 79 (by decide)]
  change testFn.nodes (meaning t).fn y 81 = 0 at h
  change testFn.nodes (meaning t).fn y 81 = W.ofBool (testFn.nodes (meaning t).fn y 80 = 0) at b
  change testFn.nodes (meaning t).fn y 80 = W.ofBool (testFn.nodes (meaning t).fn y 79 = 0) at a
  by_contra c
  rw [decide_eq_false c] at a
  rw [h, a] at b
  exact absurd b (by decide)

theorem through (ok : tableOk t) {md f g h : ℕ} (tf : t[f]? = some (some (passFn md))) (tg : t[g]? = some (some (lessFn f))) (th : t[h]? = some (some (moreFn g))) {y} (l : y.length = 80) :
    (passFn md).eval (meaning t) (y.take 79 ++ [1]) = (meaning t).fn h y := by
  have a (y) : (moreFn g).eval (meaning t) y = (List.range 80).map (((meaning t).fn g ((List.range 79).map (y.getD · 0))).getD · 0) := by kernel_rfl
  have b (v : ℕ → W) : (lessFn f).eval (meaning t) ((List.range 79).map v) = (List.range 80).map (((meaning t).fn f ((List.range 79).map v ++ [1])).getD · 0) := by kernel_rfl
  rw [at_ ok th, a, Cert.Inv.range_map_getD (n := 80) (len_ ok tg _), at_ ok tg, b, Cert.Inv.range_map_getD (n := 80) (len_ ok tf _), at_ ok tf]
  exact congrArg _ (congrArg (· ++ [1]) (List.ext_getElem (by simp [l]) fun i h _ => by simp at h; simp [show i < y.length by omega]))

theorem At.mark {n m c X i y} (h : At n m c X i y) : At n m c X i (y.take 79 ++ [1]) := by
  obtain ⟨f, g, d, e, A, B, D, E, T, u, q, a, b, w, rfl, l, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k⟩ := h
  refine ⟨f, g, d, e, A, B, D, E, T, u, q, a, b, 1, ?_, l, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, fun j e => ⟨(k j e).1, nofun⟩⟩
  rw [List.take_append, List.take_of_length_le (by simp [l.1.len, l.2.1.len, l.2.2.1.len, l.2.2.2.1.len])]
  simp [l.1.len, l.2.1.len, l.2.2.1.len, l.2.2.2.1.len]

theorem ready {C : Curve} {R : C.S} {X : Format C.p} {env p consts w N s bits n} (hl : Loaded env p) (ok : tableOk t)
    (Hp : Parts n C.p (meaning t) 9 13 11) (Hn : Parts n C.n (meaning t) 10 14 12) (op : numbersOk n C.p 1 N bits) (oq : numbersOk n C.n s N bits) (hs : (s : C.S) = R / 2)
    (ht : t.drop 19 = [passFn 9, lessFn 19, passFn 10, lessFn 21,
      startFn C.p 1, moreFn 20, repeatFn 24 80 N, tailFn 13 11, thenFn 24 26 80 80 9, thenFn 25 26 80 80 9, thenFn 23 28 9 80 9,
      startFn C.n s, moreFn 22, repeatFn 31 80 N, tailFn 14 12, thenFn 31 33 80 80 9, thenFn 32 33 80 80 9, thenFn 30 35 9 80 9].map some ∧
      t[7]? = some (some inv521.high) ∧ t[8]? = some (some inv521.test) ∧ t[18]? = some (some testFn))
    {c us} (hk : passesOk p t C.toParams us) (h : invertOk p t C.toParams N us ((consts, w), c)) : (Inverts.ready ((consts, w), c)).Ok X (ideal C R) env p := by
  obtain ⟨ht, h7, h8, h18⟩ := ht
  have T (i : ℕ) : t[19 + i]? = _ := List.getElem?_drop.symm.trans (congrArg (·[i]?) ht)
  have hu : ∀ u ∈ passUses us, u.Valid env p (meaning t) := by
    simp only [passesOk, List.all_cons, Bool.and_eq_true] at hk
    rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
    exacts [along_use hl ok (T 1) hk.1, along_use hl ok (T 3) hk.2.1]
  simp only [invertOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨em, eN⟩, hc⟩ := h
  have one {m md la rd sc b f g} (tf : t[f]? = some (some (passFn md))) (tg : t[g]? = some (some (lessFn f))) (H : Parts n m (meaning t) md la rd) (o : numbersOk n m sc N bits) [_root_.Fact m.Prime]
      (t0 : t[b]? = some (some (startFn m sc))) (t1 : t[b + 1]? = some (some (moreFn g))) (t2 : t[b + 2]? = some (some (repeatFn (b + 1) 80 N)))
      (t3 : t[b + 3]? = some (some (tailFn la rd))) (t4 : t[b + 4]? = some (some (thenFn (b + 1) (b + 3) 80 80 9))) (t5 : t[b + 5]? = some (some (thenFn (b + 2) (b + 3) 80 80 9)))
      (t6 : t[b + 6]? = some (some (thenFn b (b + 5) 9 80 9))) {j}
      (hj : j.nArg = 10) (k : (if (decode w).n / 16 = 0 then whole p t (b + 6) j c (passUses us) else early p t (ids b) (N - 1) j none c (passUses us)) = true) :
      ∃ G : List W → List W, Valid env p c (fun x => G (words x (List.range 9))) (fun _ => True) ∧ (∀ a, (G a).length = 9) ∧
        ∀ a, a.length = 9 → number a < m → number (G a) = ((sc : ZMod m) / number a).val := by
    have l0 (y) : ((meaning t).fn b y).length = 80 := (len_ ok t0 y).trans (by simp [startFn, nodes, o.2.1.1, o.2.2.1.1])
    have l1 (y) : ((meaning t).fn (b + 1) y).length = 80 := len_ ok t1 y
    have l3 (y) : ((meaning t).fn (b + 3) y).length = 9 := len_ ok t3 y
    have pass {a : List W} (lt : number a < m) (i y) (hi : i < N) (r : At n m (2 * (64 * sc % m)) (number a) i y) : At n m (2 * (64 * sc % m)) (number a) (i + 1) ((meaning t).fn (b + 1) y) :=
      through ok tf tg t1 r.length ▸ H.pass o.1.1 o.1.2.1 (by omega) (by omega) (by have := o.1.2.2.1; omega) r.mark
    have n1 := o.1.2.2.2.2.2
    split at k
    · refine ⟨_, whole_sound hl ok k (by omega) (len_ ok t6) hu, len_ ok t6, fun a l lt => ?_⟩
      have z := repeat_keeps (F := meaning t) (f := b + 1) (t := N) (At n m (2 * (64 * sc % m)) (number a)) (fun _ _ => At.length) (pass lt) (at_ ok t0 a ▸ H.first' o l lt)
      rw [← at_ ok t2] at z
      rw [at_ ok t6, then_eval (b := 9) l (l0 _) (len_ ok t5), at_ ok t5, then_eval (l0 _) z.length l3, at_ ok t3]
      exact H.finish o lt (j := N - 1) (by omega) (by rwa [Nat.sub_add_cancel n1]) (.inl rfl)
    · have l4 (e : Bool) (y) : ((meaning t).fn (if e then b + 3 else b + 4) y).length = 9 := by cases e; exacts [len_ ok t4 y, l3 y]
      obtain ⟨G, v, g⟩ := early_sound hl ok k l1 l0 (len_ ok h7) l4 hu
      refine ⟨G, v, fun a => ?_, fun a l lt => ?_⟩ <;> obtain ⟨x, mem, go, e⟩ := g a <;> rw [e]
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
  have fin {m} (e : m = (if (decode w).b = 0 then C.p else C.n)) {G : List W → List W} (v : Valid env p c (fun x => G (words x (List.range 9))) fun _ => True) (l : ∀ a, (G a).length = 9)
      (g : ∀ a, a.length = 9 → number a < m → number (G a) = if m = C.n then (R / 2 / (number a : C.S)).val else ((number a : C.F)⁻¹).val) :
      (Inverts.ready ((consts, w), c)).Ok X (ideal C R) env p := by
    refine ⟨fun x => G (words x (List.range 9)), by simpa only [Inverts.ready, words_take (show 9 ≤ 10 by decide)] using v, fun x L hL => ?_⟩
    simp only [Inverts.ready, List.mem_singleton, em, ← e] at hL
    subst hL
    exact inverse_lane (f := fun x => G (words x (List.range 9))) (fun _ => l _) (fun x => congrArg G (words_range fun i hi => List.mem_range.1 hi).symm) (fun a la lt => by
      show number (G (words a (List.range 9))) = _
      rw [show words a (List.range 9) = a from Cert.Inv.range_map_getD la]; exact g a la lt) x
  simp only [eN] at hc
  by_cases b : (decode w).b = 0 <;> simp only [b, if_true, if_false] at hc
  · haveI : _root_.Fact C.p.Prime := ⟨C.p_prime⟩
    obtain ⟨G, v, l, g⟩ := one (T 0) (T 1) Hp op (b := 23) (T 4) (T 5) (T 6) (T 7) (T 8) (T 9) (T 10) rfl hc
    refine fin (if_pos b).symm v l fun a la lt => ?_
    rw [if_neg C.n_lt_p.ne', g a la lt]; simp
  · haveI : _root_.Fact C.n.Prime := ⟨C.n_prime⟩
    obtain ⟨G, v, l, g⟩ := one (T 2) (T 3) Hn oq (b := 30) (T 11) (T 12) (T 13) (T 14) (T 15) (T 16) (T 17) rfl hc
    refine fin (if_neg b).symm v l fun a la lt => ?_
    rw [if_pos rfl, g a la lt, ← hs]

end NistP.Small.X86.Invert
