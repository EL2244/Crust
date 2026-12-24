import NistP.Small.A64.Lanes
import NistP.Small.Early
import NistP.Small.Plan
/-! # INVERT on public data, with the exit at g = 0 -/
namespace NistP.Small.A64
variable [Routines]
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word NistP.Small.Inv NistP.SmallBase.Trace
set_option exponentiation.threshold 700
variable {F : Calls}

theorem test_eq {y : List W} (l : y.length = 43) (h : (Lag.testFn.eval F y).getD 0 0 = 0) : Lag.val y 1 = 0 := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) Lag.testFn y rfl l
  rw [r] at h
  simp only [Lag.testFn, o, List.range, List.range.loop, Sat, Stmt.Sat, Stmt.width, evN, evC, cat_cons, catEval_nil, eqz_eq, ltu_eq, plain_ops, Nat.reduceAdd, Nat.reduceMul, List.map, List.cons_append,
    List.nil_append, List.getD_cons_zero, and_true] at s h e
  subst e
  have z : σ 59 >>> 32 = 0 := by
    casesm* _ ∧ _
    rename_i a b c
    have e : σ 60 = σ 59 >>> 32 := by rw [a]; word_bits
    rw [← e]; by_contra n
    rw [b, if_neg n] at c; rw [c] at h; exact absurd h (by decide)
  have all : ∀ i < 18, σ (2 * i) >>> 32 = 0 := by
    simp only [s, BitVec.ushiftRight_or_distrib, BitVec.ofNat_eq_ofNat, BitVec.or_eq_zero_iff] at z
    intro i hi; interval_cases i <;> simp [z]
  rw [Lag.val, Cert.Inv.num_congr (v' := fun _ => 0) (s' := 0) fun i hi => ?_]
  · rfl
  · rw [Lag.limb, Nat.zero_add, seg_getD (by omega), Nat.zero_add]; exact (congrArg (W.sval · 32) (all i hi)).trans rfl

theorem over_eq {a b : ℕ} (y : List W) (l : y.length = 43) (la : (F.fn a y).length = 43) (lb : ∀ y, (F.fn b y).length = 9) :
    Fn.eval F ⟨43, [.app a (nodes 0 43) 43, .app b (nodes 43 43) 9], nodes 86 9⟩ y = F.fn b (F.fn a y) := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) ⟨43, [.app a (nodes 0 43) 43, .app b (nodes 43 43) 9], nodes 86 9⟩ y rfl l
  simp only [Sat, Stmt.Sat, Stmt.width, nodes_eval] at s e r
  rw [← e] at s
  rw [r, seg_of s.1 la, seg_of s.2.1 (lb _)]

theorem ended {hv n m c op sp nx cl up st sg la lv rd scale N : ℕ} {q : Ids} (H : Lag.Pieces n m c F op sp nx cl up st sg la lv rd) (ok : Lag.numbersOk n m c scale N) [_root_.Fact m.Prime]
    (flip : q.flip = true) (V : Lag.Veiled F hv op sp nx cl up st sg la lv rd q.start q.pass q.tail)
    (h4 : ∀ x, F.fn q.over x = Fn.eval F ⟨43, [.app q.pass (nodes 0 43) 43, .app q.tail (nodes 43 43) 9], nodes 86 9⟩ x) (h5 : ∀ x, F.fn q.test x = Lag.testFn.eval F x)
    {a : List W} (l : a.length = 9) (hx : number a < m) {x} (mem : x ∈ paths (N - 1)) (go : Goes q F [] (F.fn q.start a) x.1 x.2) :
    number (F.fn (if x.2 then q.tail else q.over) ((F.fn q.pass)^[x.1] (F.fn q.start a))) = ((scale : ZMod m) / number a).val := by
  obtain ⟨first, step⟩ := H.all ok V l hx
  obtain ⟨hn, odd, -, hc, n1, hN⟩ := ok
  have all : ∀ i ≤ N, Lag.Before n m c (number a) i ((F.fn q.pass)^[i] (F.fn q.start a)) := fun i => by
    induction i with
    | zero => exact fun _ => first
    | succ i ih => exact fun hi => by rw [Function.iterate_succ_apply']; exact step _ _ hi (ih (by omega))
  simp only [paths, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at mem
  rcases mem with ⟨j, hj, rfl⟩ | rfl
  · have b := all (j + 1) (by omega)
    have e := (go j (by simp)).2 ⟨rfl, rfl⟩
    simp only [Ids.exits, flip, if_true, Ids.cond, List.append_nil, h5] at e
    simp only [if_true, V.tail]
    refine H.finish hn odd hc hN hx (by omega) b (.inr ?_)
    have z := test_eq b.length e
    obtain ⟨x, t, T, e', lx, -, -, -, last⟩ := b
    rw [← (last j rfl).2.2.2.1, ← z, e', List.append_assoc]
    exact Cert.Inv.num_congr fun i hi => by rw [Lag.limb, Lag.limb, List.getD_append _ _ _ _ (by omega)]
  · have b := all (N - 1 + 1) (by omega)
    rw [Function.iterate_succ_apply'] at b
    simp only [Bool.false_eq_true, if_false]
    rw [h4, over_eq _ (all _ (by omega)).length b.length V.length, V.tail]
    exact H.finish hn odd hc hN hx (by omega) b (.inl (by omega))

theorem gives_meaning {t : List Fn} (ok : tableOk (t.map some)) : Gives (meaning (t.map some)) t := fun i f e x => ((meaning_ok ok).1 i f (by simp [e]) x).1

/-- From what early_sound gives to a unit. -/
theorem ready_of {C : Curve} {R : C.S} {X : Format C.p} {env p c m} {G : List W → List W} (v : Valid env p c (fun x => G (words x (List.range 9))) fun _ => True) (l : ∀ a, (G a).length = 9)
    (g : ∀ a, a.length = 9 → number a < m → number (G a) = if m = C.n then (R / 2 / (number a : C.S)).val else ((number a : C.F)⁻¹).val) :
    Ready.Ok X (ideal C R) env p ⟨c, 10, 9, one "inverse" [.const m, .data 0 (List.range 9)] 9⟩ := by
  refine ⟨fun x => G (words x (List.range 9)), by simpa only [words_take (show 9 ≤ 10 by decide)] using v, fun x L hL => ?_⟩
  cases List.mem_singleton.1 hL
  exact inverse_lane (f := fun x => G (words x (List.range 9))) (fun _ => l _) (fun x => congrArg G (words_range fun i hi => List.mem_range.1 hi).symm) (fun a la lt => by
    show number (G (words a (List.range 9))) = _
    rw [show words a (List.range 9) = a from Cert.Inv.range_map_getD la]; exact g a la lt) x

end NistP.Small.A64
