import NistP.GoSmall.Asm.Sixes
import NistP.GoSmall.Asm.Served
import NistP.GoSmall.Asm.Elements
import NistP.GoSmall.Words.Sides
import Mathlib.Data.Nat.ModEq
import Isa.Kernel.Executor
import NistP.Kernel.Ours
import NistP.Kernel.Loops
/-! # The subroutines of words384 compute in the field -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Sym NistP.Word Isa.Word NistP.Arith Trace Words Sixes
set_option exponentiation.threshold 600
set_option maxRecDepth 10000
set_option Elab.async false

abbrev F384 := ZMod params384.p
def G0 : Calls := ⟨fun _ _ => [], fun _ _ => True⟩

theorem seven {l : List W} (h : l.length = 7) : ∃ a b c d e f g, l = [a, b, c, d, e, f, g] :=
  match l, h with | [_, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, rfl⟩

abbrev code.mul := sixes.mul
abbrev code.mulAdd := sixes.mulAdd
abbrev code.sqr := sixes.sqr
abbrev code.sub := sixes.sub
abbrev code.front := sixes.front
abbrev code.last := sixes.last

variable (F : Calls) {a b c : List W}
theorem mul_ok (ha : Words.Below 6 params384.p a) (hb : Words.Below 6 params384.p b) : Words.Below 6 params384.p (sixes.mul.eval F (a ++ b)) ∧ (val 64 (sixes.mul.eval F (a ++ b)) : F384) = val 64 a * val 64 b := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six ha.1; obtain ⟨_, _, _, _, _, _, rfl⟩ := six hb.1
  by_stage mul six F384
theorem mulAdd_ok (ha : Words.Below 6 params384.p a) (hb : Words.Below 6 params384.p b) (hc : Words.Below 6 params384.p c) :
    Words.Below 6 params384.p (sixes.mulAdd.eval F (a ++ (b ++ c))) ∧ (val 64 (sixes.mulAdd.eval F (a ++ (b ++ c))) : F384) = val 64 a * val 64 b + val 64 c := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six ha.1; obtain ⟨_, _, _, _, _, _, rfl⟩ := six hb.1; obtain ⟨_, _, _, _, _, _, rfl⟩ := six hc.1
  by_stage mulAdd six F384
theorem sqr_ok (ha : Words.Below 6 params384.p a) : Words.Below 6 params384.p (sixes.sqr.eval F a) ∧ (val 64 (sixes.sqr.eval F a) : F384) = val 64 a ^ 2 := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six ha.1
  by_stage sqr six F384
theorem sub_ok (ha : Words.Below 6 params384.p a) (hb : Words.Below 6 params384.p b) : Words.Below 6 params384.p (sixes.sub.eval F (a ++ b)) ∧ (val 64 (sixes.sub.eval F (a ++ b)) : F384) = val 64 a - val 64 b := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six ha.1; obtain ⟨_, _, _, _, _, _, rfl⟩ := six hb.1
  by_stage sub six F384
theorem front_ok (ha : Words.Below 6 params384.p a) (hb : Words.Below 6 params384.p b) : Words.Below 7 (2 * params384.p) (sixes.front.eval F (a ++ b)) ∧ (val 64 (sixes.front.eval F (a ++ b)) : F384) = val 64 a + val 64 b := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := six ha.1; obtain ⟨_, _, _, _, _, _, rfl⟩ := six hb.1
  by_stage front seven F384
theorem last_ok (s : Bool) (la : a.length = 6) (h : if s then 2 ^ 384 ≤ val 64 a + params384.p else val 64 a < params384.p) :
    Words.Below 6 params384.p (sixes.last.eval F (a ++ [if s then -1 else 0])) ∧ (val 64 (sixes.last.eval F (a ++ [if s then -1 else 0])) : F384) = val 64 a - 2 ^ 384 * s.toNat := by
  obtain ⟨a0, a1, a2, a3, a4, a5, rfl⟩ := six la
  have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt; have := a4.isLt; have := a5.isLt
  have : s.toNat ≤ 1 ∧ (s.toNat = 1 → 2 ^ 384 ≤ val 64 [a0, a1, a2, a3, a4, a5] + params384.p) ∧ (s.toNat = 0 → val 64 [a0, a1, a2, a3, a4, a5] < params384.p) := by cases s <;> simp_all
  clear h
  by_stage last six F384

theorem sbb_ok (a b c : W) (h : c.toNat ≤ 1) : (Op.eval .sbb a b c).toNat + b.toNat + c.toNat = a.toNat + 2 ^ 64 * (Op.eval (.borrow 64) a b c).toNat ∧ (Op.eval (.borrow 64) a b c).toNat ≤ 1 := by
  have := a.isLt; have := b.isLt
  have e : (c &&& 1).toNat = c.toNat := by rw [BitVec.toNat_and]; exact (Nat.and_one_is_mod _).trans (by omega)
  simp only [Op.eval, BitVec.toNat_sub, e, W.ofBool]
  split <;> rename_i k <;> simp at k ⊢ <;> omega

theorem mid_nat {a0 a1 a2 a3 a4 a5 a6 t0 t1 t2 t3 t4 t5 t6 b0 b1 b2 b3 b4 b5 b6 : ℕ} (h0 : t0 + 0xffffffff + 0 = a0 + 2 ^ 64 * b0) (h1 : t1 + 0xffffffff00000000 + b0 = a1 + 2 ^ 64 * b1)
    (h2 : t2 + 0xfffffffffffffffe + b1 = a2 + 2 ^ 64 * b2) (h3 : t3 + 0xffffffffffffffff + b2 = a3 + 2 ^ 64 * b3) (h4 : t4 + 0xffffffffffffffff + b3 = a4 + 2 ^ 64 * b4)
    (h5 : t5 + 0xffffffffffffffff + b4 = a5 + 2 ^ 64 * b5) (h6 : t6 + 0 + b5 = a6 + 2 ^ 64 * b6) (l5 : b5 ≤ 1) (l6 : b6 ≤ 1) (l : t6 < 2 ^ 64)
    (lt : a0 + 2 ^ 64 * (a1 + 2 ^ 64 * (a2 + 2 ^ 64 * (a3 + 2 ^ 64 * (a4 + 2 ^ 64 * (a5 + 2 ^ 64 * (a6 + 2 ^ 64 * 0)))))) < 2 * params384.p) :
    t0 + 2 ^ 64 * (t1 + 2 ^ 64 * (t2 + 2 ^ 64 * (t3 + 2 ^ 64 * (t4 + 2 ^ 64 * (t5 + 2 ^ 64 * 0))))) + params384.p =
      a0 + 2 ^ 64 * (a1 + 2 ^ 64 * (a2 + 2 ^ 64 * (a3 + 2 ^ 64 * (a4 + 2 ^ 64 * (a5 + 2 ^ 64 * (a6 + 2 ^ 64 * 0)))))) + 2 ^ 384 * b6 := by
  have pp := primes.1
  obtain ⟨T, hT⟩ : ∃ T, T = t0 + 2 ^ 64 * (t1 + 2 ^ 64 * (t2 + 2 ^ 64 * (t3 + 2 ^ 64 * (t4 + 2 ^ 64 * (t5 + 2 ^ 64 * 0))))) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = a0 + 2 ^ 64 * (a1 + 2 ^ 64 * (a2 + 2 ^ 64 * (a3 + 2 ^ 64 * (a4 + 2 ^ 64 * a5)))) := ⟨_, rfl⟩
  have s : T + params384.p = A + 2 ^ 384 * b5 := by rw [hT, hA, pp]; zify at *; linear_combination h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 + 2 ^ 192 * h3 + 2 ^ 256 * h4 + 2 ^ 320 * h5
  have e : a0 + 2 ^ 64 * (a1 + 2 ^ 64 * (a2 + 2 ^ 64 * (a3 + 2 ^ 64 * (a4 + 2 ^ 64 * (a5 + 2 ^ 64 * (a6 + 2 ^ 64 * 0)))))) = A + 2 ^ 384 * a6 := by rw [hA]; ring
  rw [e] at lt ⊢; rw [← hT]
  clear hT hA e h0 h1 h2 h3 h4 h5
  omega

theorem mid_ok (h : Words.Below 7 (2 * params384.p) a) : ∃ (t : List W) (s : Bool), sixes.mid.eval F a = t ++ [if s then -1 else 0] ∧ t.length = 6 ∧ val 64 t + params384.p = val 64 a + 2 ^ 384 * s.toNat := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, rfl⟩ := seven h.1
  have e (m : W) (hm : m = 0xffffffffffffffff) : ∃ b0 b1 b2 b3 b4 b5 b6, b0 = Op.eval (.borrow 64) a0 0xffffffff 0 ∧ b1 = Op.eval (.borrow 64) a1 0xffffffff00000000 b0 ∧ b2 = Op.eval (.borrow 64) a2 0xfffffffffffffffe b1 ∧
      b3 = Op.eval (.borrow 64) a3 m b2 ∧ b4 = Op.eval (.borrow 64) a4 m b3 ∧ b5 = Op.eval (.borrow 64) a5 m b4 ∧ b6 = Op.eval (.borrow 64) a6 0 b5 ∧
      sixes.mid.eval F [a0, a1, a2, a3, a4, a5, a6] = [Op.eval .sub a0 0xffffffff 0, Op.eval .sbb a1 0xffffffff00000000 b0, Op.eval .sbb a2 0xfffffffffffffffe b1, Op.eval .sbb a3 m b2,
        Op.eval .sbb a4 m b3, Op.eval .sbb a5 m b4] ++ [Op.eval .sbb 0 0 b6] := ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
      subst hm; simp [sixes.mid, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.range_succ]⟩
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, e0, e1, e2, e3, e4, e5, e6, e⟩ := e _ rfl
  have h0 := sbb_ok a0 0xffffffff 0 (by decide); rw [← e0, show Op.eval .sbb a0 0xffffffff 0 = Op.eval .sub a0 0xffffffff 0 by simp [Op.eval]] at h0
  have h1 := sbb_ok a1 0xffffffff00000000 b0 h0.2; rw [← e1] at h1
  have h2 := sbb_ok a2 0xfffffffffffffffe b1 h1.2; rw [← e2] at h2
  have h3 := sbb_ok a3 0xffffffffffffffff b2 h2.2; rw [← e3] at h3
  have h4 := sbb_ok a4 0xffffffffffffffff b3 h3.2; rw [← e4] at h4
  have h5 := sbb_ok a5 0xffffffffffffffff b4 h4.2; rw [← e5] at h5
  have h6 := sbb_ok a6 0 b5 h5.2; rw [← e6] at h6
  obtain ⟨s, k⟩ : ∃ s : Bool, b6 = W.ofBool s := ⟨_, e6⟩
  refine ⟨_, s, e.trans (by rw [k]; cases s <;> rfl), rfl, ?_⟩
  have q : b6.toNat = s.toNat := by rw [k]; cases s <;> rfl
  rw [← q]
  exact mid_nat h0.1 h1.1 h2.1 h3.1 h4.1 h5.1 h6.1 h5.2 h6.2 (BitVec.isLt _) h.2

def addTable : Sym.Trie Fn := ((Sym.Trie.nil.set 0 sixes.front).set 1 sixes.mid).set 2 sixes.last
theorem add_ok (ha : Words.Below 6 params384.p a) (hb : Words.Below 6 params384.p b) : Words.Below 6 params384.p (sixes.add.eval F (a ++ b)) ∧ (val 64 (sixes.add.eval F (a ++ b)) : F384) = val 64 a + val 64 b := by
  let t := addTable
  have inl : Inlines (meaning t) t := meaning_inlines fun i g e => by
    simp only [t, addTable, Sym.Trie.get_set] at e
    split_ifs at e <;> cases e <;> decide +kernel
  have same : sameFn addTable 8 sixes.add ⟨12, [.app 0 ((List.range 12).map .n) 7, .app 1 ((List.range' 12 7).map .n) 7, .app 2 ((List.range' 19 7).map .n) 6], (List.range' 26 6).map .n⟩ = true := by kernel_decide
  have e : sixes.add.eval F (a ++ b) = sixes.last.eval G0 (sixes.mid.eval G0 (sixes.front.eval G0 (a ++ b))) := by
    rw [noAsserts_eval (f := sixes.add) (by decide +kernel) F (meaning t), sameFn_sound inl same]
    obtain ⟨_, _, _, _, _, _, rfl⟩ := six ha.1; obtain ⟨_, _, _, _, _, _, rfl⟩ := six hb.1
    obtain ⟨_, _, _, _, _, _, _, e1⟩ := seven (l := sixes.front.eval G0 (_ ++ _)) (List.length_map ..)
    obtain ⟨_, _, _, _, _, _, _, e2⟩ := seven (l := sixes.mid.eval G0 (sixes.front.eval G0 (_ ++ _))) (List.length_map ..)
    obtain ⟨_, _, _, _, _, _, e3⟩ := six (l := sixes.last.eval G0 (sixes.mid.eval G0 (sixes.front.eval G0 (_ ++ _)))) (List.length_map ..)
    have m0 : (meaning t).fn 0 = sixes.front.eval G0 := rfl
    have m1 : (meaning t).fn 1 = sixes.mid.eval G0 := rfl
    have m2 : (meaning t).fn 2 = sixes.last.eval G0 := rfl
    rw [e2] at e3; rw [e1] at e2
    rw [e1, e2, e3]
    simp only [List.cons_append, List.nil_append] at e1
    rw [← m0] at e1; rw [← m1] at e2; rw [← m2] at e3
    clear m0 m1 m2
    generalize meaning t = M at *
    simp [Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.range_succ, List.range', e1, e2, e3, append_list]
  obtain ⟨f1, f2⟩ := front_ok G0 ha hb
  obtain ⟨u, s, m1, m2, m3⟩ := mid_ok G0 f1
  have := f1.2
  obtain ⟨l1, l2⟩ := last_ok G0 s m2 (by cases s <;> simp at m3 ⊢ <;> omega)
  rw [e, m1]
  refine ⟨l1, l2.trans ?_⟩
  have := congrArg (Nat.cast : ℕ → F384) m3
  push_cast at this
  rw [← f2]; linear_combination this - ZMod.natCast_self params384.p

def ops {R : Type} [CommRing R] : ℕ → List R → R
  | 0, [a, b] => a * b | 1, [a, b, c] => a * b + c | 2, [a] => a ^ 2 | 3, [a, b] => a + b | 4, [a, b] => a - b | _, _ => 0
def arity (i : ℕ) : ℕ := [2, 3, 1, 2, 2].getD i 0

theorem inlines : Inlines (meaning sixTable) sixTable := meaning_inlines fun i g e => by
  simp only [sixTable, List.zipIdx, List.foldl, Sym.Trie.get_set] at e
  split_ifs at e <;> cases e <;> decide +kernel

theorem six_range {l : List W} (h : l.length = 6) : (List.range 6).map (l.getD · 0) = l := by obtain ⟨_, _, _, _, _, _, rfl⟩ := six h; rfl

theorem ops_ok {i xs vs} (hi : i < 5) (l : vs.length = arity i) (h : List.Forall₂ (Residue params384.p) xs vs) :
    Residue params384.p ((List.range 6).map (((meaning sixTable).fn i xs.flatten).getD · 0)) (ops i vs) := by
  have k {y v} (h : Words.Below 6 params384.p y ∧ (val 64 y : F384) = v) : Residue params384.p ((List.range 6).map (y.getD · 0)) v := (six_range h.1.1).symm ▸ h
  interval_cases i <;> rcases h with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> try cases l
  all_goals simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ops, ← a.2]
  · rw [← b.2]; exact k (mul_ok G0 a.1 b.1)
  · rw [← b.2, ← c.2]; exact k (mulAdd_ok G0 a.1 b.1 c.1)
  · exact k (sqr_ok G0 a.1)
  · rw [← b.2]; exact k (add_ok G0 a.1 b.1)
  · rw [← b.2]; exact k (sub_ok G0 a.1 b.1)

def Steps.run {R : Type} [CommRing R] (l : Steps) (vs : List R) : List R := l.foldl (fun vs s => vs ++ [ops s.1 (s.2.map (vs.getD · 0))]) vs
/-- Operands are among `good`, or results. -/
def Steps.fine (good : List ℕ) (n : ℕ) : Steps → ℕ → Bool
  | [], _ => true
  | s :: r, k => s.1 < 5 && s.2.length == arity s.1 && s.2.all (fun i => i < k && (n ≤ i || good.contains i)) && Steps.fine good n r (k + 1)

theorem Steps.sound {good first n} : ∀ (l : Steps) (v : Array W) (vs : List F384), l.fine good n vs.length → v.size = first + 6 * vs.length →
    (∀ i < vs.length, n ≤ i ∨ i ∈ good → Residue params384.p ((List.range 6).map fun k => v.getD (first + 6 * i + k) 0) (vs.getD i 0)) →
    ∀ i < vs.length + l.length, n ≤ i ∨ i ∈ good → Residue params384.p ((List.range 6).map fun k =>
      ((l.map fun s => Stmt.app s.1 (s.2.flatMap fun i => (List.range 6).map fun k => Atom.n (first + 6 * i + k)) 6).foldl (Stmt.exec (meaning sixTable).fn) v).getD (first + 6 * i + k) 0) ((l.run vs).getD i 0)
  | [], _, _, _, _, h => h
  | s :: r, v, vs, f, z, h => by
    simp only [fine, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at f
    have := Steps.sound (good := good) (first := first) (n := n) r (Stmt.exec (meaning sixTable).fn v (.app s.1 (s.2.flatMap fun i => (List.range 6).map fun k => Atom.n (first + 6 * i + k)) 6))
      (vs ++ [ops s.1 (s.2.map (vs.getD · 0))]) (by simpa using f.2) (by simp [Stmt.exec_size, Stmt.width, z]; omega) fun i hi g => by
        by_cases c : i < vs.length
        · rw [List.map_congr_left fun k hk => Stmt.exec_old _ _ _ _ (by have := List.mem_range.1 hk; omega), show ∀ y, List.getD (vs ++ [y]) i 0 = vs.getD i 0 from fun y => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left c]]; exact h i c g
        · obtain rfl : i = vs.length := by simp at hi; omega
          have := ops_ok (xs := s.2.map fun i => (List.range 6).map fun k => v.getD (first + 6 * i + k) 0) (vs := s.2.map (vs.getD · 0)) f.1.1.1 (by simpa using f.1.1.2)
            (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i hi => h i (f.1.2 i hi).1 (f.1.2 i hi).2)))
          convert this using 1
          · refine List.map_congr_left fun k hk => ?_
            simp [Stmt.exec, append_list, ← z, List.mem_range.1 hk, List.map_flatMap, Function.comp_def, Atom.eval, List.flatMap_def]
          · simp
    intro i hi; exact this i (by simp at hi ⊢; omega)

theorem Steps.eval {l : Steps} {good first} {x : List W} {vs : List F384} (outs) (f : l.fine good vs.length vs.length) (o : outs.all fun i => vs.length ≤ i && i < vs.length + l.length)
    (h : ∀ i ∈ good, Residue params384.p ((List.range 6).map fun k => x.getD (first + 6 * i + k) 0) (vs.getD i 0)) :
    ∃ ys : ℕ → List W, (l.fn first vs.length outs).eval (meaning sixTable) x = outs.flatMap ys ∧ ∀ i ∈ outs, Residue params384.p (ys i) ((l.run vs).getD i 0) := by
  refine ⟨_, by simp only [Fn.eval, Steps.fn, List.map_flatMap, List.map_map, Function.comp_def, Atom.eval, Fn.nodes]; rfl, fun i hi => ?_⟩
  have := List.all_eq_true.1 o i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine Steps.sound l _ vs f (by simp) (fun j hj g => ?_) i this.2 (.inl this.1)
  convert h j (g.resolve_left (by omega)) using 1
  exact List.map_congr_left fun k hk => by have := List.mem_range.1 hk; simp [show first + 6 * j + k < first + 6 * vs.length by omega]

end NistP.GoSmall.Asm.Arm
