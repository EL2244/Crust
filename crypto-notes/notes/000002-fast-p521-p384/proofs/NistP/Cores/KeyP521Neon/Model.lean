import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Cores.Key.Columns
import NistP.Formulas.Common.Column4Open31m8s
import NistP.Formulas.Common.Level2PairsYTo2y
import NistP.Formulas.Addition.AddCozLast5m2s
import NistP.Models.Common.Chars
import NistP.Arith.NetSound
/-! # P-521 in NEON lanes, a key with its tables: what the stages do to points

The state is two points over one denominator.  A denominator that is zero stays zero, so that the last one answers for all additions. -/
namespace NistP.Cores.KeyP521Neon
open NistP.Formulas NistP.Arith.Net

/-- From four points to the state `XU H NU NV f` of `-(P0 + P1)` and `-(P2 + P3)`. -/
def firstChain : Chain := ⟨8, [(level_2_pairs_y_to_2y.prog, (List.range 8).map .var)],
  [.var 8, .sub (.var 8) (.var 10), .neg (.var 9), .neg (.var 11), .var 12]⟩

def columnChain : Chain := ⟨13, [(column_4_open_31m8s.prog, (List.range 13).map .var)], (List.range 5).map fun i => .var (13 + i)⟩

def closeChain : Chain := ⟨5, [(add_coz_last_5m2s.prog, [.var 0, .var 2, .sub (.var 0) (.var 1), .var 3, .smul 2 (.var 4)])], [.var 5, .var 6, .var 7]⟩

/-- Unless the denominator is zero, the five elements from `s` on hold two points with the sum `S`. -/
def State (v : Nat → P521.F) (s : Nat) (S : P521.Point) : Prop :=
  v (s + 4) ≠ 0 → ∃ U V : P521.Point, U + V = S ∧ Rep.jacN U (v s) (v (s + 2)) (v (s + 4)) ∧ Rep.jacN V (v s - v (s + 1)) (v (s + 3)) (v (s + 4))

theorem jacN_neg {P : P521.Point} {X N f} (h : Rep.jacN P X N f) : Rep.jacN (-P) X (-N) f := by
  obtain ⟨x, y, h, z, rfl, rfl⟩ := h
  exact ⟨x, -y, h.neg, z, rfl, by ring⟩

variable {v : Nat → P521.F} {E : Nat → P521.Point}

theorem first_sound (hE : ∀ i < 4, IsAff (E i) (v (2 * i)) (v (2 * i + 1))) {s : Nat}
    (h : (List.range' s 5).map v = firstChain.eval ((List.range 8).map v)) : State v s (-(E 0 + E 1 + E 2 + E 3)) := by
  obtain ⟨x0, n0, x1, n1, e, ε⟩ := level_2_pairs_y_to_2y.shape (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
  have : firstChain.eval ((List.range 8).map v) = [x0, x0 - x1, -n0, -n1, e] := by
    simp only [firstChain, Chain.eval, Chain.run, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      Expr.eval, List.getD_cons_zero, List.getD_cons_succ, ε]
  rw [this] at h
  simp only [List.range', List.map_cons, List.map_nil, List.cons.injEq, and_true, Nat.add_assoc, Nat.reduceAdd] at h
  obtain ⟨a, b, c, d, f⟩ := h
  have one : ∀ i < 4, Rep.jac (E i) (v (2 * i)) (v (2 * i + 1)) 1 := fun i hi => ⟨_, _, hE i hi, one_ne_zero, by ring, by ring⟩
  intro z
  rw [f] at z
  obtain ⟨-, -, p, q⟩ := level_2_pairs_y_to_2y.core P521.two_ne' P521.three_ne' (one 0 (by decide)) (one 1 (by decide)) (one 2 (by decide))
    (one 3 (by decide)) ε (.inl z)
  rw [mul_one] at p q
  refine ⟨-(E 0 + E 1), -(E 2 + E 3), by abel, ?_, ?_⟩
  · rw [a, c, f]; exact jacN_neg p
  · rw [a, b, d, f, sub_sub_cancel]; exact jacN_neg q

theorem column_sound {s t r : Nat} {S} (hS : State v s S) (hE : ∀ i < 4, IsAff (E i) (v (r + 2 * i)) (v (r + (2 * i + 1))))
    (h : (List.range' t 5).map v = columnChain.eval ((List.range' s 5 ++ List.range' r 8).map v)) :
    State v t (2 • S + (E 0 + E 1 + E 2 + E 3)) := by
  obtain ⟨x, d, n0, n1, e, ε⟩ := column_4_open_31m8s.shape (v s) (v (s + 1)) (v (s + 2)) (v (s + 3)) (v (s + 4))
    (v r) (v (r + 1)) (v (r + 2)) (v (r + 3)) (v (r + 4)) (v (r + 5)) (v (r + 6)) (v (r + 7))
  have : columnChain.eval ((List.range' s 5 ++ List.range' r 8).map v) = [x, d, n0, n1, e] := by
    simp only [columnChain, Chain.eval, Chain.run, List.range_succ, List.range_zero, List.range', List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, Expr.eval, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc, Nat.reduceAdd, ε]
  rw [this] at h
  simp only [List.range', List.map_cons, List.map_nil, List.cons.injEq, and_true, Nat.add_assoc, Nat.reduceAdd] at h
  obtain ⟨a, b, c, d', f⟩ := h
  intro z
  rw [f] at z
  have z0 : v (s + 4) ≠ 0 := fun k => z <| column_4_open_31m8s.lines ε <| by
    intros
    simp only [k, mul_zero, zero_mul, *]
  obtain ⟨U, V, rfl, hU, hV⟩ := hS z0
  have aff : ∀ i < 4, Rep.aff (E i) (v (r + 2 * i)) (v (r + (2 * i + 1))) := fun i hi => ⟨_, _, hE i hi, rfl, rfl⟩
  obtain ⟨-, -, p, q⟩ := column_4_open_31m8s.core P521.two_ne' P521.three_ne' hU hV (aff 0 (by decide)) (aff 1 (by decide)) (aff 2 (by decide))
    (aff 3 (by decide)) ε (.inl z)
  refine ⟨U + V + E 0 + E 1, U + V + E 2 + E 3, by rw [two_nsmul]; abel, ?_, ?_⟩
  · rw [a, c, f]; exact p
  · rw [a, b, d', f]; exact q

theorem close_sound {s t : Nat} {S} (hS : State v s S) (h : (List.range' t 3).map v = closeChain.eval ((List.range' s 5).map v))
    (z : v (t + 2) ≠ 0) : Rep.jac S (v t) (v (t + 1)) (v (t + 2)) := by
  obtain ⟨x, y, e, ε⟩ := add_coz_last_5m2s.shape (v s) (v (s + 2)) (v s - v (s + 1)) (v (s + 3)) (((2 : ℤ) : P521.F) * v (s + 4))
  have : closeChain.eval ((List.range' s 5).map v) = [x, y, e] := by
    simp only [closeChain, Chain.eval, Chain.run, List.range', List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, Expr.eval, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc, Nat.reduceAdd, ε]
  rw [this] at h
  simp only [List.range', List.map_cons, List.map_nil, List.cons.injEq, and_true, Nat.add_assoc, Nat.reduceAdd] at h
  obtain ⟨a, b, c⟩ := h
  rw [a, b, c]
  rw [c] at z
  have z0 : v (s + 4) ≠ 0 := fun k => z <| add_coz_last_5m2s.lines ε <| by
    intros
    simp only [k, mul_zero, zero_mul, *]
  obtain ⟨U, V, rfl, hU, hV⟩ := hS z0
  have g : ((2 : ℤ) : P521.F) * v (s + 4) = 2 * v (s + 4) := by push_cast; rfl
  have no := fun c => z (add_coz_last_5m2s.case1 P521.two_ne' P521.three_ne' hU hV g ε c)
  exact add_coz_last_5m2s.correct P521.two_ne' P521.three_ne' hU hV g ε (fun c => no (.inl c)) fun c => no (.inr c)

theorem keySum_succ {A : Type} [AddCommGroup A] (n : Nat) (E : Nat → A) :
    keySum (n + 2) 1 E = 2 • keySum (n + 1) 1 E + (E (4 * n + 4) + E (4 * n + 5) + E (4 * n + 6) + E (4 * n + 7)) := by
  have w : ∀ j < 4, keyWeight (n + 2) 1 (4 * n + 4 + j) = 1 := fun j hj => by
    have : (4 * n + 4 + j) / 4 = n + 1 := by omega
    simp [keyWeight, this, Nat.testBit_succ]
  have u : ∀ i ∈ List.range (4 * n + 4), keyWeight (n + 2) 1 i • E i = 2 • keyWeight (n + 1) 1 i • E i := fun i hi => by
    have : n + 2 - 1 - i / 4 = n + 1 - 1 - i / 4 + 1 := by have := List.mem_range.1 hi; omega
    rw [keyWeight, keyWeight, this, pow_succ, two_nsmul, ← add_smul]; congr 1; ring
  simp only [keySum, show 4 * (n + 2) = 4 * n + 4 + 4 by omega, show 4 * (n + 1) = 4 * n + 4 by omega]
  rw [List.range_add, List.map_append, List.sum_append, List.map_congr_left u, List.smul_sum, List.map_map, List.map_map]
  congr 1
  have := w 0 (by decide); have := w 1 (by decide); have := w 2 (by decide); have := w 3 (by decide)
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Function.comp_def, *, one_smul]
  simp only [add_zero, add_assoc]

def vs (b n : Nat) : List Lin := (List.range' b n).map .var

structure Ids where
  (first column close top : Nat)

/-- The elements below 288 are the points; then the states, and the result. -/
def Ids.steps (g : Ids) : List FStep :=
  ⟨g.first, vs 0 8, 288, 5⟩ :: (List.range 35).map (fun r => ⟨g.column, vs (288 + 5 * r) 5 ++ vs (8 * r + 8) 8, 288 + 5 * (r + 1), 5⟩) ++
    [⟨g.close, vs 463 5, 468, 3⟩]

def res : List Lin := vs 468 3

theorem vs_eval (b n : Nat) : (vs b n).map (·.eval v) = (List.range' b n).map v := by
  simp [vs, Function.comp_def]

theorem steps_sums {g : Ids} {R : Nat → List P521.F → List P521.F → Prop} (h1 : ∀ a b, R g.first a b → b = firstChain.eval a)
    (h2 : ∀ a b, R g.column a b → b = columnChain.eval a) (h3 : ∀ a b, R g.close a b → b = closeChain.eval a)
    {a b : List P521.F} (ha : a.length = 288) (h : Rel R g.steps res a b) : KeySums P521 key521 1 a b := by
  obtain ⟨v, hv, hs, rfl⟩ := h
  intro E hE z
  have pt : ∀ i < 144, IsAff (E i) (v (2 * i)) (v (2 * i + 1)) := fun i hi => by
    have := hE i hi
    rw [hv, ha] at this
    simpa [key521, List.getD_eq_getElem?_getD, show 2 * i < 288 by omega, show 2 * i + 1 < 288 by omega] using this
  have all : ∀ r < 36, State v (288 + 5 * r) (keySum (r + 1) 1 E) := fun r hr => by
    induction r with
    | zero =>
      have := h1 _ _ (hs _ List.mem_cons_self)
      rw [vs_eval, ← List.range_eq_range'] at this
      convert first_sound (fun i hi => pt i (by omega)) this using 1
      simp [keySum, keyWeight, List.range_succ]; abel
    | succ r ih =>
      have := h2 _ _ (hs _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨r, List.mem_range.2 (by omega), rfl⟩))))
      rw [List.map_append, vs_eval, vs_eval, ← List.map_append] at this
      rw [keySum_succ]
      exact column_sound (E := fun i => E (4 * r + 4 + i)) (ih (by omega)) (fun i hi => by
        convert pt (4 * r + 4 + i) (by omega) using 2 <;> omega) this
  have := h3 _ _ (hs _ (List.mem_append_right _ List.mem_cons_self))
  rw [vs_eval] at this
  simp only [res, vs_eval] at z ⊢
  exact close_sound (all 35 (by decide)) this z

/-- The five elements from `s` on hold two points with the sum `S` that can be added. -/
def Held (v : Nat → P521.F) (s : Nat) (S : P521.Point) : Prop :=
  ∃ U V : P521.Point, U + V = S ∧ Apart U V ∧ Rep.jacN U (v s) (v (s + 2)) (v (s + 4)) ∧ Rep.jacN V (v s - v (s + 1)) (v (s + 3)) (v (s + 4))

theorem first_held (hE : ∀ i < 4, IsAff (E i) (v (2 * i)) (v (2 * i + 1))) (c : Columns 36 (-1) E) {s : Nat}
    (h : (List.range' s 5).map v = firstChain.eval ((List.range 8).map v)) : Held v s (columnSum (-1) E 0) := by
  obtain ⟨x0, n0, x1, n1, e, ε⟩ := level_2_pairs_y_to_2y.shape (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
  have : firstChain.eval ((List.range 8).map v) = [x0, x0 - x1, -n0, -n1, e] := by
    simp only [firstChain, Chain.eval, Chain.run, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      Expr.eval, List.getD_cons_zero, List.getD_cons_succ, ε]
  rw [this] at h
  simp only [List.range', List.map_cons, List.map_nil, List.cons.injEq, and_true, Nat.add_assoc, Nat.reduceAdd] at h
  obtain ⟨a, b, c', d, f⟩ := h
  have one : ∀ i < 4, Rep.jac (E i) (v (2 * i)) (v (2 * i + 1)) 1 := fun i hi => ⟨_, _, hE i hi, one_ne_zero, by ring, by ring⟩
  obtain ⟨-, -, p, q⟩ := level_2_pairs_y_to_2y.core P521.two_ne' P521.three_ne' (one 0 (by decide)) (one 1 (by decide)) (one 2 (by decide))
    (one 3 (by decide)) ε (.inr ⟨(c.low 0 (by omega)).1, (c.low 0 (by omega)).2, (c.high 0 (by omega)).1, (c.high 0 (by omega)).2⟩)
  rw [mul_one] at p q
  refine ⟨-(E 0 + E 1), -(E 2 + E 3), by rw [columnSum, neg_one_smul]; abel, (c.halves 0 (by omega)).neg, ?_, ?_⟩
  · rw [a, c', f]; exact jacN_neg p
  · rw [a, b, d, f, sub_sub_cancel]; exact jacN_neg q

theorem column_held {s t o r : Nat} (c : Columns 36 (-1) E) (hr : r + 1 < 36) (hS : Held v s (columnSum (-1) E r))
    (hE : ∀ i < 4, IsAff (E (4 * (r + 1) + i)) (v (o + 2 * i)) (v (o + (2 * i + 1))))
    (h : (List.range' t 5).map v = columnChain.eval ((List.range' s 5 ++ List.range' o 8).map v)) : Held v t (columnSum (-1) E (r + 1)) := by
  obtain ⟨x, d, n0, n1, e, ε⟩ := column_4_open_31m8s.shape (v s) (v (s + 1)) (v (s + 2)) (v (s + 3)) (v (s + 4))
    (v o) (v (o + 1)) (v (o + 2)) (v (o + 3)) (v (o + 4)) (v (o + 5)) (v (o + 6)) (v (o + 7))
  have : columnChain.eval ((List.range' s 5 ++ List.range' o 8).map v) = [x, d, n0, n1, e] := by
    simp only [columnChain, Chain.eval, Chain.run, List.range_succ, List.range_zero, List.range', List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, Expr.eval, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc, Nat.reduceAdd, ε]
  rw [this] at h
  simp only [List.range', List.map_cons, List.map_nil, List.cons.injEq, and_true, Nat.add_assoc, Nat.reduceAdd] at h
  obtain ⟨a, b, c', d', f⟩ := h
  obtain ⟨U, V, eS, ap, hU, hV⟩ := hS
  have aff : ∀ i < 4, Rep.aff (E (4 * (r + 1) + i)) (v (o + 2 * i)) (v (o + (2 * i + 1))) := fun i hi => ⟨_, _, hE i hi, rfl, rfl⟩
  obtain ⟨-, -, p, q⟩ := column_4_open_31m8s.core P521.two_ne' P521.three_ne' hU hV (aff 0 (by decide)) (aff 1 (by decide)) (aff 2 (by decide))
    (aff 3 (by decide)) ε (.inr ⟨ap.1, ap.2, c.row hr (.inl eS)⟩)
  have pr := c.pair hr
  rw [← eS, ← add_assoc, ← add_assoc] at pr
  refine ⟨_, _, by rw [columnSum, ← eS, two_zsmul]; abel, pr, ?_, ?_⟩
  · rw [a, c', f]; exact p
  · rw [a, b, d', f]; exact q

theorem close_held {s t : Nat} {S} (hS : Held v s S) (h : (List.range' t 3).map v = closeChain.eval ((List.range' s 5).map v)) : v (t + 2) ≠ 0 := by
  obtain ⟨x, y, e, ε⟩ := add_coz_last_5m2s.shape (v s) (v (s + 2)) (v s - v (s + 1)) (v (s + 3)) (((2 : ℤ) : P521.F) * v (s + 4))
  have : closeChain.eval ((List.range' s 5).map v) = [x, y, e] := by
    simp only [closeChain, Chain.eval, Chain.run, List.range', List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, Expr.eval, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc, Nat.reduceAdd, ε]
  rw [this] at h
  simp only [List.range', List.map_cons, List.map_nil, List.cons.injEq, and_true, Nat.add_assoc, Nat.reduceAdd] at h
  obtain ⟨U, V, -, ap, hU, hV⟩ := hS
  obtain ⟨_, _, -, z, -⟩ := add_coz_last_5m2s.correct P521.two_ne' P521.three_ne' hU hV (by push_cast; rfl) ε ap.1 ap.2
  exact h.2.2 ▸ z

theorem apart_ok : apartOk P521.n key521.cols key521.teeth 1 (columnLins key521.cols (-1)) = true := by kernel_decide

/-- STATUS: P-521 in NEON lanes: steps that run the three programs lead from the rows of points to their sum, the first row negated, unless Z is 0; on the points that a number
of `High` picks it is not. -/
theorem steps_sound {g : Ids} {R : Nat → List P521.F → List P521.F → Prop} (h1 : ∀ a b, R g.first a b → b = firstChain.eval a)
    (h2 : ∀ a b, R g.column a b → b = columnChain.eval a) (h3 : ∀ a b, R g.close a b → b = closeChain.eval a)
    {a b : List P521.F} (ha : a.length = 288) (h : Rel R g.steps res a b) : KeyRel P521 key521 1 a b := by
  refine ⟨steps_sums h1 h2 h3 ha h, fun P k hP hk hE => ?_⟩
  obtain ⟨v, hv, hs, rfl⟩ := h
  have c : Columns 36 (-1) _ := columns_comb P521 apart_ok hP hk
  generalize (fun i => combPick key521 1 k i • P) = E at hE c
  have pt : ∀ i < 144, IsAff (E i) (v (2 * i)) (v (2 * i + 1)) := fun i hi => by
    have := hE i hi
    rw [hv, ha] at this
    simpa [key521, List.getD_eq_getElem?_getD, show 2 * i < 288 by omega, show 2 * i + 1 < 288 by omega] using this
  have all : ∀ r < 36, Held v (288 + 5 * r) (columnSum (-1) E r) := fun r hr => by
    induction r with
    | zero =>
      have := h1 _ _ (hs _ List.mem_cons_self)
      rw [vs_eval, ← List.range_eq_range'] at this
      exact first_held (fun i hi => pt i (by omega)) c this
    | succ r ih =>
      have := h2 _ _ (hs _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨r, List.mem_range.2 (by omega), rfl⟩))))
      rw [List.map_append, vs_eval, vs_eval, ← List.map_append] at this
      exact column_held c hr (ih (by omega)) (fun i hi => by convert pt (4 * (r + 1) + i) (by omega) using 2 <;> omega) this
  have := h3 _ _ (hs _ (List.mem_append_right _ List.mem_cons_self))
  rw [vs_eval] at this
  simp only [res, vs_eval]
  exact close_held (all 35 (by decide)) this

end NistP.Cores.KeyP521Neon
