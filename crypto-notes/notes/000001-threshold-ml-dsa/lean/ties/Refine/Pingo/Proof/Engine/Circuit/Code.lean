import Refine.Pingo.Proof.Engine.Circuit.Facts
import Refine.Pingo.Proof.Engine.Circuit.Table
/-! # Counts and columns -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Cc
open Engine (carries)

theorem eq_of {x : Result Usize} {v : Usize} (h : x ⦃ r => r.val = v.val ⦄) : x = ok v := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists h; rw [e, UScalar.eq_of_val_eq hr]
theorem score_bits : params.SCORE_BITS = 13#usize := by simp [params.SCORE_BITS]
theorem w_eq : circuit.W = ok 239#usize := eq_of (by unfold circuit.W; rw [e_eq, bind_tc_ok, score_bits]; step*)
theorem chain_eq : circuit.CHAIN = ok 252#usize := eq_of (by unfold circuit.CHAIN; rw [w_eq, bind_tc_ok, score_bits]; step*)
theorem carries_le (a : ℕ) : ∀ l, carries a l ≤ a | 0 => Nat.zero_le _ | l + 1 => by have := carries_le a l; rw [carries]; omega
theorem below_le (a l : ℕ) : below a l ≤ l * a := by
  induction l with
  | zero => simp [below]
  | succ l ih => have := carries_le a l; simp only [below, List.range_succ, List.map_append, List.sum_append] at ih ⊢; simp [Nat.succ_mul]; omega
theorem below_succ (a l : ℕ) : below a (l + 1) = below a l + carries a l := by simp [below, List.range_succ]

theorem carries_spec (row : params.Row) (h : row.active.val ≤ 17) :
    circuit.carries row ⦃ o => ∀ l < 13, (o.val[l]!).val = carries row.active.val l ⦄ := by
  unfold circuit.carries circuit.carries_loop
  rw [score_bits]
  refine index_loop _ (fun k (o : Std.Array Usize 13#usize) => 1 ≤ k ∧ ∀ l < k, (o.val[l]!).val = carries row.active.val l) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨le_rfl, fun l hl => ?_⟩
    obtain rfl : l = 0 := by simpa using hl
    rfl
  · rintro i it it' o hi e ⟨h1, h2⟩
    simp only [circuit.carries_loop.body, e, bind_tc_ok]
    have hi : i.val < 13 := hi
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    have ex : x.val = carries row.active.val (i.val - 1) := by rw [← h2 _ (by omega), hx, getElem!_pos _ _ (by simp; omega)]; simp [hj]
    have := carries_le row.active.val (i.val - 1)
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, by omega, fun l hl => ?_⟩
    rw [hu]
    by_cases c : l = i.val
    · subst c
      obtain ⟨q, hq⟩ : ∃ q, i.val = q + 1 := ⟨i.val - 1, by omega⟩
      simp only [Array.set_val_eq]; rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hz, hy, ex, hq, carries]; rfl
    · simp only [Array.set_val_eq]; rw [← h2 l (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (by omega), getElem!_pos _ _ (by simp; omega)]
  · rintro it it' o e ⟨-, h2⟩
    simp only [circuit.carries_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h2⟩
theorem get_nats {N : Usize} (a : Std.Array Usize N) (l : List ℕ) (h : a.val.map (·.val) = l) (i : Usize) (hi : i.val < l.length) :
    Array.index_usize a i ⦃ x => x.val = l[i.val]! ⦄ := by
  subst h
  have hi' : i.val < a.val.length := by simpa using hi
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos (a.val.map (·.val)) i.val hi, List.getElem_map]
theorem carry_at (o : Std.Array Usize 13#usize) {a : ℕ} (ho : ∀ l < 13, (o.val[l]!).val = carries a l) (i : Usize) (hi : i.val < 13) :
    Array.index_usize o i ⦃ x => x.val = carries a i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [← ho _ hi, hx, getElem!_pos _ _ (by simpa using hi)]
theorem below_small {a : ℕ} (ha : a ≤ 17) {l : ℕ} (hl : l ≤ 13) : below a l ≤ 221 := (below_le a l).trans (Nat.mul_le_mul hl ha)
theorem products_val (row : params.Row) (h : row.active.val ≤ 17) (hn : row.chain.val ≤ 21) :
    circuit.products row ⦃ x => x.val = 217 + row.chain.val + below row.active.val 13 ⦄ := by
  unfold circuit.products
  step with carries_spec row h as ⟨o, ho⟩
  have l : circuit.products_loop ⟨0#usize, params.SCORE_BITS⟩ o 0#usize ⦃ s => s.val = below row.active.val 13 ⦄ := by
    unfold circuit.products_loop; rw [score_bits]
    refine index_loop _ (fun k (s : Usize) => s.val = 0 + below row.active.val k) _ _ _ _ (by simp) (by simp [below]) ?_ ?_
    · intro i it it' s hi e hs
      simp only [circuit.products_loop.body, e, bind_tc_ok]
      step with carry_at o ho i hi as ⟨x, hx⟩
      have := below_small h (show i.val + 1 ≤ 13 from hi); rw [below_succ] at this
      step as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [below_succ]; omega⟩
    · intro it it' s e hs
      simp only [circuit.products_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, by simpa using hs⟩
  step with l as ⟨s, hs⟩
  have := below_le row.active.val 13
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  omega
theorem from_bool (b : Bool) : (UScalar.cast_fromBool .Usize b).val = if b then 1 else 0 := by cases b <;> simp
theorem outputs_val (row : params.Row) (h : row.active.val ≤ 17) (r : Usize) (hr : r.val ≤ 25) :
    circuit.outputs row r ⦃ x => x.val = outs row.active.val row.chain.val r.val ⦄ := by
  unfold circuit.outputs
  have l (t : Usize) (ht : t.val ≤ 6) : circuit.outputs_loop ⟨0#usize, 5#usize⟩ r t ⦃ s => s.val = t.val + ((List.range 5).map fun b =>
      (if r.val < blk b then 1 else 0) + if 0 < b ∧ r.val = blk b then 1 else 0).sum ∧ s.val ≤ 16 ⦄ := by
    unfold circuit.outputs_loop
    refine index_loop _ (fun k (s : Usize) => s.val = t.val + ((List.range k).map fun b =>
      (if r.val < blk b then 1 else 0) + if 0 < b ∧ r.val = blk b then 1 else 0).sum ∧ s.val ≤ t.val + 2 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' s hi e ⟨h1, h2⟩
      have hi : i.val < 5 := hi
      simp only [circuit.outputs_loop.body, e, bind_tc_ok, lift]
      step with blocks_spec i hi as ⟨x, hx⟩
      have b1 : (if i > 0#usize then (do let i2 ← Array.index_usize circuit.BLOCKS i; ok (decide (r = i2))) else ok false : Result Bool) ⦃ b =>
          (b = true ↔ 0 < i.val ∧ r.val = blk i.val) ⦄ := by
        split
        · step with blocks_spec i hi as ⟨y, hy⟩
          rw [decide_eq_true_iff, ← hy]; exact ⟨fun c => ⟨by scalar_tac, by rw [c]⟩, fun c => UScalar.eq_of_val_eq c.2⟩
        · simp only [spec_ok]; exact ⟨nofun, fun c => by scalar_tac⟩
      step with b1 as ⟨b, hb⟩
      have f1 := from_bool (decide (r < x)); have f2 := from_bool b
      have g1 : (UScalar.cast_fromBool .Usize (decide (r < x))).val = if r.val < blk i.val then 1 else 0 := by rw [f1, ← hx]; simp
      have g2 : (UScalar.cast_fromBool .Usize b).val = if 0 < i.val ∧ r.val = blk i.val then 1 else 0 := by rw [f2]; simp [hb]
      have : (UScalar.cast_fromBool .Usize (decide (r < x))).val ≤ 1 := by rw [g1]; split <;> omega
      have : (UScalar.cast_fromBool .Usize b).val ≤ 1 := by rw [g2]; split <;> omega
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, ?_, by omega⟩
      rw [hz, hy, h1, g1, g2, List.range_succ, List.map_append, List.sum_append]; simp; omega
    · rintro it it' s e ⟨h1, h2⟩
      simp only [circuit.outputs_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, h1, by simp at h2; omega⟩
  have a1 : (if r < 3#usize then ok r else ok 3#usize : Result Usize) ⦃ x => x.val = min r.val 3 ⦄ := by split <;> simp only [spec_ok] <;> scalar_tac
  step with a1 as ⟨r1, e1⟩
  step with get_nats (Array.make 4#usize [0#usize, 6#usize, 5#usize, 0#usize]) [0, 6, 5, 0] (by simp) r1 (by simp; omega) as ⟨t, et⟩
  have vt : t.val = [0, 6, 5, 0][min r.val 3]! ∧ t.val ≤ 6 := by
    rw [et, e1]; have : min r.val 3 ≤ 3 := by omega
    generalize min r.val 3 = k at *
    interval_cases k <;> exact ⟨rfl, by decide⟩
  step with l t vt.2 as ⟨s, es, bs⟩
  have a2 : (if 8#usize ≤ r then ok (decide (r ≤ 10#usize)) else ok false : Result Bool) ⦃ b => (b = true ↔ 8 ≤ r.val ∧ r.val ≤ 10) ⦄ := by
    split <;> simp only [spec_ok]
    · rw [decide_eq_true_iff]; constructor <;> intro <;> scalar_tac
    · exact ⟨nofun, fun c => by scalar_tac⟩
  step with a2 as ⟨b, eb⟩
  simp only [lift, bind_tc_ok]
  have g1 : (UScalar.cast_fromBool .Usize b).val = if 8 ≤ r.val ∧ r.val ≤ 10 then 1 else 0 := by rw [from_bool]; simp [eb]
  have g2 : (UScalar.cast_fromBool .Usize (decide (r = 11#usize))).val = if r.val = 11 then 1 else 0 := by rw [from_bool]; simp [UScalar.eq_equiv]
  have g3 : (UScalar.cast_fromBool .Usize (decide (r = 12#usize))).val = if r.val = 12 then 1 else 0 := by rw [from_bool]; simp [UScalar.eq_equiv]
  have g4 : (UScalar.cast_fromBool .Usize (decide (r < row.chain))).val = if r.val < row.chain.val then 1 else 0 := by rw [from_bool]; simp
  have g5 : (UScalar.cast_fromBool .Usize (decide (r ≥ circuit.FIRST_OPEN))).val = if 13 ≤ r.val then 1 else 0 := by
    rw [from_bool]; simp [circuit.FIRST_OPEN]
  have a3 : (if r < params.SCORE_BITS then (do let a ← circuit.carries row; Array.index_usize a r) else ok 0#usize : Result Usize) ⦃ x =>
      x.val = if r.val < 13 then carries row.active.val r.val else 0 ⦄ := by
    rw [score_bits]; split
    · step with carries_spec row h as ⟨o, ho⟩
      step as ⟨x, hx⟩
      rw [if_pos (by scalar_tac), ← ho _ (by scalar_tac), hx, getElem!_pos _ _ (by scalar_tac)]
    · simp only [spec_ok]; rw [if_neg (by scalar_tac)]; rfl
  have le (p : Prop) [Decidable p] : (if p then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  have := g1 ▸ le _; have := g2 ▸ le _; have := g3 ▸ le _; have := g4 ▸ le _; have := g5 ▸ le _
  step as ⟨x1, y1⟩; step as ⟨x2, y2⟩; step as ⟨x3, y3⟩; step as ⟨x4, y4⟩
  step with a3 as ⟨x5, y5⟩
  have : x5.val ≤ 17 := by have := carries_le row.active.val r.val; rw [y5]; split <;> omega
  step as ⟨x6, y6⟩; step as ⟨x7, y7⟩; step as ⟨x8, y8⟩; step as ⟨x9, y9⟩
  rw [y9, y8, y7, y6, y5, y4, y3, y2, y1, es, vt.1, g1, g2, g3, g4, g5, outs]

variable {τ : Tower} {W m : ℕ}
theorem Shape.get {c : circuit.Circuit} (h : Shape W m c) (i : ℕ) (hi : i < c.wires.val.length) :
    IsWire τ W m c.wires.val[i] (val τ W c.wires.val [i]) := ⟨h.each _ (List.getElem_mem hi), fun k _ => by
      simp only [val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; rw [getElem!_pos c.wires.val i hi]⟩
theorem Shape.max {c : circuit.Circuit} (h : Shape W m c) : 8 * c.words.val ≤ Usize.max := by have := h.words; have := h.small; scalar_tac
theorem nth_lt (w : List ℕ) (i : ℕ) (h : i < w.length) : nth w i = [w[i]] := by rw [nth, List.drop_eq_getElem_cons h]; rfl
theorem take_two (w : List ℕ) (i : ℕ) : w.take (i + 2) = w.take i ++ nth w i ++ nth w (i + 1) := by
  rw [show i + 2 = i + 1 + 1 from rfl, List.take_add, List.take_add]; rfl

variable {c : circuit.Circuit} (h : Shape W m c) {a n : ℕ} (ha : c.row.active.val = a ∧ 1 ≤ a ∧ a ≤ 17) (hn : c.row.chain.val = n ∧ n ≤ 21)
include h ha hn in
theorem column_spec (l : Usize) (hl : l.val < 13) (hw : ∀ i ∈ colList a n l.val, i < c.wires.length) (out : alloc.vec.Vec circuit.Output) (L : List Out)
    (ho : List.Forall₂ (IsOut τ W m c.wires.val) out.val L) (hL : L.length ≤ 200) : circuit.Circuit.column c l out ⦃ c' v =>
      List.Forall₂ (IsOut τ W m c.wires.val) v.val (L ++ column a n l.val ((colList a n l.val).length / 2)) ∧
      ∃ u y, c' = { c with wires := y } ∧ y.val = c.wires.val.set (239 + l.val) u ∧ IsWire τ W m u (val τ W c.wires.val (colList a n l.val)) ⦄ := by
  obtain ⟨rfl, a1, a2⟩ := ha; obtain ⟨rfl, n1⟩ := hn
  have cnt := h.count; have big := @usize_big
  unfold circuit.Circuit.column
  simp only [chain_eq, w_eq, score_bits, bind_tc_ok]
  step with carries_spec c.row a2 as ⟨o, hoo⟩
  step as ⟨i0, e0⟩; step as ⟨i2, e2⟩; step as ⟨mk, emk⟩; step as ⟨i3, e3⟩; step as ⟨ca, eca⟩
  have vm : mk.val = maskAt c.row.chain.val := by rw [maskAt]; omega
  have vc : ca.val = carryAt c.row.active.val c.row.chain.val := by rw [carryAt]; omega
  have l0 : circuit.Circuit.column_loop0 ⟨0#usize, l⟩ o ca ⦃ s => s.val = ca.val + below c.row.active.val l.val ⦄ := by
    unfold circuit.Circuit.column_loop0
    refine index_loop _ (fun k (s : Usize) => s.val = ca.val + below c.row.active.val k) _ _ _ _ (by simp) (by simp [below]) ?_ ?_
    · intro i it it' s hi e hs
      simp only [circuit.Circuit.column_loop0.body, e, bind_tc_ok]
      step with carry_at o hoo i (by omega) as ⟨x, hx⟩
      have := below_small a2 (show i.val + 1 ≤ 13 by omega); rw [below_succ] at this
      step as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [below_succ]; omega⟩
    · intro it it' s e hs
      simp only [circuit.Circuit.column_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, hs⟩
  step with l0 as ⟨cb, ecb⟩
  have bs := below_small a2 (show l.val + 1 ≤ 13 by omega); rw [below_succ] at bs
  have l1 : circuit.Circuit.column_loop1 ⟨0#usize, c.row.active⟩ l mk (alloc.vec.Vec.new Usize) ⦃ v =>
      nats v.val = (List.range c.row.active.val).map (mk.val + 13 * · + l.val) ⦄ := by
    unfold circuit.Circuit.column_loop1
    refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range k).map (mk.val + 13 * · + l.val)) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' v hi e hs
      have : v.val.length = i.val := by simpa [nats] using congrArg List.length hs
      simp only [circuit.Circuit.column_loop1.body, e, bind_tc_ok, score_bits]
      step as ⟨x, hx⟩; step as ⟨y, hy⟩; step as ⟨z, hz⟩; step as ⟨u, hu⟩
      exact ⟨_, rfl, by rw [hu, List.range_succ, List.map_append, ← hs]; simp [nats]; omega⟩
    · intro it it' v e hs
      simp only [circuit.Circuit.column_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, hs⟩
  step with l1 as ⟨v1, ev1⟩
  step with carry_at o hoo l hl as ⟨ol, eol⟩
  have l2 : circuit.Circuit.column_loop2 ⟨0#usize, ol⟩ cb v1 ⦃ v => nats v.val = nats v1.val ++ (List.range ol.val).map (cb.val + ·) ⦄ := by
    have : v1.val.length = c.row.active.val := by simpa [nats] using congrArg List.length ev1
    unfold circuit.Circuit.column_loop2
    refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = nats v1.val ++ (List.range k).map (cb.val + ·)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' v hi e hs
      have : v.val.length = v1.val.length + i.val := by simpa [nats] using congrArg List.length hs
      simp only [circuit.Circuit.column_loop2.body, e, bind_tc_ok]
      step as ⟨x, hx⟩; step as ⟨u, hu⟩
      exact ⟨_, rfl, by rw [hu, List.range_succ, List.map_append, ← List.append_assoc, ← hs]; simp [nats]; omega⟩
    · intro it it' v e hs
      simp only [circuit.Circuit.column_loop2.body, e, bind_tc_ok]
      exact ⟨_, rfl, hs⟩
  step with l2 as ⟨li, eli⟩
  generalize hw0 : colList c.row.active.val c.row.chain.val l.val = w at hw ⊢
  have ew : nats li.val = w := by rw [eli, ev1, ← hw0, colList, vm, eol, ecb, vc]
  have lw : li.val.length = w.length := by simpa [nats] using congrArg List.length ew
  have lw' : w.length = c.row.active.val + ol.val := by rw [← hw0, colList, eol]; simp
  have pick (i : ℕ) (hi : i < li.val.length) : ∃ hj : li.val[i].val < c.wires.val.length,
      IsWire τ W m c.wires.val[li.val[i].val] (val τ W c.wires.val (nth w i)) := by
    have ej : li.val[i].val = w[i]'(lw ▸ hi) := by simp only [← ew, nats, List.getElem_map]
    have := hw _ (List.getElem_mem (lw ▸ hi))
    exact ⟨ej ▸ this, by rw [nth_lt w _ (lw ▸ hi), show [w[i]'(lw ▸ hi)] = [li.val[i].val] by rw [ej]]; exact h.get _ _⟩
  step as ⟨j0, hj0⟩
  obtain ⟨p0, hx0⟩ := pick 0 (by omega)
  subst hj0
  step as ⟨x0, ex0⟩
  rw [show nth w 0 = w.take (2 * 0 + 1) from rfl] at hx0
  replace hx0 : IsWire τ W m x0 (val τ W c.wires.val (w.take (2 * 0 + 1))) := ex0 ▸ hx0
  step with copy_spec as ⟨u0, hu0⟩
  step with zero_spec τ (n := m) c.words h.max as ⟨z, hz⟩
  rw [h.words] at hz
  step as ⟨half, eh⟩
  have l3 : circuit.Circuit.column_loop3 ⟨0#usize, half⟩ c.wires l out o cb li u0 z ⦃ v u => List.Forall₂ (IsOut τ W m c.wires.val) v.val
      (L ++ column c.row.active.val c.row.chain.val l.val half.val) ∧ IsWire τ W m u (val τ W c.wires.val (w.take (2 * half.val + 1))) ⦄ := by
    unfold circuit.Circuit.column_loop3
    refine index_loop _ (fun k (s : alloc.vec.Vec circuit.Output × small.Wire) => List.Forall₂ (IsOut τ W m c.wires.val) s.1.val
      (L ++ column c.row.active.val c.row.chain.val l.val k) ∧ IsWire τ W m s.2 (val τ W c.wires.val (w.take (2 * k + 1)))) _ _ _ _ (by simp)
      ⟨by simpa [column] using ho, hu0 ▸ hx0⟩ ?_ ?_
    · rintro j it it' ⟨v, u⟩ hj e ⟨h1, h2⟩
      have hj : j.val < w.length / 2 := by simpa [eh, lw] using hj
      simp only [circuit.Circuit.column_loop3.body, e, bind_tc_ok, score_bits, lift]
      step as ⟨i, ei⟩; step as ⟨i1, ei1⟩
      step as ⟨j1, hj1⟩
      obtain ⟨p1, hx⟩ := pick i1.val (by omega)
      subst hj1
      step as ⟨x, ex⟩
      replace hx : IsWire τ W m x (val τ W c.wires.val (nth w i1.val)) := ex ▸ hx
      step as ⟨i3, ei3⟩; step as ⟨i4, ei4⟩
      refine spec_bind (Pₘ := fun y => IsWire τ W m y (val τ W c.wires.val (nth w (2 * j.val + 2)))) (by
        split
        · step as ⟨i6, e6⟩; step as ⟨i7, e7⟩
          step as ⟨j2, hj2⟩
          obtain ⟨p2, hy⟩ := pick i7.val (by scalar_tac)
          subst hj2
          step as ⟨y, ey⟩
          rw [ey, ← e6, ← e7]; exact hy
        · simp only [spec_ok]; rw [nth, List.drop_eq_nil_of_le (by scalar_tac)]; exact hz) fun y hy => ?_
      rw [show i1.val = 2 * j.val + 1 by omega] at hx
      step as ⟨i6, e6⟩
      have len : v.val.length ≤ 217 := by
        have := carries_le c.row.active.val l.val
        rw [h1.length_eq, List.length_append, column]; split <;> simp <;> omega
      refine spec_bind (Pₘ := fun v' => List.Forall₂ (IsOut τ W m c.wires.val) v'.val
            (L ++ column c.row.active.val c.row.chain.val l.val (j.val + 1))) (by
        split
        · step with plus_spec τ h.room h2 hy as ⟨p1, q1⟩
          step with plus_spec τ h.room hx hy as ⟨p2, q2⟩
          step with copy_spec as ⟨p3, q3⟩
          step with carry_at o hoo l hl as ⟨i7, e7⟩
          step as ⟨i8, e8⟩; step as ⟨i9, e9⟩
          step as ⟨v', hv'⟩
          have c13 : l.val + 1 < 13 := by scalar_tac
          simp only [column, if_pos c13, hw0] at h1 ⊢
          rw [hv', List.range_succ, List.map_append, ← List.append_assoc]
          refine List.rel_append h1 (.cons ⟨.cons ⟨?_, ?_⟩ .nil, q3 ▸ hy, ?_⟩ .nil)
          · dsimp only; rw [val_append]; exact q1
          · dsimp only; rw [val_append]; exact q2
          · show some i9.val = _; rw [e9, e8, e7, ecb, vc]
        · have c13 : ¬ l.val + 1 < 13 := by scalar_tac
          simp only [spec_ok]; simpa only [column, if_neg c13] using h1) fun v' hv' => ?_
      step with add_spec τ h.room h2 hx as ⟨u1, g1⟩
      step with add_spec τ h.room g1 hy as ⟨u2, g2⟩
      refine ⟨_, rfl, hv', ?_⟩
      rw [show 2 * (j.val + 1) + 1 = 2 * j.val + 1 + 2 by ring, take_two, val_append, val_append]; exact g2
    · rintro it it' ⟨v, u⟩ e hs
      simp only [circuit.Circuit.column_loop3.body, e, bind_tc_ok]
      exact ⟨_, rfl, hs⟩
  step with l3 as ⟨v, u, g1, g2⟩
  step as ⟨i9, e9⟩
  step as ⟨old, back, _, hb⟩
  have eh' : half.val = w.length / 2 := by simpa [lw] using eh
  refine ⟨eh' ▸ g1, u, _, rfl, by rw [hb, alloc.vec.Vec.set_val_eq, e9], ?_⟩
  rwa [List.take_of_length_le (by omega)] at g2
end Cc

end Refine.Pingo.Eng
