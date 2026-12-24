import Refine.SeedEngine.Proof.Lam.StarParts
/-! # The inner loops of a star -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

abbrev Rows (W : Type) := alloc.vec.Vec (Array W 256#usize)
abbrev Eights (W : Type) := alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)
abbrev Longs (W : Type) := alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)

section
variable {B : ℕ} (hw : ∀ a, I.wide a ⦃ r => w64 R r = φ a ∧ r.val < B ⦄)
include hw
theorem write_spec (out : Slice U64) (k : Usize) (row : Array W 256#usize) (h : k.val + 256 ≤ out.val.length) (ho : ∀ u ∈ out.val, u.val < B) :
    lam.write I out k row ⦃ r => r.val.length = out.val.length ∧ (∀ u ∈ r.val, u.val < B) ∧
      ∀ j, rd (w64 R) r.val j = if k.val ≤ j ∧ j < k.val + 256 then cell φ (j - k.val) row else rd (w64 R) out.val j ⦄ := by
  unfold lam.write lam.write_loop
  refine index_loop _ (fun i (r : Slice U64) => r.val.length = out.val.length ∧ (∀ u ∈ r.val, u.val < B) ∧
      ∀ j, rd (w64 R) r.val j = if k.val ≤ j ∧ j < k.val + i then cell φ (j - k.val) row else rd (w64 R) out.val j) _ _ _ _ (by simp)
    ⟨rfl, ho, fun j => by rw [if_neg (by scalar_tac)]⟩ ?_ ?_
  · rintro a it it' t ha e ⟨hl, hb, ht⟩
    have ha : a.val < 256 := ha
    have := out.property
    simp only [lam.write_loop.body, e, bind_tc_ok]
    step with get_array φ as ⟨v, hv⟩
    refine spec_bind (hw v) fun w ⟨ew, bw⟩ => ?_
    step as ⟨i, ei⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, hl], fun u hu => ?_, fun j => ?_⟩
    · rw [hy, Slice.set_val_eq] at hu
      exact (List.mem_or_eq_of_mem_set hu).elim (hb u) fun q => q ▸ bw
    · rw [hy, Slice.set_val_eq, rd_set, ht, ew, hv, cell]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
  · rintro it it' t e h
    simp only [lam.write_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem write_rows (m count g : Usize) (out : alloc.vec.Vec U64) (rows : Rows W) (ho : out.val.length = m.val * count.val)
    (hb : ∀ u ∈ out.val, u.val < B) (hr : m.val ≤ rows.val.length) (hg : 256 * g.val + 256 ≤ count.val) :
    lam.star_on_loop1_loop1 I ⟨0#usize, m⟩ count out rows g ⦃ r => r.val.length = out.val.length ∧ (∀ u ∈ r.val, u.val < B) ∧
      ∀ c < m.val, ∀ i < count.val, rd (w64 R) r.val (c * count.val + i) =
        if i / 256 = g.val then rd (cell φ (i % 256)) rows.val c else rd (w64 R) out.val (c * count.val + i) ⦄ := by
  unfold lam.star_on_loop1_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = out.val.length ∧ (∀ u ∈ r.val, u.val < B) ∧
      ∀ c < m.val, ∀ i < count.val, rd (w64 R) r.val (c * count.val + i) =
        if c < k ∧ i / 256 = g.val then rd (cell φ (i % 256)) rows.val c else rd (w64 R) out.val (c * count.val + i)) _ _ _ _ (by simp)
    ⟨rfl, hb, fun c _ i _ => by simp⟩ ?_ ?_
  · rintro c it it' t hc e ⟨hl, hb, ht⟩
    simp only [lam.star_on_loop1_loop1.body, e, bind_tc_ok]
    have b1 : (c.val + 1) * count.val ≤ m.val * count.val := Nat.mul_le_mul_right _ hc
    have b2 : (c.val + 1) * count.val = c.val * count.val + count.val := Nat.succ_mul ..
    have := out.property
    step with lend_vec as ⟨s, back, es, eb⟩
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨p, hp⟩
    refine spec_bind (write_spec hw s i2 p (by rw [es]; omega) (es ▸ hb)) fun y ⟨ly, by', hy⟩ =>
      (spec_ok _).2 ⟨_, rfl, by rw [eb, ly, es, hl], eb y ▸ by', fun c' hc' i hi => ?_⟩
    rw [eb, hy, es, ht c' hc' i hi]
    by_cases q : c' = c.val
    · subst q
      split
      · rw [if_pos (by omega), hp, rd_get (φ := cell φ _)]
        congr 2; omega
      · rw [if_neg (by omega), if_neg (by omega)]
    · have := block_apart hi q
      rw [if_neg (by omega)]
      exact if_congr (by omega) rfl rfl
  · rintro it it' t e ⟨hl, hb, ht⟩
    simp only [lam.star_on_loop1_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl, hb, fun c hc i hi => by simpa [hc] using ht c hc i hi⟩
end

section
variable (L : Laws I φ)
include L
theorem turn_all (m n side total : Usize) (s : Slice U64) (right : Eights W) (rows : Rows W) (hm : Degree m.val) (hs : side.val = 8 / m.val)
    (ht : total.val = n.val * m.val) (ls : s.val.length = m.val * (256 * n.val)) (lr : n.val ≤ right.val.length * side.val)
    (hr : ∀ k j a, rd (cell (cell φ j) a) right.val k = 0) (lw : 0 < rows.val.length) :
    lam.star_on_loop0 I ⟨0#usize, total⟩ m s n side right rows ⦃ r w => r.val.length = right.val.length ∧ w.val.length = rows.val.length ∧
      Holds φ m.val n.val (fun d l b => rd (w64 R) s.val (d * (256 * n.val) + (256 * l + b))) r.val ⦄ := by
  unfold lam.star_on_loop0 Holds
  rw [← hs]
  have m0 : 0 < m.val ∧ m.val ≤ 8 ∧ 0 < side.val ∧ side.val * m.val = 8 := by rcases hm with q | q | q <;> simp [hs, q]
  refine index_loop _ (fun i (r : Eights W × Rows W) => r.1.val.length = right.val.length ∧ r.2.val.length = rows.val.length ∧
    ∀ k, ∀ j < 8, ∀ a, rd (cell (cell φ j) a) r.1.val k = if side.val * k + j / m.val < n.val ∧ j % m.val * n.val + (side.val * k + j / m.val) < i then
      turn (fun b => rd (w64 R) s.val (j % m.val * (256 * n.val) + (256 * (side.val * k + j / m.val) + b))) a else 0) _ _ _ _ (by simp)
    ⟨rfl, rfl, fun k j _ a => by rw [hr, if_neg (by simp)]⟩ ?_ ?_
  · rintro i it it' ⟨rt, rw'⟩ hi e ⟨l1, l2, h⟩
    dsimp only at l1 l2 h
    have n0 : 0 < n.val := Nat.pos_of_ne_zero fun q => by simp [ht, q] at hi
    have b0 : i.val / n.val < m.val := Nat.div_lt_of_lt_mul (by omega)
    have b1 := Nat.mod_lt i.val n0
    have b2 := Nat.div_add_mod i.val n.val
    have b3 : i.val % n.val / side.val < right.val.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have b4 : (i.val % n.val % side.val + 1) * m.val ≤ 8 := m0.2.2.2 ▸ Nat.mul_le_mul_right _ (Nat.mod_lt _ m0.2.2.1)
    have b5 : 256 * i.val + 256 ≤ s.val.length := by rw [ls, Nat.mul_left_comm, Nat.mul_comm m.val]; omega
    rw [Nat.succ_mul] at b4
    simp only [lam.star_on_loop0.body, e, bind_tc_ok]
    step as ⟨d, ed⟩
    step as ⟨l, el⟩
    step as ⟨p, back, ep, eb⟩
    step with turned_spec L as ⟨q, hq⟩
    step as ⟨i1, e1⟩
    step as ⟨u, back', eu, eb'⟩
    step as ⟨i2, e2⟩
    rw [← el, ← e2] at b4
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have lb : (back q).val.length = rows.val.length := by simp [eb, l2]
    step as ⟨q', hq'⟩
    have : q' = q := by simp [hq', eb]
    subst this
    step with put_spec (φ := φ) as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [eb', l1], lb, fun k j hj a => ?_⟩
    have key := lane_iff (l := l.val) (k := k) hm hs hj (ed ▸ b0 : d.val < m.val)
    rw [← e2, ← e3, ← e4, ← e1] at key
    dsimp only
    rw [eb', alloc.vec.Vec.set_val_eq, rd_set]
    by_cases c : side.val * k + j / m.val = l.val ∧ j % m.val = d.val
    · have c' := key.2 c
      rw [if_pos ⟨c'.1, by rw [l1, e1, el]; exact b3⟩, cell, hy j hj, if_pos c'.2, hq, c.1, c.2, if_pos ⟨by omega, by rw [ed, el, Nat.mul_comm]; omega⟩]
      congr 1; funext b; congr 1
      rw [ed, el, Nat.mul_left_comm, Nat.mul_comm _ n.val]; omega
    · have same : (side.val * k + j / m.val < n.val ∧ j % m.val * n.val + (side.val * k + j / m.val) < i.val + 1) ↔
          (side.val * k + j / m.val < n.val ∧ j % m.val * n.val + (side.val * k + j / m.val) < i.val) := by
        refine and_congr_right fun q1 => ⟨fun q2 => Nat.lt_of_le_of_ne (by omega) fun q3 => c ?_, fun q2 => by omega⟩
        rw [ed, el, ← q3, Nat.mul_comm (j % m.val), Nat.mul_add_mod, Nat.mul_add_div n0, Nat.mod_eq_of_lt q1, Nat.div_eq_of_lt q1]
        exact ⟨rfl, rfl⟩
      rw [if_congr same rfl rfl, ← h k j hj a]
      split
      · rename_i q1
        rw [cell, hy j hj, if_neg fun q2 => c (key.1 ⟨q1.1, q2⟩), q1.1, ← rd_get (φ := cell (cell φ j) a) q1.2, eu]; rfl
      · rfl
  · rintro it it' ⟨rt, rw'⟩ e ⟨l1, l2, h⟩
    simp only [lam.star_on_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l1, l2, fun k j hj a => ?_⟩
    rw [h k j hj a]
    refine if_congr (and_iff_left_of_imp fun q => ?_) rfl rfl
    have : (j % m.val + 1) * n.val ≤ m.val * n.val := Nat.mul_le_mul_right _ (Nat.mod_lt _ m0.1)
    rw [Nat.succ_mul, Nat.mul_comm m.val] at this
    omega
theorem meet_all (z : R) (m n count g : Usize) (v : Slice U64) (room : lam.eight.Room W) (right left : Eights W) (sum : Longs W) (rows : Rows W)
    {S : ℕ → ℕ → ℕ → R} (hm : Degree m.val) (lv : v.val.length = m.val * (n.val * count.val)) (hg : 256 * g.val + 256 ≤ count.val)
    (hr : Roomy room) (ll : left.val.length = 1) (ls : sum.val.length = 1) (lw : rows.val.length = 2 * m.val - 1)
    (hc : ∀ k < right.val.length, 8 / m.val * k < n.val) (hc' : n.val ≤ right.val.length * (8 / m.val)) (hS : Holds φ m.val n.val S right.val) :
    lam.star_on_loop1_loop0 I ⟨0#usize, m⟩ m v n count room right left sum rows g ⦃ r => Roomy r.1 ∧ r.2.1.val.length = 1 ∧
      r.2.2.1.val.length = 1 ∧ r.2.2.2.val.length = 2 * m.val - 1 ∧ ∀ a < 256, sm z (2 * m.val - 1) (rd (cell φ a) r.2.2.2.val) =
        sm z (2 * m.val - 1) (rd (cell φ a) rows.val) + ∑ c ∈ range m.val, ∑ d ∈ range m.val, ∑ l ∈ range n.val,
          meets (fun i => rd (w64 R) v.val (c * (n.val * count.val) + (256 * (n.val * g.val + l) + i))) (S d l) a * z ^ (c + d) ⦄ := by
  unfold lam.star_on_loop1_loop0
  have m0 : 0 < m.val ∧ m.val ≤ 8 ∧ 8 / m.val * m.val = 8 := by rcases hm with q | q | q <;> simp [q]
  refine index_loop _ (fun k (r : lam.eight.Room W × Eights W × Longs W × Rows W) => Roomy r.1 ∧ r.2.1.val.length = 1 ∧
      r.2.2.1.val.length = 1 ∧ r.2.2.2.val.length = 2 * m.val - 1 ∧ ∀ a < 256, sm z (2 * m.val - 1) (rd (cell φ a) r.2.2.2.val) =
        sm z (2 * m.val - 1) (rd (cell φ a) rows.val) + ∑ c ∈ range k, ∑ d ∈ range m.val, ∑ l ∈ range n.val,
          meets (fun i => rd (w64 R) v.val (c * (n.val * count.val) + (256 * (n.val * g.val + l) + i))) (S d l) a * z ^ (c + d))
    _ _ _ _ (by simp) ⟨hr, ll, ls, lw, fun a _ => by simp⟩ ?_ ?_
  · rintro c it it' ⟨rm, lf, sm', rw'⟩ hc0 e ⟨hr, ll, ls, lw, h⟩
    dsimp only at hr ll ls lw h
    have := v.property
    have b1 : (c.val + 1) * (n.val * count.val) ≤ m.val * (n.val * count.val) := Nat.mul_le_mul_right _ hc0
    have b2 : n.val * (256 * g.val + 256) ≤ n.val * count.val := Nat.mul_le_mul_left _ hg
    have b3 : n.val * (256 * g.val + 256) = 256 * n.val * g.val + 256 * n.val := by ring
    have b4 : 256 * n.val * g.val = 256 * (n.val * g.val) := Nat.mul_assoc ..
    have b0 : n.val * count.val ≤ v.val.length := lv ▸ Nat.le_mul_of_pos_left _ m0.1
    rw [Nat.succ_mul, Nat.mul_comm c.val] at b1
    simp only [lam.star_on_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨i0, e0⟩
    rw [← lv, ← e0] at b1
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [← e2] at b3 b4
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have b5 : i4.val + i2.val ≤ v.val.length := by omega
    step as ⟨s, hs, _⟩
    step as ⟨i5, e5⟩
    have b6 : i5.val ≤ s.val.length := by rw [hs, List.length_drop]; omega
    step as ⟨u, hu, lu⟩
    step as ⟨p, back, _, eb⟩
    step as ⟨q, back', _, eb'⟩
    refine spec_bind (meet_spec L p u right.deref m q rm hr hm (n := n.val) (S := S) (by scalar_tac) (by simpa using hc) (by simpa using hS)) ?_
    rintro ⟨p', q', rm'⟩ ⟨hr', hp⟩
    step with lend_vec as ⟨s2, back2, es2, eb2⟩
    have lb : (back p').val.length = 1 := by simp [eb, ls]
    step as ⟨p2, hp2⟩
    have : p2 = p' := by simp [hp2, eb]
    subst this
    refine spec_bind (gather_spec L z s2 p2 c m m0.1 (by rw [es2]; omega)) fun y ⟨ly, hy⟩ =>
      (spec_ok _).2 ⟨_, rfl, hr', by simp [eb', ll], lb, by dsimp only; rw [eb2, ly, es2, lw], fun a ha => ?_⟩
    rw [es2, lw] at hy
    dsimp only
    rw [eb2, hy a ha, h a ha, sum_range_succ _ c.val, add_assoc, ← sum_lanes m0.2.2 hc']
    congr 2
    refine sum_congr rfl fun j hj => ?_
    rw [hp j (mem_range.1 hj) a ha, deref_val, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    split
    · rename_i q1
      congr 1
      refine sum_congr rfl fun b _ => ?_
      have := Nat.mod_lt (b + a) (show 0 < 256 by norm_num)
      dsimp only
      generalize 8 / m.val * k + j / m.val = l at q1 ⊢
      rw [hu, rd_slice, if_pos (show 256 * l + (b + a) % 256 < i5.val - 0 by omega), hs, rd_drop, ← e0, Nat.mul_comm c.val]
      congr 3; omega
    · rw [zero_mul]
  · rintro it it' ⟨rm, lf, sm', rw'⟩ e h
    simp only [lam.star_on_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end

end Refine.SeedEngine.Polys
