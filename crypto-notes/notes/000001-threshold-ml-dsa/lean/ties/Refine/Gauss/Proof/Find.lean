import Refine.Gauss.Proof.Base
/-! # The index and the entry of the table at it -/
set_option linter.unusedSimpArgs false
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Finset Rust Rime.Lemmas.Sampler

theorem split_spec (cells : Array Four 256#usize) (n : Usize) (x : Four) (hn : n.val ≤ 128) :
    sampler.split cells n x ⦃ r => ∀ c < n.val, ∀ z, fb r.val[c]! z = (fb cells.val[c]! z && !fb x z) ∧
      fb r.val[c + n.val]! z = (fb cells.val[c]! z && fb x z) ⦄ := by
  unfold sampler.split sampler.split_loop
  refine range_loop _ n.val (fun i r => (∀ c < i, ∀ z, fb r.val[c]! z = (fb cells.val[c]! z && !fb x z) ∧
    fb r.val[c + n.val]! z = (fb cells.val[c]! z && fb x z)) ∧ ∀ c, i ≤ c → c < n.val → r.val[c]! = cells.val[c]!)
    _ _ cells rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨h, k⟩
    simp only [sampler.split_loop.body, e, bind_tc_ok]
    step with at_spec as ⟨a, ha⟩
    step as ⟨a1, h1⟩
    step as ⟨j, hj⟩
    step with put_spec as ⟨s1, hs1⟩
    step with at_spec as ⟨a2, h2⟩
    step as ⟨a3, h3⟩
    step as ⟨a4, h4⟩
    step with put_spec as ⟨s2, hs2⟩
    have ea : a = cells.val[i.val]! := ha.trans (k _ le_rfl hi)
    have e2 : a2 = cells.val[i.val]! := by rw [h2, hs1, if_neg (by omega)]; exact k _ le_rfl hi
    refine ⟨_, rfl, fun c hc z => ?_, fun c hc hc' => ?_⟩
    · simp only [hs2, hs1, hj]
      by_cases ec : c = i.val
      · subst ec
        rw [if_pos rfl, if_neg (by omega), if_pos rfl, h4, h3, h1, ea, e2]; exact ⟨rfl, rfl⟩
      · rw [if_neg ec, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact h c (by omega) z
    · rw [hs2, hs1, hj, if_neg (by omega), if_neg (by omega)]; exact k c (by omega) hc'
  · rintro it s e h
    simp only [sampler.split_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h.1⟩

theorem find_spec (planes : Planes) (L g : Usize) (cells : Array Four 256#usize) (hL : L.val ≤ 60) (hg : g.val + 3 < L.val) :
    sampler.find planes L g cells
      ⦃ r => ∀ c < 256, ∀ z : Col, fb r.val[c]! z = decide (index L.val (plane planes z.2) (g.val + z.1) = c) ⦄ := by
  unfold sampler.find
  step with put_spec as ⟨a, ha⟩
  unfold sampler.find_loop
  refine range_loop _ 8 (fun t (s : Array Four 256#usize × Usize) => s.2.val = 2 ^ t ∧ ∀ c < 2 ^ t, ∀ z : Col,
    fb s.1.val[c]! z = decide (num (fun t => plane planes z.2 (L.val * t + (g.val + z.1))) t = c))
    _ _ (a, 1#usize) rfl (by simp) ⟨rfl, fun c hc z => ?start⟩ ?_ ?_
  case start =>
    obtain rfl : c = 0 := by simpa using hc
    dsimp only
    rw [ha, if_pos rfl, fb_ones]; simp
  · rintro t it it' ⟨s, n⟩ ht e ⟨hn, h⟩
    dsimp only at hn h
    have hp : 2 ^ t.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hm : L.val * t.val ≤ 60 * 7 := Nat.mul_le_mul hL (by omega)
    simp only [sampler.find_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨x, hx⟩
    refine spec_bind (split_spec s n x (by omega)) fun s1 hs1 => ?_
    step as ⟨n1, hn1⟩
    refine ⟨_, rfl, by dsimp only; rw [hn1, hn, pow_succ], fun c hc z => ?_⟩
    dsimp only
    have ex : fb x z = plane planes z.2 (L.val * t.val + (g.val + z.1)) := by
      rw [hx, hi1, hi]; congr 1; simp; omega
    have hl := num_lt (fun t => plane planes z.2 (L.val * t + (g.val + z.1))) t.val
    rw [num_succ, ← ex]
    rw [pow_succ] at hc
    by_cases lo : c < 2 ^ t.val
    · rw [(hs1 c (by omega) z).1, h c lo]
      cases fb x z <;> simp
      omega
    · obtain ⟨c, rfl⟩ : ∃ d, c = d + n.val := ⟨c - n.val, by omega⟩
      rw [(hs1 c (by omega) z).2, h c (by omega), hn]
      cases fb x z <;> simp
      omega
  · rintro it ⟨s, n⟩ e h
    simp only [sampler.find_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun c hc z => by rw [h.2 c hc z, index, bitsNat_eq]⟩

theorem unions_spec (a b c d : Four) : sampler.unions a b c d ⦃ r => ∀ s < 16, ∀ z, fb r.val[s]! z =
    (s.testBit 0 && fb a z || s.testBit 1 && fb b z || s.testBit 2 && fb c z || s.testBit 3 && fb d z) ⦄ := by
  unfold sampler.unions
  step as ⟨ab, h0⟩
  step as ⟨cd, h1⟩
  step as ⟨a1, h2⟩
  step as ⟨a2, h3⟩
  step as ⟨a3, h4⟩
  step as ⟨a4, h5⟩
  step as ⟨a5, h6⟩
  step as ⟨a6, h7⟩
  step as ⟨a7, h8⟩
  step as ⟨a8, h9⟩
  step as ⟨a9, h10⟩
  intro s hs z
  rw [Array.make_val]
  interval_cases s <;>
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, fb_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] <;>
    cases fb a z <;> cases fb b z <;> cases fb c z <;> cases fb d z <;> decide

theorem join_spec (cells : Array Four 256#usize) (sets : Array (Array Four 16#usize) 64#usize) (idx : Col → ℕ)
    (hi : ∀ z, idx z < 256) (h : ∀ c < 256, ∀ z, fb cells.val[c]! z = decide (idx z = c)) :
    sampler.join cells sets ⦃ r => ∀ k < 64, ∀ s < 16, ∀ z,
      fb (r.val[k]!).val[s]! z = (decide (idx z / 4 = k) && s.testBit (idx z % 4)) ⦄ := by
  unfold sampler.join sampler.join_loop
  refine range_loop _ 64 (fun i (r : Array (Array Four 16#usize) 64#usize) => ∀ k < i, ∀ s < 16, ∀ z,
    fb (r.val[k]!).val[s]! z = (decide (idx z / 4 = k) && s.testBit (idx z % 4))) _ _ sets rfl (by simp) (by simp) ?_ ?_
  · rintro k it it' r hk e hr
    simp only [sampler.join_loop.body, e, bind_tc_ok]
    step as ⟨i, e0⟩
    step with at_spec as ⟨a, ha⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with at_spec as ⟨b, hb⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with at_spec as ⟨c, hc⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step with at_spec as ⟨d, hd⟩
    refine spec_bind (unions_spec a b c d) fun u hu => ?_
    step with put_spec as ⟨r1, hr1⟩
    refine ⟨_, rfl, fun j hj s hs z => ?_⟩
    rw [hr1]
    split_ifs with ej
    · subst ej
      rw [hu s hs, ha, hb, hc, hd, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), e0, e2, e4, e6, e1, e3, e5]
      by_cases q : idx z / 4 = k.val
      · have : idx z = 4 * k.val ∨ idx z = 4 * k.val + 1 ∨ idx z = 4 * k.val + 2 ∨ idx z = 4 * k.val + 3 := by omega
        rcases this with t | t | t | t <;> rw [t] <;> simp [Nat.add_mod, Nat.mul_add_div]
      · rw [decide_eq_false q, decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
          decide_eq_false (by omega)]
        simp
    · exact hr j (by omega) s hs z
  · rintro it r e hr
    simp only [sampler.join_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hr⟩

theorem slice_at {T : Type} [Inhabited T] (l : List T) (a k : ℕ) (hk : k < 8) : (l.slice a (a + 8))[k]! = l[a + k]! := by
  simp [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, hk]
theorem pick_eight_spec (sets : Array (Array Four 16#usize) 64#usize) (row : Array U8 64#usize) (a : Usize) (idx : Col → ℕ)
    (ha : a.val + 8 ≤ 64)
    (h : ∀ k < 64, ∀ s < 16, ∀ z, fb (sets.val[k]!).val[s]! z = (decide (idx z / 4 = k) && s.testBit (idx z % 4))) :
    sampler.pick_eight sets row a ⦃ r => ∀ z, fb r z = (decide (a.val ≤ idx z / 4 ∧ idx z / 4 < a.val + 8) &&
      ((row.val[idx z / 4]!).val % 16).testBit (idx z % 4)) ⦄ := by
  unfold sampler.pick_eight
  step as ⟨i, hi⟩
  step as ⟨u, hu, lu⟩
  step as ⟨j, hj⟩
  step as ⟨v, hv, lv⟩
  rw [hi] at hu lu
  rw [hj] at hv lv
  rw [Array.val_to_slice] at hu hv
  have lu : u.val.length = 8 := by simpa using lu
  have lv : v.val.length = 8 := by simpa using lv
  unfold sampler.pick_eight_loop
  refine range_loop _ 8 (fun i (r : Four) => ∀ z, fb r z = (decide (a.val ≤ idx z / 4 ∧ idx z / 4 < a.val + i) &&
    ((row.val[idx z / 4]!).val % 16).testBit (idx z % 4))) _ _ _ rfl (by simp) (fun z => by simp) ?_ ?_
  · rintro k it it' x hk e hx
    simp only [sampler.pick_eight_loop.body, e, bind_tc_ok]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    simp only [Std.lift, bind_tc_ok]
    generalize e2 : core.convert.num.FromUsizeU8.from i1 = i2
    have e3 : i2.val = (row.val[a.val + k.val]!).val % 16 := by
      rw [← slice_at _ _ _ hk, ← hv, getElem!_pos v.val k.val (by omega), ← e0, ← e2, core.convert.num.FromUsizeU8.from_val_eq]
      exact e1
    step as ⟨c, hc⟩
    step with at_spec as ⟨a1, ha1⟩
    step as ⟨x1, hx1⟩
    refine ⟨_, rfl, fun z => ?_⟩
    rw [hx1, hx, ha1, hc, ← getElem!_pos u.val k.val (by omega), hu, slice_at _ _ _ hk, h _ (by omega) _ (by omega), e3]
    rcases lt_trichotomy (idx z / 4) (a.val + k.val) with q | q | q
    · simp [q, q.ne, show idx z / 4 < a.val + (k.val + 1) by omega]
    · simp [q]
    · simp [q.ne', q.not_gt, show ¬ idx z / 4 < a.val + (k.val + 1) by omega]
  · rintro it r e hr
    simp only [sampler.pick_eight_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hr⟩
theorem pick_spec (sets : Array (Array Four 16#usize) 64#usize) (row : Array U8 64#usize) (idx : Col → ℕ)
    (hi : ∀ z, idx z < 256)
    (h : ∀ k < 64, ∀ s < 16, ∀ z, fb (sets.val[k]!).val[s]! z = (decide (idx z / 4 = k) && s.testBit (idx z % 4))) :
    sampler.pick sets row ⦃ r => ∀ z, fb r z = ((row.val[idx z / 4]!).val % 16).testBit (idx z % 4) ⦄ := by
  unfold sampler.pick sampler.pick_loop
  refine range_loop _ 8 (fun i (r : Four) => ∀ z, fb r z =
    (decide (idx z / 4 < 8 * i) && ((row.val[idx z / 4]!).val % 16).testBit (idx z % 4))) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro q it it' x hq e hx
    simp only [sampler.pick_loop.body, e, bind_tc_ok]
    step as ⟨i, e0⟩
    subst e0
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2 : i2.val = 8 * i.val := by omega
    refine spec_bind (pick_eight_spec sets row i2 idx (by omega) h) fun y hy => ?_
    step as ⟨x1, hx1⟩
    refine ⟨_, rfl, fun z => ?_⟩
    rw [hx1, hx, hy, e2]
    generalize ((row.val[idx z / 4]!).val % 16).testBit (idx z % 4) = t
    by_cases p : idx z / 4 < 8 * i.val
    · rw [decide_eq_true p, decide_eq_false (by omega), decide_eq_true (by omega)]; simp
    · rw [decide_eq_false p, Bool.false_and, Bool.false_xor]
      exact congrArg (· && _) (decide_eq_decide.2 (by omega))
  · rintro it r e hr
    simp only [sampler.pick_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun z => by rw [hr, decide_eq_true (by have := hi z; omega), Bool.true_and]⟩

theorem look_up_spec (sets : Array (Array Four 16#usize) 64#usize) (w : width.Width) (entry : Array Four 104#usize)
    (B : Blk) (hw : WidthIs w B) (idx : Col → ℕ) (hi : ∀ z, idx z < 256)
    (h : ∀ k < 64, ∀ s < 16, ∀ z, fb (sets.val[k]!).val[s]! z = (decide (idx z / 4 = k) && s.testBit (idx z % 4))) :
    sampler.look_up sets w entry ⦃ r => ∀ b < 104, ∀ z, fb r.val[b]! z = (entryOf B (idx z)).testBit b ⦄ := by
  unfold sampler.look_up sampler.look_up_loop
  have hb : width.ENTRY_BITS.val = 104 := by unfold width.ENTRY_BITS; rfl
  refine range_loop _ 104 (fun i (r : Array Four 104#usize) => ∀ b < i, ∀ z, fb r.val[b]! z = (entryOf B (idx z)).testBit b)
    _ _ entry hb (by simp) (by simp) ?_ ?_
  · rintro b it it' r hb e hr
    simp only [sampler.look_up_loop.body, e, bind_tc_ok]
    step with at_spec as ⟨a, ha⟩
    refine spec_bind (pick_spec sets a idx hi h) fun x hx => ?_
    step with put_spec as ⟨r1, hr1⟩
    refine ⟨_, rfl, fun j hj z => ?_⟩
    rw [hr1]
    split_ifs with ej
    · subst ej; rw [hx, ha, hw.pattern _ hb _ (hi z)]
    · exact hr j (by omega) z
  · rintro it r e hr
    simp only [sampler.look_up_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hr⟩
end Refine.Gauss
