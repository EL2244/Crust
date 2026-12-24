import Refine.Frazil.Proof.Tables.Pure.Lists
/-! # Digits, thresholds of the high part and the terms of a verdict bit -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil
open frazil.tables (Gates Value Terms Table)
variable {B : Type} [Inhabited B] (inst : core.marker.Copy B)

theorem digit_spec (n e i : Usize) (o : alloc.vec.Vec U128) (hn : n.val ≤ 7) (he : e.val = 2 ^ n.val) (hi : i.val < n.val)
    (lo : o.val.length = n.val) (h0 : o.val[i.val]! = 0#u128) : tables.digits_loop0_loop0 ⟨0#usize, e⟩ o i ⦃ r =>
      r.val.length = n.val ∧ Holds r.val[i.val]! (·.testBit i.val) (2 ^ n.val) ∧ ∀ k ≠ i.val, r.val[k]! = o.val[k]! ⦄ := by
  have p : 2 ^ n.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) hn
  have nb := System.Platform.le_numBits
  unfold tables.digits_loop0_loop0
  refine index_loop _ (fun x (r : alloc.vec.Vec U128) => r.val.length = n.val ∧ Holds r.val[i.val]! (·.testBit i.val) x ∧
    ∀ k ≠ i.val, r.val[k]! = o.val[k]!) _ _ _ _ (by simp) ⟨lo, h0 ▸ Holds.zero _, fun _ _ => rfl⟩ ?_ ?_
  · rintro x it it' r hx en ⟨lr, hr, same⟩
    have li : i.val < r.val.length := by omega
    unfold tables.digits_loop0_loop0.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, lift]
    step as ⟨s, hs⟩
    step as ⟨z, hz⟩
    step as ⟨y, back, hy, hb⟩
    have c : (UScalar.cast .U128 (s &&& 1#usize)).val = s.val &&& 1 := by
      have : (s &&& 1#usize).val = s.val &&& 1 := UScalar.val_and _ _
      have l : s.val &&& 1 ≤ 1 := Nat.and_le_right
      scalar_tac
    refine ⟨_, rfl, by simp [hb, lr], ?_, fun k hk => ?_⟩
    · have e : (back (y ||| z)).val[i.val]! = y ||| z := by simp [hb, li]
      rw [e, hy, ← getElem!_pos r.val i.val li]
      exact hr.put (x := s.val) (by omega) (by rw [hz, c]) (by rw [hs, Nat.testBit_shiftRight, Nat.add_zero])
    · rw [← same k hk]
      simp [hb, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]
  · intro it it' r en hr
    unfold tables.digits_loop0_loop0.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, he ▸ hr⟩
@[step] theorem digits_spec (n : Usize) (h : n.val ≤ 7) : tables.digits n ⦃ r => r.val.length = n.val ∧
    ∀ i < n.val, ∀ x, (r.val[i]!).val.testBit x = (x < 2 ^ n.val ∧ x.testBit i) ⦄ := by
  unfold tables.digits
  step as ⟨o, ho⟩
  unfold tables.digits_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U128) => r.val.length = n.val ∧ (∀ i < k, Holds r.val[i]! (·.testBit i) (2 ^ n.val)) ∧
    ∀ i < n.val, k ≤ i → r.val[i]! = 0#u128) _ _ _ _ (by simp) ⟨by simp [ho], by simp, fun i hi _ => by simp [ho, hi]⟩ ?_ ?_
  · rintro i it it' r hi en ⟨lr, done, zero⟩
    unfold tables.digits_loop0.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok]
    step with one_shl n h as ⟨e, he⟩
    step with digit_spec n e i r h he hi lr (zero _ hi le_rfl) as ⟨r', l', now, same⟩
    refine ⟨_, rfl, l', fun k hk => ?_, fun k hk hk' => by rw [same k (by omega), zero k hk (by omega)]⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · rw [same k (by omega)]; exact done k c
    · exact now
  · rintro it it' r en ⟨lr, done, -⟩
    unfold tables.digits_loop0.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, lr, fun i hi x => by rw [done i hi x]; simp⟩
theorem least_bits (g i x : ℕ) (h : g ≤ 128) :
    (((2 ^ 128 - 1) >>> (128 - g) >>> i) <<< i % 2 ^ 128).testBit x = decide (i ≤ x ∧ x < g) := by
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, ← Bool.decide_and]
  exact decide_eq_decide.2 (by omega)
@[step] theorem least_spec (g e : Usize) (h1 : 1 ≤ g.val) (h : g.val ≤ 128) (he : e.val ≤ g.val) : tables.least g e ⦃ r =>
    r.val.map (·.val.testBit) = (List.range' 1 (e.val - 1)).map fun i x => decide (i ≤ x ∧ x < g.val) ⦄ := by
  have m := small_max
  have s : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
  have top : U128.rMax = 2 ^ 128 - 1 := by simp [U128.rMax]
  unfold tables.least tables.least_loop
  refine span_loop stepsSize _ (fun k (o : alloc.vec.Vec U128) => o.val.map (·.val.testBit) =
    (List.range' 1 (k - 1)).map fun i x => decide (i ≤ x ∧ x < g.val)) _ _ _ _ (by simp) ?_ ?_
  · intro i it it' o l1 hi en ho
    have l1 : 1 ≤ i.val := l1
    have lo : o.val.length = i.val - 1 := by simpa using congrArg List.length ho
    unfold tables.least_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨o', ho'⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [ho', List.map_append, ho, show i.val + 1 - 1 = i.val - 1 + 1 by omega, List.range'_concat, List.map_append,
      show 1 + 1 * (i.val - 1) = i.val by omega]
    rw [List.map_singleton, List.map_singleton]
    congr 2
    funext x
    rw [hd, hc, hb, ha, top, s]
    exact least_bits _ _ _ h
  · intro it it' o en ho
    unfold tables.least_loop.body
    simp only [en, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ho.trans ?_⟩
    rw [show max (1#usize).val e.val - 1 = e.val - 1 by simp; omega]
omit [Inhabited B] in
@[step] theorem verdict_spec (hot above : Slice (Value B)) (k j : Usize) (h : hot.val.length ≤ 128) (hk : k.val < hot.val.length)
    (hj : j.val < hot.val.length) (ha : hot.val.length - k.val - 1 ≤ above.val.length) :
    tables.verdict inst hot above k j ⦃ t => form t = verdict hot.val above.val k.val j.val ∧ Short t 128 ⦄ := by
  have m := small_max
  have lh : hot.len.val = hot.val.length := by simp
  unfold tables.verdict
  step with new_spec inst as ⟨t, ht, st⟩
  step as ⟨e, he⟩
  unfold tables.verdict_loop0
  refine spec_bind (fold_loop _ form (fun t i => t.add (hot.val.getD ((j.val + hot.val.length - i) % hot.val.length) (.Fixed false),
    above.val.getD (i - 1) (.Fixed false))) (fun i t => Short t (i - 1)) 1#usize e t (by simp; omega) st ?_ ?_) ?_
  · intro i it it' x l1 hi en sx
    have l1 : 1 ≤ i.val := l1
    unfold tables.verdict_loop0.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    have lc : c.val < hot.val.length := by rw [ec, lh]; exact Nat.mod_lt _ (by omega)
    step as ⟨v, ev⟩
    step as ⟨d, ed⟩
    step as ⟨w, ew⟩
    step with add_spec inst x v w _ sx (by omega) as ⟨y, ey, sy⟩
    refine ⟨_, rfl, ?_, by rwa [show i.val + 1 - 1 = i.val - 1 + 1 by omega]⟩
    rw [ey, ev, ew, ← lh, ← ea, ← eb, ← ec, ← ed, List.getD_eq_getElem _ _ lc, List.getD_eq_getElem]
  · intro it it' x en
    unfold tables.verdict_loop0.body
    simp only [nextOf] at en
    simp [en]
  · rintro t1 ⟨e1, s1⟩
    step as ⟨n, en'⟩
    unfold tables.verdict_loop1
    refine spec_mono (fold_loop _ form (fun t i => t.add (hot.val.getD ((j.val + i) % hot.val.length) (.Fixed false), .Fixed true))
      (fun i t => Short t (e.val - 1 + i)) 0#usize n t1 (by simp) s1 ?_ ?_) ?_
    · intro i it it' x _ hi en sx
      unfold tables.verdict_loop1.body
      simp only [nextOf] at en
      simp only [en, bind_tc_ok]
      step as ⟨a, ea⟩
      step as ⟨c, ec⟩
      have lc : c.val < hot.val.length := by rw [ec, lh]; exact Nat.mod_lt _ (by omega)
      step as ⟨v, ev⟩
      step with add_spec inst x v (.Fixed true) _ sx (by omega) as ⟨y, ey, sy⟩
      refine ⟨_, rfl, ?_, sy⟩
      rw [ey, ev, ← lh, ← ea, ← ec, List.getD_eq_getElem _ _ lc]
    · intro it it' x en
      unfold tables.verdict_loop1.body
      simp only [nextOf] at en
      simp [en]
    · rintro t2 ⟨e2, a, b⟩
      refine ⟨?_, by omega, by omega⟩
      rw [e2, e1, ht, verdict, List.foldl_append, List.foldl_map, List.foldl_map, List.range_eq_range', he, en', lh]
      rfl

end Refine.Frazil.Tables.Proof
