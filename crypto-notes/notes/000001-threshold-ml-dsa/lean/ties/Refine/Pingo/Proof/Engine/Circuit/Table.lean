import Refine.Pingo.Proof.Engine.Circuit.TableBase
/-! # The outputs of a table -/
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
variable {τ : Tower} {W m : ℕ} {c : circuit.Circuit}

theorem thresholds (t : Usize) (ht : t.val < 2) : Array.index_usize coin.THRESHOLDS t ⦃ a => nats a.val = th t.val ⦄ := by
  step as ⟨a, ha⟩
  rw [th, ← tabled.2.2.2.2.2.1, getElem!_pos _ _ (by simpa using ht), List.getElem_map, ha]
theorem alias_table (t : Usize) (ht : t.val < 2) : Array.index_usize coin.ALIASES t ⦃ a => nats a.val = al t.val ⦄ := by
  step as ⟨a, ha⟩
  rw [al, ← tabled.2.2.2.2.2.2.1, getElem!_pos _ _ (by simpa using ht), List.getElem_map, ha]
theorem digit_at {v : alloc.vec.Vec U16} {w : ℕ} {g : ℕ → ℕ} (hv : nats v.val = (List.range w).map g) (i : Usize) (hi : i.val < w) :
    v.index_usize i ⦃ x => x.val = g i.val ⦄ := by
  have vl : v.val.length = w := by simpa [nats] using congrArg List.length hv
  step as ⟨x, hx⟩
  have := congrArg (·[i.val]?) hv
  simp only [nats, List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem (vl ▸ hi : i.val < v.val.length), Option.map_some,
    Option.some.injEq] at this
  rw [hx, this]
theorem low_spec (x : Usize) (hx : x.val < 16) (h0 : 0 < x.val) : (if x = 15#usize then ok 3#usize else do
    let i ← core.num.Usize.wrapping_neg x; ok (x &&& i) : Result Usize) ⦃ y => y.val = low x.val ⦄ := by
  split
  · rename_i e; subst e; exact (spec_ok _).2 rfl
  · rename_i e
    have ne : x.val ≠ 15 := fun h => e (by scalar_tac)
    simp only [core.num.Usize.wrapping_neg, bind_tc_ok, spec_ok]
    rw [UScalar.val_and, low, if_neg ne]
    show x.val &&& (-x.bv).toNat = _
    rw [BitVec.toNat_neg]
    show x.val &&& (2 ^ System.Platform.numBits - x.val) % 2 ^ System.Platform.numBits = _
    have : ∀ k < 16, 0 < k → k &&& (2 ^ 32 - k) % 2 ^ 32 = k &&& (2 ^ 64 - k) ∧ k &&& (2 ^ 64 - k) % 2 ^ 64 = k &&& (2 ^ 64 - k) := by decide +kernel
    rcases System.Platform.numBits_eq with e | e <;> rw [e]
    exacts [(this _ hx h0).1, (this _ hx h0).2]
theorem low_small : ∀ x < 16, low x < 16 ∧ x ^^^ low x < 16 ∧ ones x ≤ 4 ∧ (1 < ones x → 0 < x) := by decide +kernel
theorem part_len (t r : ℕ) : (partA t r 16).length ≤ 16 ∧ (partB t r 5).length ≤ 5 ∧ (partC t r 5).length ≤ 5 ∧ (partD t r).length ≤ 1 ∧
    (partE t r).length ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  iterate 3 simp only [partA, partB, partC, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
  · unfold partD; split <;> simp
  · unfold partE; split <;> simp

variable (h : Shape W m c)
include h

theorem product_spec (x y o : Usize) (hx : x.val < c.wires.length) (hy : y.val < c.wires.length) :
    circuit.Circuit.product c x y o ⦃ r => IsOut τ W m c.wires.val r (one x.val y.val o.val) ⦄ := by
  unfold circuit.Circuit.product
  step with get_wire (τ := τ) h x hx as ⟨a, ha⟩
  step with copy_spec a as ⟨a', ea⟩
  step with get_wire (τ := τ) h y hy as ⟨b, hb⟩
  step with copy_spec b as ⟨b', eb⟩
  simp only [lift, bind_tc_ok]
  step with zero_wire (τ := τ) h as ⟨z, hz⟩
  subst ea eb
  exact ⟨.cons ⟨ha, hb⟩ .nil, hz, rfl⟩

abbrev Pairs (τ : Tower) (W m : ℕ) (c : circuit.Circuit) (v : List (small.Wire × small.Wire)) (l : List (List ℕ × List ℕ)) : Prop :=
  IsPairs τ W m v (l.map fun t => (val τ W c.wires.val t.1, val τ W c.wires.val t.2))
theorem first_zero_spec (t b : Usize) (ht : t.val < 2) (hb : b.val < 5) :
    circuit.Circuit.first_zero c t b ⦃ v => Pairs τ W m c v.val (zeros t.val b.val) ⦄ := by
  unfold circuit.Circuit.first_zero circuit.Circuit.first_zero_loop
  have cnt := h.count
  have big := @usize_big
  obtain ⟨b1, b2, b3⟩ := blk_sta _ hb
  simp only [table_eq, bind_tc_ok]
  step with thresholds t ht as ⟨a, ha⟩
  step with forms_spec a 43#usize (by simp) as ⟨d, hd⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step with starts_spec b hb as ⟨i3, e3⟩
  step as ⟨hh, e4⟩
  step with blocks_spec b hb as ⟨i4, e5⟩
  step with blocks_spec b hb as ⟨i5, e6⟩
  have eh : hh.val = 113 * t.val + 59 + sta b.val := by rw [e4, e2, e1, e3]; simp [mul_comm]
  rw [ha] at hd
  rw [zeros, ← e6]
  refine index_loop _ (fun k (v : alloc.vec.Vec (small.Wire × small.Wire)) => Pairs τ W m c v.val ((List.range k).map fun s =>
    ([if s = 0 then 113 * t.val else 113 * t.val + 59 + sta b.val + s - 1, 113 * t.val + 59 + sta b.val + s],
      formList t.val (formOf (th t.val) (42 - sta b.val - s))))) _ _ _ _ (by simp) .nil ?_ ?_
  · intro s it it' v hs e hv
    have vl : v.val.length = s.val := by simpa using hv.length_eq
    simp only [circuit.Circuit.first_zero_loop.body, e, bind_tc_ok, table_eq]
    have bf : (if s = 0#usize then t * 113#usize else do let i ← hh + s; i - 1#usize : Result Usize) ⦃ x =>
        x.val = if s.val = 0 then 113 * t.val else 113 * t.val + 59 + sta b.val + s.val - 1 ⦄ := by
      split
      · rename_i c1; subst c1; step*
      · rename_i c1
        have : s.val ≠ 0 := fun h => c1 (by scalar_tac)
        step as ⟨x, hx⟩; step as ⟨y, hy⟩; rw [if_neg this]; omega
    step with bf as ⟨x, hx⟩
    step with get_wire (τ := τ) h x (by rw [hx]; split <;> omega) as ⟨w, hw⟩
    step as ⟨y, hy⟩
    step with get_wire (τ := τ) h y (by omega) as ⟨w1, hw1⟩
    step with plus_spec τ h.room hw hw1 as ⟨w2, hw2⟩
    step with starts_spec b hb as ⟨j1, f1⟩
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step with digit_at hd j3 (by omega) as ⟨g, hg⟩
    step with form_spec (τ := τ) h t ht g as ⟨w3, hw3⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, ?_⟩
    rw [hu, List.range_succ, List.map_append, Pairs, List.map_append]
    refine forall₂_snoc hv ⟨?_, ?_⟩
    · rw [← val_append, hx, hy, eh] at hw2; exact hw2
    · rw [hg, f3, f2, f1] at hw3; exact hw3
  · intro it it' v e hv
    simp only [circuit.Circuit.first_zero_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

abbrev Outs (τ : Tower) (W m : ℕ) (c : circuit.Circuit) (v : alloc.vec.Vec circuit.Output) (l : List Out) : Prop :=
  List.Forall₂ (IsOut τ W m c.wires.val) v.val l
variable (t r : Usize) (ht : t.val < 2) (hr : 1 ≤ r.val ∧ r.val ≤ 25) (out : alloc.vec.Vec circuit.Output) (l : List Out)
  (ho : Outs τ W m c out l) (hl : l.length ≤ 200)
include ht hr ho hl

omit hr in
theorem loopA (x : Usize) (hx : x.val = 113 * t.val) :
    circuit.Circuit.table_loop0 ⟨0#usize, 16#usize⟩ c r out x ⦃ v => Outs τ W m c v (l ++ partA t.val r.val 16) ⦄ := by
  unfold circuit.Circuit.table_loop0
  have cnt := h.count
  have big := @usize_big
  refine index_loop _ (fun k (v : alloc.vec.Vec circuit.Output) => Outs τ W m c v (l ++ partA t.val r.val k) ∧ v.val.length ≤ 200 + k) _ _ _ _ (by simp)
    ⟨by simpa [partA] using ho, by rw [ho.length_eq]; omega⟩ ?_ ?_
  · rintro i it it' v hi e ⟨hv, vl⟩
    have hi : i.val < 16 := hi
    obtain ⟨l1, l2, l3, l4⟩ := low_small _ hi
    have eo : (UScalar.cast .Usize (⟨BitVec.ofNat 32 ((List.range 64).filter i.val.testBit).length⟩ : U32)).val = ones i.val := by
      rw [UScalar.cast_val_eq]
      show (BitVec.ofNat 32 (ones i.val)).toNat % _ = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := ones i.val) (by omega), Nat.mod_eq_of_lt]
      have := Usize.bounds_eq; have := Nat.two_pow_pos UScalarTy.Usize.numBits
      rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e] <;> omega
    simp only [circuit.Circuit.table_loop0.body, e, bind_tc_ok, core.num.Usize.count_ones, lift, uncurry_apply_pair]
    generalize UScalar.cast .Usize _ = o at eo ⊢
    have skip (n : ¬ (1 < ones i.val ∧ r.val = (ones i.val + 1) / 2)) : Outs τ W m c v (l ++ partA t.val r.val (i.val + 1)) := by
      rw [partA, List.range_succ, List.filter_append, List.filter_cons_of_neg (by simpa using n)]; simpa [partA] using hv
    split
    · rename_i c1
      have c1 : 1 < ones i.val := by scalar_tac
      step as ⟨q, hq⟩
      have hq : q.val = (ones i.val + 1) / 2 := by rw [hq, eo]; simp
      split
      · rename_i c2
        step with low_spec i hi (l4 c1) as ⟨y, hy⟩
        step as ⟨a, ha⟩
        have ex : (i ^^^ y).val = i.val ^^^ low i.val := by rw [UScalar.val_xor, hy]
        step as ⟨b, hb⟩
        step as ⟨d, hd⟩
        step with product_spec (τ := τ) h a b d (by omega) (by omega) as ⟨u, hu⟩
        step as ⟨w, hw⟩
        refine ⟨_, rfl, ?_, by rw [hw]; simp; omega⟩
        rw [partA, List.range_succ, List.filter_append, List.filter_cons_of_pos (by simp [c1, c2, hq]), List.map_append, ← List.append_assoc, Outs, hw]
        rw [ha, hb, hd, ex, hy, hx] at hu
        exact forall₂_snoc hv hu
      · rename_i c2
        exact (spec_ok _).2 ⟨_, rfl, skip fun n => c2 (by scalar_tac), by omega⟩
    · rename_i c1
      exact (spec_ok _).2 ⟨_, rfl, skip fun n => c1 (by scalar_tac), by omega⟩
  · intro it it' v e hv
    simp only [circuit.Circuit.table_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv.1⟩

theorem loopB (x y : Usize) (hx : x.val = 113 * t.val + 16) (hy : y.val = 113 * t.val + 59) :
    circuit.Circuit.table_loop1 ⟨0#usize, 5#usize⟩ c r out x y ⦃ v => Outs τ W m c v (l ++ partB t.val r.val 5) ⦄ := by
  unfold circuit.Circuit.table_loop1
  have cnt := h.count
  have big := @usize_big
  refine index_loop _ (fun k (v : alloc.vec.Vec circuit.Output) => Outs τ W m c v (l ++ partB t.val r.val k) ∧ v.val.length ≤ 200 + k) _ _ _ _ (by simp)
    ⟨by simpa [partB] using ho, by rw [ho.length_eq]; omega⟩ ?_ ?_
  · rintro i it it' v hi e ⟨hv, vl⟩
    have hi : i.val < 5 := hi
    obtain ⟨b1, b2, b3⟩ := blk_sta _ hi
    simp only [circuit.Circuit.table_loop1.body, e, bind_tc_ok]
    step with blocks_spec i hi as ⟨n, hn⟩
    split
    · rename_i c1
      have c1 : r.val < blk i.val := by scalar_tac
      step with starts_spec i hi as ⟨a1, e1⟩
      step as ⟨a2, e2⟩
      step as ⟨a3, e3⟩
      step as ⟨a4, e4⟩
      step with starts_spec i hi as ⟨a5, e5⟩
      step as ⟨a6, e6⟩
      step as ⟨a7, e7⟩
      step with starts_spec i hi as ⟨a8, e8⟩
      step as ⟨a9, e9⟩
      step as ⟨a10, e10⟩
      step with product_spec (τ := τ) h a4 a7 a10 (by omega) (by omega) as ⟨u, hu⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_, by rw [hw]; simp; omega⟩
      rw [partB, List.range_succ, List.filter_append, List.filter_cons_of_pos (by simp [c1]), List.map_append, ← List.append_assoc, Outs, hw]
      rw [show a4.val = 113 * t.val + 59 + sta i.val + r.val - 1 by omega, show a7.val = 113 * t.val + 16 + sta i.val + r.val by omega,
        show a10.val = 113 * t.val + 59 + sta i.val + r.val by omega] at hu
      exact forall₂_snoc hv hu
    · rename_i c1
      refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
      rw [partB, List.range_succ, List.filter_append, List.filter_cons_of_neg (by simp; scalar_tac)]; simpa [partB] using hv
  · intro it it' v e hv
    simp only [circuit.Circuit.table_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv.1⟩

omit hr in
theorem loopC (x : Usize) (hx : x.val = 113 * t.val + 102) :
    circuit.Circuit.table_loop2 ⟨1#usize, 5#usize⟩ c t r out x ⦃ c' v => c' = c ∧ Outs τ W m c v (l ++ partC t.val r.val 5) ⦄ := by
  unfold circuit.Circuit.table_loop2
  have big := @usize_big
  refine span_loop stepsSize _ (fun k (v : alloc.vec.Vec circuit.Output) => Outs τ W m c v (l ++ partC t.val r.val k) ∧ v.val.length ≤ 200 + k) _ _ _ _
    ⟨by simpa [partC] using ho, by rw [ho.length_eq]; omega⟩ ?_ ?_
  · rintro i it it' v h1 hi e ⟨hv, vl⟩
    have hi : i.val < 5 := hi
    have h1 : 1 ≤ i.val := h1
    simp only [circuit.Circuit.table_loop2.body, e, bind_tc_ok]
    step with blocks_spec i hi as ⟨n, hn⟩
    split
    · rename_i c1
      have c1 : r.val = blk i.val := by rw [c1, hn]
      step with first_zero_spec (τ := τ) h t i ht hi as ⟨p, hp⟩
      step with zero_wire (τ := τ) h as ⟨z, hz⟩
      step as ⟨a, ha⟩
      step as ⟨w, hw⟩
      refine .inl ⟨_, rfl, ?_, by rw [hw]; simp; omega⟩
      rw [partC, List.range_succ, List.filter_append, List.filter_cons_of_pos (by simp [c1, h1]), List.map_append, ← List.append_assoc, Outs, hw]
      exact forall₂_snoc hv ⟨hp, hz, by simp [ha, hx]⟩
    · rename_i c1
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_, by omega⟩)
      rw [partC, List.range_succ, List.filter_append, List.filter_cons_of_neg (by simp; scalar_tac)]; simpa [partC] using hv
  · intro it it' v e hv
    simp only [circuit.Circuit.table_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hv.1⟩

theorem loopF (x y : Usize) (hx : x.val = 113 * t.val) (hy : y.val = 113 * t.val + 112) (d : alloc.vec.Vec U16)
    (hd : nats d.val = (List.range 4).map (formOf (al t.val))) :
    circuit.Circuit.table_loop5 ⟨0#usize, 4#usize⟩ c t out x y d ⦃ v => Outs τ W m c v (l ++ aliases t.val 4) ⦄ := by
  unfold circuit.Circuit.table_loop5
  have cnt := h.count
  have big := @usize_big
  refine index_loop _ (fun k (v : alloc.vec.Vec circuit.Output) => Outs τ W m c v (l ++ aliases t.val k) ∧ v.val.length ≤ 200 + k) _ _ _ _ (by simp)
    ⟨by simpa [aliases] using ho, by rw [ho.length_eq]; omega⟩ ?_ ?_
  · rintro i it it' v hi e ⟨hv, vl⟩
    have hi : i.val < 4 := hi
    simp only [circuit.Circuit.table_loop5.body, e, bind_tc_ok, lift, e_eq]
    step with digit_at hd i hi as ⟨g, hg⟩
    step with form_spec (τ := τ) h t ht g as ⟨f, hf⟩
    step with get_wire (τ := τ) h y (by omega) as ⟨w, hw⟩
    step with copy_spec w as ⟨w1, e1⟩
    have nb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
    step as ⟨s, hs⟩
    have p8 : 2 ^ i.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hs : s.val = 2 ^ i.val := by
      rw [hs, Nat.shiftLeft_eq]; simp only [one_mul]
      exact Nat.mod_eq_of_lt (by have := Usize.bounds_eq; scalar_tac)
    step as ⟨a, ha⟩
    step with get_wire (τ := τ) h a (by omega) as ⟨w2, hw2⟩
    step with plus_spec τ h.room hw2 hf as ⟨w3, hw3⟩
    step as ⟨j1, f1⟩
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, ?_, by rw [hu]; simp; omega⟩
    rw [aliases, List.range_succ, List.map_append, ← List.append_assoc, Outs, hu]
    rw [← val_append, ha, hx, hs, hg] at hw3
    rw [hg] at hf
    rw [hy] at hw
    exact forall₂_snoc hv ⟨.cons ⟨e1 ▸ hw, hw3⟩ .nil, hf, by simp [f3, f2, f1]⟩
  · intro it it' v e hv
    simp only [circuit.Circuit.table_loop5.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv.1⟩

omit hr ho hl in
theorem loopE (x : Usize) (hx : x.val = 113 * t.val + 102) (a : Std.Array Usize 4#usize) (ha : ∀ i < 4, (a.val[i]!).val = none4 t.val i)
    (p : alloc.vec.Vec (small.Wire × small.Wire)) (q) (hp : Pairs τ W m c p.val q) (hq : q.length ≤ 9) :
    circuit.Circuit.table_loop3 ⟨1#usize, 5#usize⟩ c x a p ⦃ c' v => c' = c ∧ Pairs τ W m c v.val (q ++ kept t.val 4) ⦄ := by
  unfold circuit.Circuit.table_loop3
  have cnt := h.count
  have big := @usize_big
  refine span_loop stepsSize _ (fun k (v : alloc.vec.Vec (small.Wire × small.Wire)) => Pairs τ W m c v.val (q ++ kept t.val (k - 1))) _ _ _ _
    (by simpa [kept] using hp) ?_ ?_
  · rintro i it it' v h1 hi e hv
    have hi : i.val < 5 := hi
    have h1 : 1 ≤ i.val := h1
    have vl : v.val.length ≤ 20 := by rw [hv.length_eq]; simp [kept]; omega
    simp only [circuit.Circuit.table_loop3.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    have hj : j.val = i.val - 1 := by simpa using hj
    have hk : k.val = none4 t.val (i.val - 1) := by rw [hk, ← hj, ← ha _ (by omega), getElem!_pos a.val _ (by simp; omega)]
    have kl : ∀ n < 4, none4 t.val n ≤ 113 * t.val + 110 := fun n hn => by
      rcases n with _ | _ | _ | _ | n <;> first | omega | simp [none4]
    have := kl (i.val - 1) (by omega)
    step with get_wire (τ := τ) h k (by omega) as ⟨w, hw⟩
    step with copy_spec w as ⟨w1, e1⟩
    step as ⟨y, hy⟩
    step with get_wire (τ := τ) h y (by omega) as ⟨w2, hw2⟩
    step with copy_spec w2 as ⟨w3, e3⟩
    step as ⟨u, hu⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [show i.val + 1 - 1 = i.val - 1 + 1 by omega, kept, List.range_succ, List.map_append, ← List.append_assoc, Pairs, List.map_append, hu]
    rw [hk] at hw
    rw [show y.val = 113 * t.val + 103 + (i.val - 1) by omega] at hw2
    exact forall₂_snoc hv ⟨e1 ▸ hw, e3 ▸ hw2⟩
  · intro it it' v e hv
    simp only [circuit.Circuit.table_loop3.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hv⟩

omit ht hr ho hl in
theorem table_spec (t r : Usize) (ht : t.val < 2) (hr : 1 ≤ r.val ∧ r.val ≤ 25) (out : alloc.vec.Vec circuit.Output) (l : List Out)
    (ho : List.Forall₂ (IsOut τ W m c.wires.val) out.val l) (hl : l.length ≤ 100) :
    circuit.Circuit.table c t r out ⦃ v => List.Forall₂ (IsOut τ W m c.wires.val) v.val (l ++ table t.val r.val) ⦄ := by
  unfold circuit.Circuit.table
  have cnt := h.count
  have big := @usize_big
  obtain ⟨la, lb, lc, ld, le⟩ := part_len t.val r.val
  simp only [table_eq, bind_tc_ok]
  step as ⟨x, hx⟩
  have hx : x.val = 113 * t.val := by rw [hx]; simp [mul_comm]
  step as ⟨x2, hx2⟩
  step as ⟨bits, e1⟩
  step as ⟨x3, hx3⟩
  step as ⟨hh, e2⟩
  step as ⟨x4, hx4⟩
  step as ⟨v, e3⟩
  step as ⟨x5, hx5⟩
  step as ⟨p, e4⟩
  step as ⟨x6, hx6⟩
  step as ⟨keep, e5⟩
  have e1 : bits.val = 113 * t.val + 16 := by scalar_tac
  have e2 : hh.val = 113 * t.val + 59 := by scalar_tac
  have e3 : v.val = 113 * t.val + 102 := by scalar_tac
  have e4 : p.val = 113 * t.val + 107 := by scalar_tac
  have e5 : keep.val = 113 * t.val + 112 := by scalar_tac
  step with loopA h t r ht out l ho (by omega) x hx as ⟨o1, h1⟩
  step with loopB h t r ht hr o1 _ h1 (by simp; omega) bits hh e1 e2 as ⟨o2, h2⟩
  step with loopC h t r ht o2 _ h2 (by simp; omega) v e3 as ⟨c', o3, ec, h3⟩
  subst ec
  step as ⟨n0, f0⟩
  step as ⟨n1, f1⟩
  step as ⟨n2, f2⟩
  step as ⟨n3, f3⟩
  have ha : ∀ i < 4, ((Array.make 4#usize [n0, n1, n2, n3]).val[i]!).val = none4 t.val i := fun i hi => by
    rcases i with _ | _ | _ | _ | i <;> first | omega | (simp [Array.make, Array.from_val, none4]; omega)
  have l3 : o3.val.length ≤ 126 := by rw [h3.length_eq]; simp; omega
  generalize Array.make 4#usize [n0, n1, n2, n3] _ = a at ha ⊢
  have d : (if 8#usize ≤ r then if r ≤ 10#usize then do
      let b ← r - 7#usize; let i15 ← b - 1#usize; let i16 ← Array.index_usize a i15; let i17 ← Array.index_usize circuit.STARTS b
      let i18 ← hh + i17; let i19 ← Array.index_usize circuit.BLOCKS b; let i20 ← i18 + i19; let i21 ← i20 - 1#usize; let i22 ← p + b
      let o ← circuit.Circuit.product c' i16 i21 i22; alloc.vec.Vec.push o3 o
      else ok o3 else ok o3 : Result _) ⦃ u => Outs τ W m c' u (l ++ partA t.val r.val 16 ++ partB t.val r.val 5 ++ partC t.val r.val 5 ++ partD t.val r.val) ⦄ := by
    split
    · split
      · have r1 : 8 ≤ r.val ∧ r.val ≤ 10 := by constructor <;> scalar_tac
        step as ⟨b, hb⟩
        have hb : b.val = r.val - 7 := by simpa using hb
        obtain ⟨b1, b2, b3⟩ := blk_sta b.val (by omega)
        step as ⟨j, hj⟩
        have hj : j.val = r.val - 8 := by omega
        step as ⟨k, hk⟩
        have hk : k.val = none4 t.val (r.val - 8) := by rw [hk, ← hj, ← ha _ (by omega), getElem!_pos a.val _ (by simp; omega)]
        have kl : ∀ n < 4, none4 t.val n ≤ 113 * t.val + 110 := fun n hn => by
          rcases n with _ | _ | _ | _ | n <;> first | omega | simp [none4]
        have := kl (r.val - 8) (by omega)
        step with starts_spec b (by omega) as ⟨y1, g1⟩
        step as ⟨y2, g2⟩
        step with blocks_spec b (by omega) as ⟨y3, g3⟩
        step as ⟨y4, g4⟩
        step as ⟨y5, g5⟩
        step as ⟨y6, g6⟩
        step with product_spec (τ := τ) h k y5 y6 (by omega) (by omega) as ⟨u, hu⟩
        step as ⟨w, hw⟩
        rw [partD, if_pos r1, Outs, hw, ← hb]
        rw [hk, show y5.val = 113 * t.val + 59 + sta b.val + blk b.val - 1 by omega, show y6.val = 113 * t.val + 107 + b.val by omega] at hu
        exact forall₂_snoc h3 hu
      · rw [partD, if_neg (by scalar_tac)]; simpa using h3
    · rw [partD, if_neg (by scalar_tac)]; simpa using h3
  step with d as ⟨o4, h4⟩
  have l4 : o4.val.length ≤ 127 := by rw [h4.length_eq]; simp; omega
  simp only [table, ← List.append_assoc]
  split
  · rename_i c1
    have c1 : r.val = 11 := by scalar_tac
    step with first_zero_spec (τ := τ) h t 0#usize ht (by simp) as ⟨q, hq⟩
    step with loopE h t ht v e3 a ha q _ hq (by simp [zeros, blk]) as ⟨c'', q1, ec, hq1⟩
    subst ec
    step with zero_wire (τ := τ) h as ⟨z, hz⟩
    step as ⟨o5, h5⟩
    rw [if_neg (by scalar_tac), partE, if_pos c1, partF, if_neg (by omega), List.append_nil]
    refine (spec_ok _).2 ?_
    rw [h5]
    exact forall₂_snoc h4 ⟨hq1, hz, by simp [e5]⟩
  · rename_i c1
    rw [partE, if_neg (c := r.val = 11) (by scalar_tac), List.append_nil]
    split
    · rename_i c2
      step with alias_table t ht as ⟨b, hb⟩
      step with forms_spec b 4#usize (by simp) as ⟨g, hg⟩
      rw [partF, if_pos (show r.val = 12 by rw [c2]; rfl)]
      exact loopF h t r ht hr o4 _ h4 (by simp; omega) x keep hx e5 g (hb ▸ hg)
    · rw [partF, if_neg (by scalar_tac)]; simpa using h4
end Cc

end Refine.Pingo.Eng
