import Refine.SeedEngine.Proof.Program.Slots
/-! # The lines and block counts of a check ring -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}
namespace Rows

theorem _root_.Refine.SeedEngine.Batch.Build.Sound.wire_count (h : Sound c n) {L : Line} (hL : L ∈ c.plan.lines.val) : L.count.val < 2 ^ 32 := by
  have := List.single_le_sum (l := c.plan.lines.val.map fun L => (L.count.val + 1) * (L.form.products.val.length + 1)) (by simp) _
    (List.mem_map_of_mem hL)
  have h2 := h.sums.2.2.1
  have := Nat.le_mul_of_pos_right (L.count.val + 1) (show 0 < L.form.products.val.length + 1 by omega)
  have := h.small
  omega
theorem loop_cont {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} (h : body x = ok (.cont y)) : loop body x = loop body y := by
  conv_lhs => rw [loop, h, Std.bind_ok]
theorem loop_done {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop, h, Std.bind_ok]
theorem upto_eq (x y : Usize) (hy : 0 < y.val) : core.num.Usize.div_ceil x y = ok (word (upto x.val y.val)) :=
  eq_ok (spec_mono (core.num.Usize.div_ceil_spec x y hy) fun _ h => word_eq h)
theorem upto_le {a b : ℕ} (hb : 0 < b) : upto a b ≤ a := by
  unfold upto
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.div_eq_of_lt (show b - 1 < b by omega)]
  · rw [Nat.div_le_iff_le_mul_add_pred hb]
    have := Nat.le_mul_of_pos_left a hb
    omega
theorem upto_one (a : ℕ) : upto a 1 = a := by simp [upto]
theorem upto_half {a b k : ℕ} (hb : 2 ≤ b) (h : a ≤ 2 ^ (k + 1)) : upto a b ≤ 2 ^ k := by
  unfold upto
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have := Nat.mul_le_mul_right (2 ^ k) hb
  omega
/-- Two rings of small values with one check ring. -/
def Alike (a b : Ring) : Prop := a = b ∨ Binary a ∧ Binary b
theorem alike_eq (a b : Ring) : program.alike a b = ok (decide (Alike a b)) := by
  unfold program.alike Alike
  rw [ringEq_eq, bind_tc_ok]
  by_cases e : a = b
  · simp [e]
  · cases a <;> cases b <;> simp_all [Binary]

theorem all_loop_eq (L : Usize) (hL : L.val < 2 ^ 32 - 1) :
    Program.lines_of_loop ⟨0#usize, L⟩ (vec []) = ok (vec ((List.range L.val).map word)) := by
  refine eq_ok ?_
  unfold Program.lines_of_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => v.val = (List.range k).map word) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e hv
    have hl : v.val.length + 1 < 2 ^ 32 := by rw [hv]; simp; omega
    simp only [Program.lines_of_loop.body, e, bind_tc_ok, push_eq _ _ hl]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [snoc_val _ hl, hv, List.range_succ]; simp
  · intro it it' v e hv
    simp only [Program.lines_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, vec_eq hv⟩

open Spread (linesOf productsOf starsOf groupsOf singlesOf inSlot)
def lanes (P : Plan) (L : Line) : ℕ := L.form.star.elim 0 fun a => (node P a.2.val).count.val
theorem among_succ (P : Plan) (ring : Ring) {l : List ℕ} {k : ℕ} (h : k < l.length) :
    linesOf P (l.take (k + 1)) ring = linesOf P (l.take k) ring ++ if Alike (line P l[k]).ring ring then [l[k]] else [] := by
  unfold linesOf Alike; rw [List.take_succ_eq_append_getElem h, List.filter_append]; split <;> simp_all
theorem lanes_le (P : Plan) (L : Line) : lanes P L ≤ starCount P L.form := by
  unfold lanes starCount starWires; cases L.form.star <;> simp
theorem among_le (P : Plan) (ring : Ring) (l : List ℕ) (k : ℕ) : (linesOf P (l.take k) ring).length ≤ k := (List.length_filter_le ..).trans (by simp)
/-- What a line adds to the bound. -/
def load (P : Plan) (i : ℕ) : ℕ := ((line P i).count.val + 1) * ((line P i).form.products.val.length + 1) + starCount P (line P i).form
theorem load_le (h : Sound c n) {l : List ℕ} (hl : l.Sublist (List.range c.plan.lines.val.length)) : (l.map (load c.plan)).sum ≤ n := by
  refine ((hl.map _).sum_le_sum (by simp)).trans (le_trans (le_of_eq (congrArg List.sum ?_)) h.stars)
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, load, ← line_eq (show i < c.plan.lines.val.length by simpa using h2)]

/-- The groups of products and the whole products of a check. -/
def groupsIn (P : Plan) (small : Ring) (pack : ℕ) : ℕ := if small = .Large then 0 else productsIn P small pack
def singlesIn (P : Plan) (small whole : Ring) (pack : ℕ) : ℕ :=
  productsIn P whole 1 + starsIn P small + if small = .Large then productsIn P small pack else 0
/-- The two rings of a check: lines never lie in both, and those modulo the large prime have one row for each weight. -/
structure Pair (c : Program) (small whole : Ring) (pack : Usize) : Prop where
  whole : ¬ Binary whole ∧ small ≠ whole
  small : ∀ L ∈ c.plan.lines.val, Alike L.ring small → (small = .Large → pack.val = 1) ∧ 0 < pack.val
theorem sorted_of (h : Sound c n) {small whole : Ring} {pack : Usize} (hne : Pair c small whole pack) {l : List ℕ}
    (sub : l.Sublist (List.range c.plan.lines.val.length)) (s : Slice Usize) (hs : s.val = l.map word) :
    Program.sorted c s small whole pack = ok (vec ((linesOf c.plan l small).map word), vec ((linesOf c.plan l whole).map word),
      word (groupsOf c.plan l small pack.val), word (singlesOf c.plan l small whole pack.val)) ∧
      groupsOf c.plan l small pack.val + singlesOf c.plan l small whole pack.val ≤ n := by
  have hL := h.lines_le
  have hn := h.small
  have ll : l.length ≤ c.plan.lines.val.length := by simpa using sub.length_le
  suffices Program.sorted c s small whole pack ⦃ r => r = (vec ((linesOf c.plan l small).map word), vec ((linesOf c.plan l whole).map word),
      word (groupsOf c.plan l small pack.val), word (singlesOf c.plan l small whole pack.val)) ∧
      groupsOf c.plan l small pack.val + singlesOf c.plan l small whole pack.val ≤ n ⦄ by
    obtain ⟨r, e, rfl, b⟩ := spec_imp_exists this
    exact ⟨e, b⟩
  unfold Program.sorted Program.sorted_loop
  have hlen : s.len.val = l.length := by simp [hs]
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize × alloc.vec.Vec Usize × Usize × Usize) =>
    x.1.val = (linesOf c.plan (l.take k) small).map word ∧ x.2.1.val = (linesOf c.plan (l.take k) whole).map word ∧
    x.2.2.1.val = (if small = .Large then 0 else productsOf c.plan (l.take k) small pack.val) ∧
    x.2.2.2.val = (productsOf c.plan (l.take k) whole 1 + starsOf c.plan (l.take k) small + if small = .Large then productsOf c.plan (l.take k) small pack.val else 0) ∧
    x.2.2.1.val + x.2.2.2.val ≤ ((l.take k).map (load c.plan)).sum)
    _ _ _ _ (by simp) (by simp [linesOf, productsOf, starsOf]) ?_ ?_
  · rintro i it it' ⟨a, b, g, w⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    rw [hlen] at hi
    have hi' : i.val < s.val.length := by simp [hs, hi]
    obtain ⟨j, ej, hj⟩ : ∃ j : Usize, j.val = l[i.val] ∧ j.val < c.plan.lines.val.length := by
      have := List.mem_range.1 (sub.subset (List.getElem_mem hi))
      exact ⟨word l[i.val], word_val (by omega), by rwa [word_val (by omega)]⟩
    have si : s.val[i.val]! = j := by simp [hs, hi, ← ej]
    have sc (ring) := among_succ c.plan ring hi
    rw [← ej] at sc
    have hm : line c.plan j.val ∈ c.plan.lines.val := by rw [← line_eq hj]; exact List.getElem_mem _
    obtain ⟨-, hd, -, -, hr, -⟩ := h.lines _ hm
    have ht : ((l.take (i.val + 1)).map (load c.plan)).sum = ((l.take i.val).map (load c.plan)).sum +
          (((line c.plan j.val).count.val + 1) * ((line c.plan j.val).form.products.val.length + 1) +
            starCount c.plan (line c.plan j.val).form) := by
      rw [List.take_succ_eq_append_getElem hi, ← ej]; simp [load]
    have hb : ((l.take (i.val + 1)).map (load c.plan)).sum ≤ n := load_le h ((List.take_sublist ..).trans sub)
    have hx : ∀ u ≤ (line c.plan j.val).count.val, u * (line c.plan j.val).form.products.val.length ≤
        ((line c.plan j.val).count.val + 1) * ((line c.plan j.val).form.products.val.length + 1) := fun u hu =>
      Nat.mul_le_mul (by omega) (by omega)
    have la : a.val.length + 1 < 2 ^ 32 := by have := among_le c.plan small l i.val; rw [h1]; simp; omega
    have lb : b.val.length + 1 < 2 ^ 32 := by have := among_le c.plan whole l i.val; rw [h2]; simp; omega
    have li : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Line) c.plan.lines j = ok (line c.plan j.val) := idx _ _ hj
    have aw : Alike (line c.plan j.val).ring whole ↔ (line c.plan j.val).ring = whole := or_iff_left fun x => hne.whole.1 x.2
    have hl := lanes_le c.plan (line c.plan j.val)
    simp only [Program.sorted_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    simp only [sidx s i hi', si, li, alike_eq, ringEq_eq, bind_tc_ok]
    by_cases e1 : Alike (line c.plan j.val).ring small
    · obtain ⟨nl, hpack⟩ := hne.small _ hm e1
      have e2 : ¬ Alike (line c.plan j.val).ring whole := fun x =>
        e1.elim (fun y => hne.whole.2 (y.symm.trans (aw.1 x))) fun y => hne.whole.1 (aw.1 x ▸ y.1)
      have hu := upto_le (a := (line c.plan j.val).count.val) hpack
      have := hx _ hu
      obtain ⟨z, ez, hz⟩ := spec_imp_exists (joined_spec _ hd)
      have wc := h.wire_count hm
      obtain ⟨g', w', e3, hg, hw⟩ : ∃ g' w' : Usize, (if decide (small = .Large) = true then (do
            let i3 ← (line c.plan j.val).count * (line c.plan j.val).form.products.len
            let single2 ← w + i3
            ok (g, single2)) else (do
            let i2 ← core.num.Usize.div_ceil (line c.plan j.val).count pack
            let i4 ← i2 * (line c.plan j.val).form.products.len
            let groups2 ← g + i4
            ok (groups2, w)) : Result (Usize × Usize)) = ok (g', w') ∧
          g'.val = g.val + (if small = .Large then 0 else upto (line c.plan j.val).count.val pack.val * (line c.plan j.val).form.products.val.length) ∧
          w'.val = w.val + if small = .Large then upto (line c.plan j.val).count.val pack.val * (line c.plan j.val).form.products.val.length else 0 := by
        have times (u : Usize) (hu : u.val = upto (line c.plan j.val).count.val pack.val) : u * (line c.plan j.val).form.products.len =
            ok (word (upto (line c.plan j.val).count.val pack.val * (line c.plan j.val).form.products.val.length)) := by
          refine eq_ok ?_
          step as ⟨y, hy⟩
          exact word_eq (by rw [hy, hu]; simp)
        have v : (word (upto (line c.plan j.val).count.val pack.val * (line c.plan j.val).form.products.val.length)).val = _ := word_val (by omega)
        by_cases l : small = .Large
        · rw [if_pos (decide_eq_true l), times _ (by rw [nl l, upto_one]), bind_tc_ok, add_eq _ _ (by omega), bind_tc_ok, v]
          exact ⟨_, _, rfl, by rw [if_pos l]; rfl, by rw [if_pos l, word_val (by omega)]⟩
        · rw [if_neg (by simpa using l), upto_eq _ _ hpack, bind_tc_ok, times _ (word_val (by omega)), bind_tc_ok, add_eq _ _ (by omega), bind_tc_ok, v]
          exact ⟨_, _, rfl, by rw [if_neg l, word_val (by omega)], by rw [if_neg l]; rfl⟩
      have fin (y : Usize) (hy : y.val = w'.val + lanes c.plan (line c.plan j.val)) : (snoc a j).val = (linesOf c.plan (l.take (i.val + 1)) small).map word ∧
          b.val = (linesOf c.plan (l.take (i.val + 1)) whole).map word ∧
          g'.val = (if small = .Large then 0 else productsOf c.plan (l.take (i.val + 1)) small pack.val) ∧
          y.val = (productsOf c.plan (l.take (i.val + 1)) whole 1 + starsOf c.plan (l.take (i.val + 1)) small +
            if small = .Large then productsOf c.plan (l.take (i.val + 1)) small pack.val else 0) ∧
          g'.val + y.val ≤ ((l.take (i.val + 1)).map (load c.plan)).sum := by
        refine ⟨?_, ?_, ?_, ?_, by by_cases l : small = .Large <;> simp only [l, if_true, if_false] at hg hw <;> omega⟩
        · rw [snoc_val _ la, h1, sc, if_pos e1]; simp
        · rw [h2, sc, if_neg e2]; simp
        · rw [hg, h3]; unfold productsOf; rw [sc, if_pos e1]; split <;> simp
        · rw [hy, hw, h4]; unfold productsOf starsOf; rw [sc, sc, if_neg e2, if_pos e1]; split <;> simp [lanes] <;> omega
      have wb : w'.val + lanes c.plan (line c.plan j.val) < 2 ^ 32 := by split at hw <;> omega
      have x3 : w' + z = ok w' := by rw [add_eq _ _ (by omega), hz, Nat.add_zero, word_of_val]
      simp only [e1, decide_true, if_true, push_eq _ _ la, bind_tc_ok, e3, ez, x3, Std.uncurry_apply_pair]
      cases hstar : (line c.plan j.val).form.star with
      | none => exact (spec_ok _).2 ⟨_, rfl, fin w' (by simp [lanes, hstar])⟩
      | some p =>
        have lt : p.2.val < c.plan.nodes.val.length := hr _ (mem_reads' (by simp [starWires, hstar]))
        have el : lanes c.plan (line c.plan j.val) = (wire c p.2).count.val := by simp [lanes, hstar, wire]
        simp only [unc, count_at c p.2 lt, bind_tc_ok, add_eq w' (wire c p.2).count (by omega)]
        exact (spec_ok _).2 ⟨_, rfl, fin _ (by rw [word_val (by omega), el])⟩
    · simp only [e1, decide_false, Bool.false_eq_true, if_false]
      by_cases e2 : (line c.plan j.val).ring = whole
      · have := hx _ le_rfl
        simp only [e2, decide_true, if_true, push_eq _ _ lb, bind_tc_ok]
        step as ⟨v, hv⟩
        have hv : v.val = (line c.plan j.val).count.val * (line c.plan j.val).form.products.val.length := by rw [hv]; simp
        step as ⟨w', hw⟩
        refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
        · rw [h1, sc, if_neg e1]; simp
        · rw [snoc_val _ lb, h2, sc, if_pos (aw.2 e2)]; simp
        · rw [h3]; unfold productsOf; rw [sc, if_neg e1]; simp
        · rw [hw, h4, hv]; unfold productsOf starsOf; rw [sc, sc, if_pos (aw.2 e2), if_neg e1]; simp [upto_one]; omega
        · omega
      · simp only [e2, decide_false, Bool.false_eq_true, if_false]
        refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
        · rw [h1, sc, if_neg e1]; simp
        · rw [h2, sc, if_neg (aw.not.2 e2)]; simp
        · rw [h3]; unfold productsOf; rw [sc, if_neg e1]; simp
        · rw [h4]; unfold productsOf starsOf; rw [sc, sc, if_neg (aw.not.2 e2), if_neg e1]; simp
        · omega
  · rintro it it' ⟨a, b, g, w⟩ e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    rw [hlen, List.take_length] at h1 h2 h3 h4 h5
    simp only [Program.sorted_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [vec_eq h1, vec_eq h2, word_eq h3, word_eq h4]; rfl
    · rw [h3, h4] at h5; exact h5.trans (load_le h sub)
theorem sorted_eq (h : Sound c n) {small whole : Ring} {pack : Usize} (hne : Pair c small whole pack)
    (s : Slice Usize) (hs : s.val = (List.range c.plan.lines.val.length).map word) :
    Program.sorted c s small whole pack = ok (vec ((linesIn c.plan small).map word), vec ((linesIn c.plan whole).map word),
      word (groupsIn c.plan small pack.val), word (singlesIn c.plan small whole pack.val)) ∧
      groupsIn c.plan small pack.val + singlesIn c.plan small whole pack.val ≤ n := sorted_of h hne (.refl _) s hs

/-- The least count from 2 on, among those under b, that needs no more than left levels, or else b. -/
def least (n left b : ℕ) : ℕ := ((List.range' 2 (b - 2)).find? fun x => n ≤ x ^ left).getD b
theorem least_step {n left b : ℕ} (hb : 2 < b) (h : n ≤ (b - 1) ^ left) : least n left b = least n left (b - 1) := by
  unfold least
  rw [show b - 2 = b - 1 - 2 + 1 by omega, List.range'_concat, List.find?_append, show 2 + 1 * (b - 1 - 2) = b - 1 by omega]
  cases (List.range' 2 (b - 1 - 2)).find? fun x => n ≤ x ^ left <;> simp [h]
theorem least_stop {n left b : ℕ} (h : 2 < b → ¬ n ≤ (b - 1) ^ left) : least n left b = b := by
  unfold least
  rw [List.find?_eq_none.2 fun x hx => ?_]; rfl
  have := List.mem_range'_1.1 hx
  simpa using (Nat.pow_le_pow_left (show x ≤ b - 1 by omega) left).trans_lt (not_le.1 (h (by omega)))
theorem cutIn_mem {n : ℕ} (h : 1 < n) (left : ℕ) : 2 ≤ cutIn n left ∧ cutIn n left ≤ 8 := by
  unfold cutIn
  cases e : (List.range' 2 (min 8 n - 2)).find? fun b => n ≤ b ^ left with
  | none => simp; omega
  | some x => have := List.mem_range'_1.1 (List.mem_of_find?_eq_some e); simp; omega
theorem cutIn_eq (len left : Usize) (hl : left.val < 2 ^ 32) : program.cut_in len left = ok (word (cutIn len.val left.val)) := by
  have key : ∀ b : Usize, program.cut_in_loop len left b ⦃ r => r.val = least len.val left.val b.val ⦄ := fun b => by
    unfold program.cut_in_loop
    refine loop.spec_decr_nat (·.val) (fun x => least len.val left.val x.val = least len.val left.val b.val) _ _ _ ?_ rfl
    intro x hx
    unfold program.cut_in_loop.body
    split
    · rename_i two
      have two : 2 < x.val := by scalar_tac
      have ei := sub_eq x 1#usize (by scalar_tac)
      have vi : (word (x.val - (1#usize).val)).val = x.val - 1 := by
        have := x.hBounds
        show (BitVec.ofNat _ _).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by scalar_tac)
      obtain ⟨y, ey, hy⟩ : ∃ y, core.num.Usize.saturating_pow (word (x.val - (1#usize).val)) (UScalar.cast .U32 left) = ok y ∧
          y.val = min ((x.val - 1) ^ left.val) Usize.max := by
        unfold core.num.Usize.saturating_pow
        rw [vi, show (UScalar.cast .U32 left).val = left.val by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hl]
        have le : min ((x.val - 1) ^ left.val) Usize.max < 2 ^ UScalarTy.Usize.numBits :=
          (min_le_right ..).trans_lt (by rw [Usize.max, Usize.numBits]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
        rw [UScalar.tryMk, UScalar.tryMkOpt, dif_pos (by simpa [UScalar.check_bounds] using le)]
        exact ⟨_, rfl, rfl⟩
      have m : len.val ≤ Usize.max := by scalar_tac
      simp only [lift, bind_tc_ok, ei, ey]
      split
      · rename_i ge
        have ge : len.val ≤ (x.val - 1) ^ left.val := by have : len.val ≤ y.val := ge; omega
        exact (spec_ok _).2 ⟨by rw [vi, ← least_step two ge]; exact hx, by show (word _).val < _; rw [vi]; omega⟩
      · rename_i ge
        have ge : ¬ len.val ≤ (x.val - 1) ^ left.val := fun a => ge (show len.val ≤ y.val by omega)
        exact (spec_ok _).2 (show x.val = _ by rw [← hx, least_stop fun _ => ge])
    · rename_i two
      exact (spec_ok _).2 (show x.val = _ by rw [← hx, least_stop fun a => absurd (show x > 2#usize by scalar_tac) two])
  unfold program.cut_in
  split
  · rw [bind_tc_ok]; exact eq_ok (spec_mono (key _) fun r hr => word_eq (by rw [hr, cutIn, least, show min 8 len.val = 8 by scalar_tac]; rfl))
  · rw [bind_tc_ok]; exact eq_ok (spec_mono (key _) fun r hr => word_eq (by rw [hr, cutIn, least, show min 8 len.val = len.val by scalar_tac]))
theorem cuts_length (k left n : ℕ) : (cuts k left n).length ≤ k := by
  induction k generalizing left n with
  | zero => simp [cuts]
  | succ k ih => unfold cuts; split <;> simp [ih]
theorem cuts_mem (k left n : ℕ) : ∀ b ∈ cuts k left n, 2 ≤ b ∧ b ≤ 8 := by
  induction k generalizing left n with
  | zero => simp [cuts]
  | succ k ih =>
    unfold cuts; split
    · exact List.forall_mem_cons.2 ⟨cutIn_mem ‹_› _, ih _ _⟩
    · simp
theorem blocks_length (P : Plan) (a b : Ring) (k l : ℕ) : (blocksIn P a b k l).length ≤ 66 := by
  unfold blocksIn; dsimp only
  have m (l n : ℕ) : (cuts 64 l n).length + 1 ≤ 66 ∧ (cuts 64 l n).length + 1 + 1 ≤ 66 := by have := cuts_length 64 l n; omega
  split_ifs <;> simp only [List.length_cons, List.length_nil, m, Nat.zero_le]
theorem blocks_mem (P : Plan) (a b : Ring) (k l : ℕ) : ∀ x ∈ blocksIn P a b k l, 2 ≤ x ∧ x ≤ 8 := by
  unfold blocksIn; dsimp only
  split_ifs <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true] <;>
    first | exact ⟨by omega, by omega, cuts_mem _ _ _⟩ | exact ⟨by omega, cuts_mem _ _ _⟩

theorem cuts_loop (W : Words64) (levels : Usize) (hv : levels.val < 2 ^ 32) (k : ℕ) : ∀ (blocks : alloc.vec.Vec Usize) (len : Usize),
    len.val ≤ 2 ^ k → blocks.val.length + k < 2 ^ 32 → Program.eights_loop levels blocks len =
      ok (vec (blocks.val ++ (cuts k (levels.val - blocks.val.length) len.val).map word)) := by
  have stop : ∀ (blocks : alloc.vec.Vec Usize) (len : Usize), ¬ 1 < len.val → Program.eights_loop levels blocks len = ok blocks := by
    intro blocks len h
    unfold Program.eights_loop
    refine loop_done ?_
    show Program.eights_loop.body levels blocks len = _
    unfold Program.eights_loop.body
    rw [if_neg (by scalar_tac)]
  induction k with
  | zero => intro blocks len h1 _; rw [stop _ _ (by omega)]; simp [cuts]
  | succ k ih =>
    intro blocks len h1 h2
    by_cases hl : 1 < len.val
    · have hz : (core.num.Usize.saturating_sub levels blocks.len).val = levels.val - blocks.val.length := by
        simp [core.num.Usize.saturating_sub, UScalar.saturating_sub]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have cm := cutIn_mem hl (levels.val - blocks.val.length)
      generalize hc : cutIn len.val (levels.val - blocks.val.length) = b at cm
      have hb : (word b).val = b := word_val (by omega)
      have hp : blocks.val.length + 1 < 2 ^ 32 := by omega
      have hu : (word (upto len.val b)).val = upto len.val b := word_wide W ((upto_le (by omega)).trans_lt (by have := umax W; scalar_tac))
      have := ih (snoc blocks (word b)) (word (upto len.val b)) (by rw [hu]; exact upto_half (by omega) h1) (by rw [snoc_val _ hp]; simp; omega)
      rw [snoc_val _ hp, hu, List.length_append, List.length_singleton, ← Nat.sub_sub] at this
      rw [cuts, if_pos hl, hc, List.map_cons, List.append_cons, ← this]
      unfold Program.eights_loop
      refine loop_cont ?_
      show Program.eights_loop.body levels blocks len = _
      unfold Program.eights_loop.body
      rw [if_pos (by scalar_tac)]
      simp only [lift, bind_tc_ok, cutIn_eq len _ (show (core.num.Usize.saturating_sub levels blocks.len).val < 2 ^ 32 by omega), hz, hc,
        push_eq _ _ hp, upto_eq len _ (by rw [hb]; omega), hb]
    · rw [stop _ _ hl]; simp [cuts, hl]

def SplitsAt (P : Plan) (whole : Ring) (g : ℕ) : Prop := P.parties.folds ∧ whole = .K ∧ 64 ≤ upto g 8
/-- The block counts for g groups and w whole products. -/
def blocksAt (P : Plan) (whole : Ring) (pack levels g w : ℕ) : List ℕ :=
  let b := if g = 0 ∧ w < 8 then w + 1 else 8
  if P.parties.folds ∧ 0 < g + w then
    if SplitsAt P whole g then b :: 8 :: cuts 64 (levels - 2) (pack * upto (upto g b) 8 + upto (upto (w + 1) b) 8)
    else b :: cuts 64 (levels - 1) (pack * upto g b + upto (w + 1) b)
  else []
theorem eights_at (W : Words64) (c : Program) {whole : Ring} {pack : Usize} (hp : 0 < pack.val ∧ pack.val ≤ 256) {g w : ℕ}
    (hn : g < 2 ^ 32 - 2 ^ 20 ∧ w < 2 ^ 32 - 2 ^ 20) (levels : Usize) (hv : levels.val < 2 ^ 32) :
    Program.eights c whole pack (word g, word w) levels =
      ok (vec ((blocksAt c.plan whole pack.val levels.val g w).map word), decide (SplitsAt c.plan whole g)) := by
  unfold blocksAt
  have hS : SplitsAt c.plan whole g ↔ c.plan.parties.folds = true ∧ whole = .K ∧ 64 ≤ upto g 8 := Iff.rfl
  generalize SplitsAt c.plan whole g = S at *
  have hg : (word g).val = g := word_val (by omega)
  have hw : (word w).val = w := word_val (by omega)
  have hu : ∀ a b, a < 2 ^ 32 → 0 < b → (word (upto a b)).val = upto a b := fun a b ha hb => word_val ((upto_le hb).trans_lt ha)
  have h8 : (8#usize).val = 8 := rfl
  have hs : (c.plan.parties.folds && decide (whole = .K) && decide (word (upto g 8) ≥ SPLIT)) = decide S := by
    have : word (upto g 8) ≥ SPLIT ↔ 64 ≤ upto g 8 := by
      unfold SPLIT; rw [ge_iff_le, UScalar.le_equiv, hu _ _ (by omega) (by omega)]; rfl
    simp [this, Bool.and_assoc, hS]
  unfold Program.eights
  simp only [Std.uncurry_apply_pair, ringEq_eq, upto_eq _ 8#usize (by simp), bind_tc_ok, hg, h8, hs]
  by_cases hf : c.plan.parties.folds = true
  · rw [if_pos hf, add_wide W _ _ (by omega), bind_tc_ok, hg, hw]
    have hgw : (word (g + w)).val = g + w := word_wide W (by omega)
    by_cases h0 : 0 < g + w
    · rw [if_pos (show word (g + w) > 0#usize by scalar_tac), if_pos (show c.plan.parties.folds = true ∧ 0 < g + w from ⟨hf, h0⟩)]
      generalize hb : (if g = 0 ∧ w < 8 then w + 1 else 8) = b
      have b1 : 1 ≤ b ∧ b ≤ 8 := by rw [← hb]; split <;> omega
      have e1 : (if word g > 0#usize then ok 8#usize else if word w ≥ 8#usize then ok 8#usize else word w + 1#usize : Result Usize) =
          ok (word b) := by
        rw [← hb]
        by_cases a : g = 0
        · rw [if_neg (by scalar_tac)]
          by_cases a' : w < 8
          · rw [if_neg (by scalar_tac), if_pos ⟨a, a'⟩, add_eq _ _ (by scalar_tac), hw]; rfl
          · rw [if_pos (by scalar_tac), if_neg (by omega)]; exact congrArg ok (word_eq rfl)
        · rw [if_pos (by scalar_tac), if_neg (by omega)]; exact congrArg ok (word_eq rfl)
      have hbv : (word b).val = b := word_val (by omega)
      have hw1 : (word (w + 1)).val = w + 1 := word_val (by omega)
      have a1 : word w + 1#usize = ok (word (w + 1)) := by rw [add_eq _ _ (by scalar_tac), hw]; rfl
      have p1 : (alloc.vec.Vec.new Usize).push (word b) = ok (vec [word b]) := by
        rw [new_eq, push_eq _ _ (by simp), snoc_nil]
      have v1 : (vec [word b]).val = [word b] := vec_val (by simp)
      have tail : ∀ (v : alloc.vec.Vec Usize) (s r : ℕ) (x : Bool), s < 2 ^ 32 → r < 2 ^ 32 → v.val.length ≤ 2 →
          (do let i3 ← pack * word s; let len ← i3 + word r; let blocks2 ← Program.eights_loop levels v len; ok (blocks2, x)) =
            ok (vec (v.val ++ (cuts 64 (levels.val - v.val.length) (pack.val * s + r)).map word), x) := fun v s r x h1 h2 h3 => by
        have m : pack.val * s ≤ 256 * 2 ^ 32 := Nat.mul_le_mul hp.2 h1.le
        rw [mul_wide W _ _ (by rw [word_val h1]; omega), bind_tc_ok, word_val h1,
          add_wide W _ _ (by rw [word_val h2, word_wide W (by omega)]; omega), bind_tc_ok, word_val h2, word_wide W (by omega),
          cuts_loop W levels hv 64 _ _ (by rw [word_wide W (by omega)]; omega) (by omega), bind_tc_ok, word_wide W (by omega)]
      have u1 := upto_le (a := g) (b := b) (by omega)
      have u2 := upto_le (a := w + 1) (b := b) (by omega)
      rw [e1]
      simp only [bind_tc_ok, a1, upto_eq _ (word b) (by omega), hg, hbv, hw1, p1]
      by_cases sp : S
      · have u3 := upto_le (a := upto g b) (b := 8) (by omega)
        have u4 := upto_le (a := upto (w + 1) b) (b := 8) (by omega)
        have v2 : (snoc (vec [word b]) 8#usize).val = [word b, word 8] := by rw [snoc_val _ (by simp [v1]), v1, word_eq h8]; rfl
        rw [decide_eq_true sp, if_pos rfl, if_pos sp]
        simp only [bind_tc_ok, hu g b (by omega) (by omega), hu (w + 1) b (by omega) (by omega),
          push_eq (vec [word b]) 8#usize (by simp [v1]), Std.uncurry_apply_pair]
        rw [tail _ _ _ _ (by omega) (by omega) (by simp [v2]), v2]; rfl
      · rw [decide_eq_false sp, if_neg Bool.false_ne_true, if_neg sp]
        simp only [bind_tc_ok, Std.uncurry_apply_pair]
        rw [tail _ _ _ _ (by omega) (by omega) (by simp [v1]), v1]; rfl
    · rw [if_neg (show ¬ word (g + w) > 0#usize by scalar_tac), if_neg (fun h : _ ∧ 0 < g + w => h0 h.2), new_eq]; rfl
  · rw [if_neg hf, if_neg (fun h : _ ∧ 0 < g + w => hf h.1), new_eq]; rfl

theorem blocksIn_at (P : Plan) {small whole : Ring} (hk : small = .Large → whole ≠ .K) (pack levels : ℕ) :
    blocksIn P small whole pack levels = blocksAt P whole pack levels (groupsIn P small pack) (singlesIn P small whole pack) ∧
      (Splits P small whole pack ↔ SplitsAt P whole (groupsIn P small pack)) := by
  have hS : Splits P small whole pack ↔ SplitsAt P whole (groupsIn P small pack) :=
    and_congr_right fun _ => and_congr_right fun k => by rw [groupsIn, if_neg fun l => hk l k]
  exact ⟨by unfold blocksIn blocksAt; rw [propext hS]; rfl, hS⟩
theorem counts_le (h : Sound c n) {small whole : Ring} {pack : Usize} (hne : Pair c small whole pack) :
    (Spread.counts c.plan small whole pack.val).1 ≤ n ∧ (Spread.counts c.plan small whole pack.val).2 ≤ n := by
  have hL := h.lines_le
  have hn := h.small
  have b {l : List ℕ} (sub : l.Sublist (List.range c.plan.lines.val.length)) := (sorted_of h hne sub (alloc.vec.Vec.deref (vec (l.map word)))
    (by have := sub.length_le; rw [← vec_val (l := l.map word) (by simp at this ⊢; omega)]; simp [alloc.vec.Vec.deref])).2
  unfold Spread.counts
  dsimp only
  split
  · refine ⟨most_le fun x hx => ?_, most_le fun x hx => ?_⟩ <;> obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx <;>
      have := b (inSlot_sub c.plan _ s) <;> omega
  · have := b (.refl _); omega
theorem linesOf_sorted (h : Sound c n) {small whole : Ring} {pack : Usize} (hne : Pair c small whole pack)
    (levels : Usize) : Program.lines_of c (small, whole) pack levels = (do
      let r ← Program.eights c whole pack (word (Spread.counts c.plan small whole pack.val).1, word (Spread.counts c.plan small whole pack.val).2) levels
      ok (vec ((linesIn c.plan small).map word), vec ((linesIn c.plan whole).map word), r.1, r.2)) := by
  have hL := h.lines_le
  have hn := h.small
  have hl : c.plan.lines.len.val = c.plan.lines.val.length := by simp
  have dv (l : List ℕ) (x : l.length ≤ c.plan.lines.val.length) : (alloc.vec.Vec.deref (vec (l.map word))).val = l.map word := by
    rw [← vec_val (l := l.map word) (by simp; omega)]; simp [alloc.vec.Vec.deref]
  obtain ⟨e, -⟩ := sorted_eq h hne _ (dv _ (by simp))
  have m := mostInSlots_eq c (alloc.vec.Vec.deref (vec ((List.range c.plan.lines.val.length).map word))) small whole pack
    (fun s => groupsOf c.plan (inSlot c.plan (List.range c.plan.lines.val.length) s) small pack.val)
    (fun s => singlesOf c.plan (inSlot c.plan (List.range c.plan.lines.val.length) s) small whole pack.val)
    (fun s _ => by have := (sorted_of h hne (inSlot_sub c.plan _ s) _ (dv _ ((inSlot_sub ..).length_le.trans (by simp)))).2; omega)
    fun s _ => ⟨_, _, _, inSlot_eq c _ (by simp; omega) (by simp) (by omega) _ (dv _ (by simp)) s,
      (sorted_of h hne (inSlot_sub c.plan _ s.val) _ (dv _ ((inSlot_sub ..).length_le.trans (by simp)))).1⟩
  have gt : c.plan.terms.slots > 1#usize ↔ 1 < c.plan.terms.slots.val := by rw [gt_iff_lt, UScalar.lt_equiv]; rfl
  unfold Program.lines_of Spread.counts
  simp only [Std.uncurry_apply_pair, cap_eq', all_loop_eq c.plan.lines.len (by omega), bind_tc_ok, hl, e, m, gt]
  split <;> rw [bind_tc_ok] <;> rfl
/-- On one slot, or with no folds, the counts by slot give the blocks of all lines. -/
theorem blocks_flat {P : Plan} (hf : P.terms.slots.val = 1 ∨ P.parties.folds = false) {small whole : Ring} (hk : small = .Large → whole ≠ .K)
    (pack levels : ℕ) : Spread.blocks P small whole pack levels = blocksIn P small whole pack levels ∧
      (Spread.Splits P small whole pack ↔ Splits P small whole pack) := by
  rcases hf with a | a
  · have e : Spread.counts P small whole pack = (groupsIn P small pack, singlesIn P small whole pack) := if_neg (by omega)
    rw [(blocksIn_at P hk pack levels).1, (blocksIn_at P hk pack levels).2]
    show blocksAt P whole pack levels (Spread.counts ..).1 (Spread.counts ..).2 = _ ∧ (SplitsAt P whole (Spread.counts ..).1 ↔ _)
    rw [e]; exact ⟨rfl, Iff.rfl⟩
  · simp [Spread.blocks, Spread.Splits, blocksIn, Splits, a]

end Rows
end Refine.SeedEngine.Batch.Build.Code
