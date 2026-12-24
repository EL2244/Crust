import Refine.Aggregate.Proof.Table.EvalBase
open Refine.Aggregate.Field Refine.Aggregate.Math aggregate_verify.table aggregate_verify.table.eval

namespace Refine.Aggregate.Table.Eval
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Terms hiding pt

set_option linter.unusedSectionVars false

variable {N : Usize}

theorem usize_ge : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

@[step] theorem inside_spec (s o n : U64) (len : Usize) (h1 : 1 ≤ n.val)
    (h2 : o.val + s.val * (n.val - 1) < len.val) : inside s o n len ⦃ b => b = true ⦄ := by
  have hl : len.val ≤ U64.max := by have := Usize.bounds_eq; scalar_tac
  unfold inside
  step as ⟨i, hi⟩
  have hi' : i.val = n.val - 1 := by
    rw [hi, core.num.U64.wrapping_sub_val_eq]
    have : n.val < U64.size := by scalar_tac
    simp only [UScalar.size_UScalarTyU64]
    have e : n.val + (U64.size - (1#u64).val) = (n.val - 1) + U64.size := by scalar_tac
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  step as ⟨o1, ho1⟩
  rcases o1 with _ | x
  · exfalso; simp only [hi'] at ho1; omega
  simp only [hi'] at ho1
  step as ⟨o2, ho2⟩
  rcases o2 with _ | y
  · exfalso; simp only at ho2; omega
  simp only at ho2 ⊢
  rw [if_pos (by scalar_tac)]
  step as ⟨c, hc⟩
  scalar_tac

@[step] theorem strided_sum_spec (t : Slice El) (x0 sx n : Usize)
    (h2 : x0.val + sx.val * (n.val - 1) < t.length) :
    strided_sum t x0 sx n ⦃ e => toE4 e = strided (pt4 t.val) x0.val sx.val n.val ⦄ := by
  unfold strided_sum strided_sum_loop
  step as ⟨z, hz, _⟩
  refine range_loop _ n.val (fun i (s : El) => toE4 s = strided (pt4 t.val) x0.val sx.val i) _ _ _ rfl rfl hz ?_ ?_
  · intro i it it' s hi e hs
    unfold strided_sum_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have := place_le (o := x0.val) (s := sx.val) hi
    have hl : t.length ≤ Usize.max := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, hs, strided_succ, hx, ← pt4_lt, hb, ha]
  · intro it s e hs
    unfold strided_sum_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩

theorem add_pairs_loop_spec (acc : Wd) (h c : Slice El) (x0 sx y0 sy n : Usize) (hw : WOk acc)
    (h2 : x0.val + sx.val * (n.val - 1) < h.length) (h3 : y0.val + sy.val * (n.val - 1) < c.length) :
    add_pairs_loop { start := 0#usize, «end» := n } acc h c x0 sx y0 sy ⦃ w =>
      IsW w (toW acc + pairs (pt4 h.val) (pt4 c.val) x0.val sx.val y0.val sy.val n.val) ⦄ := by
  unfold add_pairs_loop
  refine range_loop _ n.val
    (fun i (w : Wd) => IsW w (toW acc + pairs (pt4 h.val) (pt4 c.val) x0.val sx.val y0.val sy.val i)) _ _ _ rfl rfl
    ⟨hw, by rw [pairs_zero, add_zero]⟩ ?_ ?_
  · intro i it it' s hi e hs
    unfold add_pairs_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have := place_le (o := x0.val) (s := sx.val) hi
    have := place_le (o := y0.val) (s := sy.val) hi
    have hl : h.length ≤ Usize.max := by scalar_tac
    have hl : c.length ≤ Usize.max := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨x, hx⟩
    step as ⟨a', ha'⟩
    step as ⟨b', hb'⟩
    step as ⟨x', hx'⟩
    step with Wide_add_mul_spec _ _ _ hs.1 as ⟨y, hy1, hy⟩
    refine ⟨_, rfl, hy1, ?_⟩
    rw [hy, hs.2, pairs_succ, hx, hx', ← pt4_lt, ← pt4_lt, hb, ha, hb', ha', add_assoc]
  · intro it s e hs
    unfold add_pairs_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩

theorem pt4_slice (l : List El) {x n i : ℕ} (hi : i < n) (h : x + n ≤ l.length) :
    Field.pt ((l.slice x (x + n)).map toE4) i = drop x (pt4 l) i := by
  have : x + i < l.length := by omega
  simp [Field.pt, drop, pt4, Aggregate.Reader.pt, List.slice, hi, this]

theorem cast_val (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] <;> omega

theorem add_run_at_spec (acc : Wd) (h c : Slice El) (r : terms.Run) (hw : WOk acc) (h1 : 1 ≤ r.len.val)
    (hn : r.len.val ≤ 2 ^ 30) (hh : h.length ≤ 2 ^ 30) (hc : c.length ≤ 2 ^ 30)
    (h2 : r.r0.val + r.sr.val * (r.len.val - 1) < h.length) (h3 : r.c0.val + r.sc.val * (r.len.val - 1) < c.length) :
    add_run_at acc h c r ⦃ w =>
      IsW w (toW acc + pairs (pt4 h.val) (pt4 c.val) r.r0.val r.sr.val r.c0.val r.sc.val r.len.val) ⦄ := by
  have hmax := usize_ge
  unfold add_run_at
  simp only [Std.lift, bind_tc_ok]
  have ex := cast_val r.r0 (by omega)
  have ey := cast_val r.c0 (by omega)
  have en := cast_val r.len (by omega)
  generalize UScalar.cast .Usize r.r0 = x0 at ex ⊢
  generalize UScalar.cast .Usize r.c0 = y0 at ey ⊢
  generalize UScalar.cast .Usize r.len = n at en ⊢
  by_cases one : r.len.val = 1
  · rw [if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨w, hw1, hw2⟩
    exact ⟨hw1, by rw [hw2, one, pairs_one, ha, hb, ← pt4_lt, ← pt4_lt, ex, ey]⟩
  rw [if_neg (by scalar_tac)]
  have hsr : r.sr.val ≤ r.sr.val * (r.len.val - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hsc : r.sc.val ≤ r.sc.val * (r.len.val - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have esx := cast_val r.sr (by omega)
  have esy := cast_val r.sc (by omega)
  generalize UScalar.cast .Usize r.sr = sx at esx ⊢
  generalize UScalar.cast .Usize r.sc = sy at esy ⊢
  rw [← ex, ← esx, ← en] at h2
  rw [← ey, ← esy, ← en] at h3
  rw [← ex, ← ey, ← esx, ← esy, ← en]
  have general : add_pairs acc h c (Array.make 4#usize [x0, sx, y0, sy]) n ⦃ w =>
      IsW w (toW acc + pairs (pt4 h.val) (pt4 c.val) x0.val sx.val y0.val sy.val n.val) ⦄ := by
    unfold add_pairs
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨e, he⟩
    simp only [Array.make] at ha hb hd he
    subst ha hb hd he
    exact add_pairs_loop_spec _ _ _ _ _ _ _ _ hw h2 h3
  by_cases zy : sy.val = 0
  · rw [if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨w, hw1, hw2⟩
    exact ⟨hw1, by rw [hw2, zy, pairs_broadcast, ha, hb, ← pt4_lt]⟩
  rw [if_neg (by scalar_tac)]
  by_cases zx : sx.val = 0
  · rw [if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨w, hw1, hw2⟩
    exact ⟨hw1, by rw [hw2, zx, pairs_gather, ha, hb, ← pt4_lt]⟩
  rw [if_neg (by scalar_tac)]
  by_cases ox : sx.val = 1
  swap
  · rw [if_neg (by scalar_tac)]; exact general
  rw [if_pos (by scalar_tac)]
  by_cases oy : sy.val = 1
  swap
  · rw [if_neg (by scalar_tac)]; exact general
  rw [if_pos (by scalar_tac)]
  rw [ox] at h2
  rw [oy] at h3
  step as ⟨a, ha⟩
  step as ⟨s, hs, hs'⟩
  step as ⟨b, hb⟩
  step as ⟨u, hu, hu'⟩
  step as ⟨e, he⟩
  step as ⟨w, hw1, hw2⟩
  refine ⟨hw1, ?_⟩
  rw [hw2, he, ox, oy, pairs_diagonal, Field.dotL_eq]
  have l1 : (s.val.map toE4).length = n.val := by simp; scalar_tac
  have l2 : (u.val.map toE4).length = n.val := by simp; scalar_tac
  rw [l1, l2, min_self, hs, hu, ha, hb]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [pt4_slice _ hi (by scalar_tac), pt4_slice _ hi (by scalar_tac)]

def Inside (L : TermList E4) (rb : ℕ) (r : Run) : Prop :=
  1 ≤ r.len ∧ r.lastRow < 2 ^ (L.M - rb) ∧ r.lastCol < 2 ^ (L.MU - 6) ∧ r.len ≤ 2 ^ 30

theorem add_run_spec (L : TermList E4) (P : ℕ → ℕ → E4) (acc : Array Wd N) (tb : Array (Tables 4#usize) N)
    (kr : Usize) (r : terms.Run) (f : ℕ → E4) (hM : L.M ≤ 30) (hMU : L.MU ≤ 29) (ht : TabsOk L P tb)
    (hk : kr.val < 2) (hr : Inside L (5 + kr.val) (absRun r)) (hf : Holds acc.val f) :
    add_run acc tb kr r ⦃ res a => res = .Ok () ∧
      Holds a.val fun k => f k + L.runValue (5 + kr.val) (absRun r) (P k) ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  simp only [absRun, Run.lastRow, Run.lastCol] at h1 h2 h3 h4
  have p1 : 2 ^ (L.M - (5 + kr.val)) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 : 2 ^ (L.MU - 6) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN := ht.1
  unfold add_run add_run_loop
  step as ⟨t, hT⟩
  have t0 : TabOk L (P 0) t := hT ▸ ht.2 0 _
  step as ⟨v, hv⟩
  have v0 := (t0.row kr.val (by simpa using hk)).1
  rw [← hv] at v0
  refine spec_bind (inside_spec _ _ _ _ h1 (by simpa [v0] using h2)) fun b hb => ?_
  rw [if_pos hb]
  step as ⟨t', hT'⟩
  obtain rfl : t' = t := hT'.trans hT.symm
  refine spec_bind (inside_spec _ _ _ _ h1 (by simpa [t0.col.1] using h3)) fun b' hb' => ?_
  rw [if_pos hb']
  refine spec_bind (range_loop _ N.val
    (fun i (v : Array Wd N) => Holds v.val (upTo i f fun k => f k + L.runValue (5 + kr.val) (absRun r) (P k)))
    (fun a => Holds a.val fun k => f k + L.runValue (5 + kr.val) (absRun r) (P k)) _ _ rfl rfl hf.start ?_ ?_)
    fun a ha => (spec_ok _).2 ⟨rfl, ha⟩
  · intro i it it' a hi e ha
    unfold add_run_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨w, back, hw, hback⟩
    step as ⟨u, hu⟩
    have u0 : TabOk L (P i.val) u := hu ▸ ht.2 i.val _
    step as ⟨x, hx⟩
    have x0 := u0.row kr.val (by simpa using hk)
    rw [← hx] at x0
    step as ⟨u', hu'⟩
    obtain rfl : u' = u := hu'.trans hu.symm
    have w0 := ha.here (by simpa using hi)
    rw [← hw] at w0
    have lx : (alloc.vec.Vec.deref x).length = 2 ^ (L.M - (5 + kr.val)) := by simpa [deref_val] using x0.1
    have lc : (alloc.vec.Vec.deref u'.col_hi).length = 2 ^ (L.MU - 6) := by simpa [deref_val] using u0.col.1
    refine spec_bind (add_run_at_spec w _ _ ⟨r.r0, r.sr, r.c0, r.sc, r.len⟩ w0.1 h1 h4 (by omega) (by omega)
      (by rw [lx]; exact h2) (by rw [lc]; exact h3)) fun w' hw' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback, Array.set_val_eq]
    refine ha.next ⟨hw'.1, ?_⟩
    rw [hw'.2, w0.2, TermList.runValue_eq, deref_val, deref_val]
    congr 1
    exact pairs_congr (fun j hj => x0.2 _ ((place_le hj).trans_lt h2)) fun j hj => u0.col.2 _ ((place_le hj).trans_lt h3)
  · intro it v e hv
    unfold add_run_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv.done (by simp)⟩

theorem add_term_spec (L : TermList E4) (P : ℕ → ℕ → E4) (g : Array Wd N) (tb : Array (Tables 4#usize) N)
    (kr : Usize) (t : terms.Term 4#usize) (f : ℕ → E4) (hM : L.M ≤ 30) (hMU : L.MU ≤ 29) (ht : TabsOk L P tb)
    (hk : kr.val < 2) (hrb : (L.tplOf (absTerm t)).rb = 5 + kr.val) (hr : Inside L (5 + kr.val) (absRun t.run))
    (hf : Holds g.val f) :
    add_term g tb kr t ⦃ res a => res = .Ok () ∧ Holds a.val fun k => f k + L.body (P k) (absTerm t) ⦄ := by
  have hb (k) : L.body (P k) (absTerm t) = L.runValue (5 + kr.val) (absRun t.run) (P k) * toE4 t.coef := by
    rw [TermList.body, hrb]; rfl
  simp only [hb]
  unfold add_term add_term_loop
  step as ⟨o, ho⟩
  step as ⟨b, hb⟩
  split_ifs with c
  · rw [hb.1 c, ho]
    simpa only [mul_one] using add_run_spec L P g tb kr t.run f hM hMU ht hk hr hf
  step as ⟨z, hz1, _, hz⟩
  have hz' : Holds (Array.repeat N z).val fun _ => 0 := by rw [Array.repeat_val]; exact Each.replicate _ ⟨hz1, hz⟩
  step with add_run_spec L P _ tb kr t.run _ hM hMU ht hk hr hz' as ⟨res, one, hres, h1⟩
  subst hres
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (range_loop _ N.val
    (fun i (v : Array Wd N) => Holds v.val
      (upTo i f fun k => f k + L.runValue (5 + kr.val) (absRun t.run) (P k) * toE4 t.coef))
    (fun a => Holds a.val fun k => f k + L.runValue (5 + kr.val) (absRun t.run) (P k) * toE4 t.coef) _ _ rfl rfl
    hf.start ?_ ?_) fun a ha => (spec_ok _).2 ⟨rfl, ha⟩
  · intro i it it' a hi e ha
    unfold add_term_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨w, back, hw, hback⟩
    step as ⟨u, hu⟩
    have w0 := ha.here (by simpa using hi)
    have u0 := h1 i.val (by simpa using hi)
    rw [← hw] at w0
    rw [← hu] at u0
    step with Wide_reduce_spec _ u0.1 as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step with Wide_add_e_spec _ _ w0.1 as ⟨w', hw1, hw2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, Array.set_val_eq]
    exact ha.next ⟨hw1, by simp only [hw2, w0.2, hy, hx, u0.2, zero_add]⟩
  · intro it v e hv
    unfold add_term_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv.done (by simp)⟩

theorem term_eq {L : TermList E4} {ts : List (terms.Term 4#usize)} (h : L.terms = ts.map absTerm) {j : ℕ}
    (hj : j < ts.length) : L.term j = absTerm ts[j] := by
  simp [TermList.term, h, hj]

theorem stretch_spec (L : TermList E4) (P : ℕ → ℕ → E4) (ts : Slice (terms.Term 4#usize)) (i : Usize)
    (tb : Array (Tables 4#usize) N) (kr : Usize) (hL : L.Formed) (hts : L.terms = ts.val.map absTerm)
    (ht : TabsOk L P tb) (hi : i.val < ts.length) (hk : kr.val < 2)
    (hrb : (L.tplOf (L.term i.val)).rb = 5 + kr.val) :
    stretch ts i tb kr ⦃ res => ∃ g j, res = .Ok (g, j) ∧ i.val < j.val ∧ j.val ≤ ts.length ∧
      (∀ x, i.val ≤ x → x < j.val → (L.term x).ty = (L.term i.val).ty ∧ (L.term x).tpl = (L.term i.val).tpl) ∧
      Holds g.val fun k => L.stretch (P k) i.val j.val ⦄ := by
  obtain ⟨-, hMU, -, hM, -, -, hterms⟩ := hL
  unfold stretch stretch_loop
  step as ⟨t, hT⟩
  step as ⟨t', hT'⟩
  obtain rfl : t' = t := hT'.trans hT.symm
  have ei : L.term i.val = absTerm t' := by rw [term_eq hts hi, hT]
  step as ⟨z, hz1, _, hz⟩
  refine loop.spec_decr_nat (fun x => ts.length - x.2.val)
    (fun x => i.val ≤ x.2.val ∧ x.2.val ≤ ts.length ∧
      (∀ y, i.val ≤ y → y < x.2.val → (L.term y).ty = (L.term i.val).ty ∧ (L.term y).tpl = (L.term i.val).tpl) ∧
      Holds x.1.val fun k => L.stretch (P k) i.val x.2.val) _ _ _ ?_
    ⟨le_rfl, hi.le, fun y h1 h2 => absurd h2 (by simpa using h1), by
      rw [Array.repeat_val]; simp only [TermList.stretch_self]; exact Each.replicate _ ⟨hz1, hz⟩⟩
  rintro ⟨g, j⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  unfold stretch_loop.body
  have stop (h : i.val ≠ j.val) : ∃ g' j', (core.result.Result.Ok (g, j) : core.result.Result _ base.Error) =
      .Ok (g', j') ∧ i.val < j'.val ∧ j'.val ≤ ts.length ∧
      (∀ x, i.val ≤ x → x < j'.val → (L.term x).ty = (L.term i.val).ty ∧ (L.term x).tpl = (L.term i.val).tpl) ∧
      Holds g'.val fun k => L.stretch (P k) i.val j'.val := ⟨g, j, rfl, by omega, h2, h3, h4⟩
  dsimp only
  split_ifs with c
  swap
  · exact (spec_ok _).2 (stop (by scalar_tac))
  have hj : j.val < ts.val.length := by scalar_tac
  step as ⟨u, hu⟩
  have ej : L.term j.val = absTerm u := by rw [term_eq hts hj, hu]
  have back (h : i.val = j.val) : u = t' := by rw [hu, hT]; simp only [h]
  split_ifs with c1
  swap
  · exact (spec_ok _).2 (stop fun h => c1 (by rw [back h]))
  step as ⟨u', hu'⟩
  obtain rfl : u' = u := hu'.trans hu.symm
  split_ifs with c2
  swap
  · exact (spec_ok _).2 (stop fun h => c2 (by rw [back h]))
  step as ⟨u'', hu''⟩
  obtain rfl : u'' = u' := hu''.trans hu.symm
  have same : (L.term j.val).ty = (L.term i.val).ty ∧ (L.term j.val).tpl = (L.term i.val).tpl := by
    rw [ei, ej]; simp only [absTerm, c1, c2, and_self]
  have hrb' : (L.tplOf (absTerm u'')).rb = 5 + kr.val := by
    rw [← hrb, ← ej, TermList.tplOf, TermList.tplOf, same.2]
  have hf := hterms _ (ej ▸ L.term_mem (x := j.val) (by simpa [hts] using hj))
  rw [hrb'] at hf
  step with add_term_spec L P g tb kr u'' _ hM hMU ht hk hrb' hf.2.2 h4 as ⟨res, g', hres, h5⟩
  subst hres
  simp only [branch_ok, bind_tc_ok]
  step as ⟨j', hj'⟩
  refine ⟨by omega, by scalar_tac, fun y y1 y2 => ?_, ?_, by scalar_tac⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (hj' ▸ y2) with y2 | rfl
    · exact h3 y y1 y2
    · exact same
  · simpa only [hj', TermList.stretch_succ _ _ h1, ej] using h5

end Refine.Aggregate.Table.Eval
