import Refine.Serac.Proof.Tables.Draw
/-! # coin and cells run steps 4 to 6 of Algorithm 3 -/
noncomputable section
namespace Refine.Serac.Proof.Scripts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Script item lists weight Gate.xor Gate.and Gate.flip Gate.keep Gate.add Gate.addFrom)
open Refine.NunatakCores.Proof (bind_ok run_bind run_pure run_map run_bind_ok item_ok vec_val add_runs)
open Refine.NunatakCores.Proof.Lay
open Refine.NunatakCores.Proof.Sim (single_vec)
open _root_.MoulinCores (Scale)
variable {C B P : Type} {c c' : C}

theorem addFrom_length {G : nunatak_cores.circuit.Gates C B P} : ∀ {rest column c out c'},
    Gate.addFrom G column rest c = ok (out, c') → out.length = rest.length + 1
  | [], _, _, _, _, e => by simp [Gate.addFrom] at e
  | [last], _, _, _, _, e => by
    unfold Gate.addFrom at e
    replace e := run_bind_ok e
    obtain ⟨⟨_, _⟩, _, -, e⟩ := e
    dsimp only at e
    split at e
    all_goals
      repeat (replace e := run_bind_ok e; obtain ⟨_, _, -, e⟩ := e)
      obtain ⟨rfl, -⟩ := pure_ok e
      rfl
  | next :: more :: rest, _, _, _, _, e => by
    unfold Gate.addFrom at e
    replace e := run_bind_ok e
    obtain ⟨⟨_, _⟩, _, -, e⟩ := e
    replace e := run_bind_ok e
    obtain ⟨_, _, -, e⟩ := e
    replace e := run_bind_ok e
    obtain ⟨_, _, u, e⟩ := e
    obtain ⟨rfl, -⟩ := pure_ok e
    simp [addFrom_length u]
theorem pair_vec {α : Type} (x y : α) : alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 2#usize [x, y])) = Batch.Build.vec [x, y] := by
  apply alloc.vec.Vec.ext; rw [vec_val (by simp)]; simp [alloc.slice.Slice.into_vec]
theorem choice_length {S : tables.Sums C B P} {cells all keep more out} (e : Draw.choice S cells all keep more c = ok (out, c')) :
    out.length = Nat.log 2 cells.length := by simpa using mapM_length e

variable (W : Words64) (S : tables.Sums C B P) (cp : ∀ x, (Draw.gates S).coremarkerCopyInst.cloneInst.clone x = .ok x)
include W in
theorem cells_runs (e : Slice P) (β E : Slice B) {out} (h : Draw.cells S e.val β.val E.val c = ok (out, c')) :
    kits.cells S c e β E ⦃ r d => r.val = out ∧ d = c' ∧ out.length = 64 ⦄ := by
  unfold Draw.cells at h
  replace h := got h
  obtain ⟨b0, hb0, h⟩ := h
  replace h := got h
  obtain ⟨e0, he0, h⟩ := h
  replace h := run_bind_ok h
  obtain ⟨x0, c1, u1, h⟩ := h
  replace h := got h
  obtain ⟨E0, hE0, h⟩ := h
  replace h := got h
  obtain ⟨b0', hb0', h⟩ := h
  replace h := got h
  obtain ⟨e0', he0', h⟩ := h
  replace h := run_bind_ok h
  obtain ⟨s0, c2, u2, h⟩ := h
  replace h := run_bind_ok h
  obtain ⟨⟨cols, last⟩, c3, u3, h⟩ := h
  replace h := run_bind_ok h
  obtain ⟨sum, c4, u4, h⟩ := h
  obtain rfl := Option.some.inj (hb0.symm.trans hb0')
  obtain rfl := Option.some.inj (he0.symm.trans he0')
  have u1 : S.nunatak_corescircuitGatesInst.flip c b0 e0 = ok (x0, c1) := u1
  have u2 : S.nunatak_corescircuitGatesInst.and c1 b0 e0 = ok (s0, c2) := u2
  unfold kits.cells
  simp only [slice_at (i := 0#usize) hb0, slice_at (i := 0#usize) he0, slice_at (i := 0#usize) hE0, u1, u2, lift, bind_tc_ok, unc, pair_vec, single_vec]
  have : kits.cells_loop S ⟨1#usize, 41#usize⟩ c2 e β E (Batch.Build.vec [Batch.Build.vec [x0, E0]]) s0 ⦃ z =>
      z.1 = c3 ∧ lists z.2.val = cols ∧ cols.length = 41 ∧ ∀ l ∈ cols, l.length = 2 ⦄ := by
    unfold kits.cells_loop
    refine sim_foldlM stepsSize _ _ _ _ _ u3 (fun k t c s => ∃ v, s = (c, v, t.2) ∧ lists v.val = t.1 ∧ t.1.length = k + 1 ∧ ∀ l ∈ t.1, l.length = 2)
      (by simp) ⟨_, rfl, by simp [lists, vec_val], rfl, by simp⟩ ?_ ?_
    · rintro i it it' _ k hk ⟨l, y⟩ c t' d hi n ⟨v, rfl, hv, hl, h2⟩ u
      have hi : i.val = 1 + k := hi
      simp only [List.length_range'] at hk
      rw [List.getElem_range', one_mul, ← hi] at u
      dsimp only at u hv hl h2
      replace u := got u
      obtain ⟨b, hb, u⟩ := u
      replace u := run_bind_ok u
      obtain ⟨both, d1, w1, u⟩ := u
      replace u := got u
      obtain ⟨ei, hei, u⟩ := u
      replace u := run_bind_ok u
      obtain ⟨x, d2, w2, u⟩ := u
      replace u := got u
      obtain ⟨Ei, hEi, u⟩ := u
      replace u := run_bind_ok u
      obtain ⟨carry, d3, w3, u⟩ := u
      obtain ⟨rfl, rfl⟩ := pure_ok u
      have w1 : S.nunatak_corescircuitGatesInst.xor c b y = ok (both, d1) := w1
      have w2 : S.nunatak_corescircuitGatesInst.flip d1 both ei = ok (x, d2) := w2
      have lv : v.val.length = k + 1 := by simpa [lists, hl] using congrArg List.length hv
      simp only [kits.cells_loop.body, n, bind_tc_ok, unc, slice_at hb, slice_at hei, slice_at hEi, w1, w2, lift, pair_vec, single_vec]
      step as ⟨v', hv'⟩
      have fin : lists v'.val = l ++ [[x, Ei]] ∧ (l ++ [[x, Ei]]).length = k + 1 + 1 ∧ ∀ a ∈ l ++ [[x, Ei]], a.length = 2 :=
        ⟨by simpa [lists, hv', vec_val] using hv, by simp [hl], by simpa [or_imp, forall_and] using h2⟩
      split
      · rw [if_pos (by scalar_tac)] at w3
        replace w3 := got w3
        obtain ⟨b', hb', w3⟩ := w3
        replace w3 := got w3
        obtain ⟨e', he', w3⟩ := w3
        replace w3 := run_bind_ok w3
        obtain ⟨lin, d4, w4, w3⟩ := w3
        obtain rfl := Option.some.inj (hb.symm.trans hb')
        obtain rfl := Option.some.inj (hei.symm.trans he')
        have w4 : S.nunatak_corescircuitGatesInst.and d2 both ei = ok (lin, d4) := w4
        have w3 : S.nunatak_corescircuitGatesInst.keep d4 (Batch.Build.vec [(b, y)]) (some lin) = ok (carry, d3) := w3
        simp only [w4, w3, bind_tc_ok, unc, spec_ok]
        exact ⟨_, rfl, _, rfl, fin⟩
      · rw [if_neg (by scalar_tac)] at w3
        obtain ⟨rfl, rfl⟩ := pure_ok w3
        exact .ret ⟨_, rfl, _, rfl, fin⟩
    · rintro it it' _ n ⟨v, rfl, hv⟩
      simp only [kits.cells_loop.body, n, bind_tc_ok, unc, spec_ok]
      exact ⟨_, rfl, rfl, by simpa using hv⟩
  refine spec_bind this ?_
  rintro ⟨_, v⟩ ⟨rfl, rfl, hl, h2⟩
  dsimp only at u4 hl h2
  simp only [unc]
  have wt : NunatakCores.weight (lists v.val) < 2 ^ 32 := by
    rw [NunatakCores.weight, List.sum_eq_card_nsmul _ 2 (List.forall_mem_map.2 h2), List.length_map, hl]; norm_num
  refine spec_bind (add_runs W _ v wt u4) ?_
  rintro ⟨sv, _⟩ ⟨rfl, rfl⟩
  have ls : sv.val.length = 41 := by rw [addFrom_length u4, List.length_tail, hl]
  simp only [unc]
  step as ⟨s, hs⟩
  have hs : s.val = sv.val.drop 35 := by simpa using hs
  have := products_length h
  rw [← hs] at h this
  refine spec_mono (products_runs W _ s (by simp [hs, ls]) h) ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, by rw [this, hs]; simp [ls]⟩
include W cp
theorem draw_parts (cells : Slice (U64 × U8)) (hc : cells.val.length ∈ [1, 16, 32]) (low more : Slice B) {bits : List B} {n} (hn : n ≤ 6)
    (h1 : low.val = bits.take n) (hb : bits.length ≤ n + 64) (hm : more.val.length ≤ 64) {out}
    (e : Draw.draw S (cellsOf cells.val) n bits more.val c = ok (out, c')) : ∃ all c1,
      tables.products S.nunatak_corescircuitGatesInst c low = ok (all, c1) ∧ ∀ high : Slice B, high.val = bits.drop n → ∃ keep c2 forms, tables.below S c1 cells all.deref high = ok (keep, c2) ∧
      tables.choice S c2 cells all.deref keep more = ok (forms, c') ∧ forms.val = out ∧ out.length = Nat.log 2 cells.val.length := by
  replace e := run_bind_ok e
  obtain ⟨all, c1, u1, e⟩ := e
  obtain ⟨keep, c2, u2, u3⟩ := run_bind_ok e
  rw [← h1] at u1
  have ll : low.val.length ≤ 6 := by rw [h1]; simp; omega
  obtain ⟨⟨v, _⟩, w1, rfl, rfl⟩ := spec_imp_exists (products_runs W _ low ll u1)
  have lv : v.deref.val.length ≤ 64 := by rw [deref_val, products_length u1]; exact two_pow_le ll
  refine ⟨v, _, w1, fun high h2 => ?_⟩
  rw [← h2] at u2
  rw [← deref_val v] at u2 u3
  obtain ⟨⟨_, _⟩, w2, rfl, rfl⟩ := spec_imp_exists (below_runs W S cp cells v.deref high hc lv (by rw [h2]; simp; omega) u2)
  obtain ⟨⟨f, _⟩, w3, rfl, rfl⟩ := spec_imp_exists (choice_runs W S cp cells v.deref more hc lv hm u3)
  exact ⟨_, _, f, w2, w3, rfl, by simpa [cellsOf] using choice_length u3⟩
theorem digit_runs (cells : Slice (U64 × U8)) (hc : cells.val.length = 16) (bits : Slice B) (hb : bits.val.length = 51) (v : alloc.vec.Vec B)
    (hv : v.val.length ≤ 40) {out} (e : (Draw.draw S (cellsOf cells.val) 4 bits.val [] >>= fun l => l.mapM fun x =>
      Gate.keep (Draw.gates S) [(x.1, x.2.1)] x.2.2) c = ok (out, c')) :
    kits.digit S c cells bits v ⦃ d r => r.val = v.val ++ out ∧ d = c' ∧ out.length = 4 ⦄ := by
  replace e := run_bind_ok e
  obtain ⟨forms, d, u, e⟩ := e
  unfold kits.digit
  step as ⟨low, h1⟩
  obtain ⟨all, c1, w1, w⟩ := draw_parts W S cp cells (by simp [hc]) low (Array.to_slice (Std.Array.empty B))
    (bits := bits.val) (n := 4) (by omega) (by simpa using h1) (by omega) (by simp) u
  simp only [w1, bind_tc_ok, unc]
  step as ⟨high, h2⟩
  obtain ⟨keep, c2, fv, w2, w3, rfl, lf⟩ := w high (by simpa using h2)
  have lf : fv.val.length = 4 := by rw [lf, hc]; decide +kernel
  simp only [w2, w3, lift, bind_tc_ok, unc]
  unfold kits.digit_loop
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ w : alloc.vec.Vec B, s = (c, w) ∧ w.val = v.val ++ pre) (by simp [lf]) ⟨_, rfl, by simp⟩ ?_ ?_
  · rintro i it it' _ pre hk c y d hi n ⟨w, rfl, hw⟩ u
    have hi : i.val = pre.length := by simpa using hi
    obtain ⟨⟨a, b, o⟩, ef⟩ : ∃ z, fv.val[pre.length] = z := ⟨_, rfl⟩
    have g := (vec_at (v := fv) (i := i) (x := (a, b, o)) (by rw [hi, List.getElem?_eq_getElem hk, ef])).2
    rw [ef] at u
    have u : S.nunatak_corescircuitGatesInst.keep c (Batch.Build.vec [(a, b)]) o = ok (y, d) := u
    simp only [kits.digit_loop.body, n, bind_tc_ok, unc, alloc.vec.Vec.index_slice_index, g, lift, single_vec, u]
    have : w.val.length ≤ 44 := by rw [hw]; simp; omega
    step as ⟨w', hw'⟩
    exact ⟨_, rfl, _, rfl, by simp [hw', hw]⟩
  · rintro it it' _ n ⟨w, rfl, hw⟩
    simp only [kits.digit_loop.body, n, bind_tc_ok, unc, spec_ok]
    exact ⟨_, rfl, hw, rfl, by rw [mapM_length e, lf]⟩
theorem coin_runs (k : Usize) (fair : Slice B) (hk : Scale k.val) (hf : fair.val.length = 557) {out}
    (e : Draw.coin S k.val fair.val c = ok (out, c')) : kits.coin S c k fair ⦃ r d => r.val = out ∧ d = c' ⦄ := by
  replace e := run_bind_ok e
  obtain ⟨digits, c1, u1, e⟩ := e
  replace e := run_bind_ok e
  obtain ⟨top, c2, u2, e⟩ := e
  replace e := run_bind_ok e
  obtain ⟨high, c3, u3, e⟩ := e
  obtain ⟨rfl, rfl⟩ := pure_ok e
  unfold kits.coin
  step with tableRow_spec k hk as ⟨row, hr⟩
  obtain ⟨r3, er⟩ : row.val < 3 ∧ rowOf k.val = row.val := by
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 hr
    refine ⟨h, ?_⟩
    rw [← e]
    generalize row.val = r at h
    have : r < 3 := h
    interval_cases r <;> rfl
  have l3 : tables.data.DIGITS.val.length = 3 := tables.data.DIGITS.property
  have t3 : tables.data.TOP.val.length = 3 := tables.data.TOP.property
  have : kits.coin_loop0 S ⟨0#usize, 10#usize⟩ c fair row (alloc.vec.Vec.new B) ⦃ z => z.1 = c1 ∧ z.2.val = digits.flatten ∧ z.2.val.length = 40 ⦄ := by
    unfold kits.coin_loop0
    refine sim_mapM stepsSize _ _ _ _ _ u1 (fun pre c s => ∃ w, s = (c, w) ∧ w.val = pre.flatten ∧ w.val.length = 4 * pre.length) (by simp)
      ⟨_, rfl, rfl, rfl⟩ ?_ ?_
    · rintro g it it' _ pre hg c y d hi n ⟨w, rfl, hw, lw⟩ u
      have hi : g.val = pre.length := by simpa using hi
      simp only [List.length_range] at hg
      simp only [List.getElem_range, ← hi] at u
      simp only [kits.coin_loop0.body, n, bind_tc_ok, unc]
      step as ⟨a, ha⟩
      have := a.property
      step as ⟨a1, ha1⟩
      simp only [lift, bind_tc_ok]
      step as ⟨i, hi0⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨s, hs⟩
      have hs : s.val = (fair.val.drop (51 * g.val)).take 51 := by
        rw [hs, List.slice, hi0, hi2, hi1, show 51 * (g.val + 1) - 51 * g.val = 51 by omega]
      have ec : digitCells k.val g.val = cellsOf a1.to_slice.val := by
        rw [digitCells, er, getElem!_pos tables.data.DIGITS.val row.val (by omega), ← ha, getElem!_pos a.val g.val (by rw [this]; show _ < 10; omega), ← ha1]; simp
      rw [ec, ← hs] at u
      refine spec_bind (digit_runs W S cp a1.to_slice (by simp) s (by rw [hs]; simp; omega) w (by omega) u) ?_
      rintro ⟨_, w'⟩ ⟨hw', rfl, ly⟩
      exact .ret ⟨_, rfl, _, rfl, by simp [hw', hw], by simp [hw', lw, ly]; omega⟩
    · rintro it it' _ n ⟨w, rfl, hw, lw⟩
      simp only [kits.coin_loop0.body, n, bind_tc_ok, unc, spec_ok]
      exact ⟨_, rfl, rfl, hw, by rw [lw, mapM_length u1]; rfl⟩
  refine spec_bind this ?_
  rintro ⟨_, v⟩ ⟨rfl, hv, lv⟩
  dsimp only at hv lv u2
  simp only [unc]
  step as ⟨t, ht⟩
  simp only [lift, bind_tc_ok]
  step as ⟨s, hs⟩
  have hs : s.val = fair.val.drop 510 := by simpa using hs
  have ec : [(topCell k.val, 0)] = cellsOf (Array.to_slice (Array.make 1#usize [(t, 0#u8)])).val := by
    rw [one_slice, topCell, er, ht]; simp [cellsOf, nats, t3, r3]
  rw [ec, ← hs] at u2
  rw [pair_eq (below_runs W S cp _ (Array.to_slice (Std.Array.empty B)) s (by simp [one_slice]) (by simp [none_slice]) (by simp [hs, hf]) u2), bind_tc_ok]
  simp only [unc]
  rw [← hv] at u3 ⊢
  have : kits.coin_loop1 S ⟨29#usize, 40#usize⟩ c2 v top ⦃ z => z.1 = c3 ∧ z.2.val = v.val.take 29 ++ high ⦄ := by
    unfold kits.coin_loop1
    refine sim_mapM stepsSize _ _ _ _ _ u3 (fun pre c s => ∃ w, s = (c, w) ∧ w.val = v.val.take 29 ++ pre ++ v.val.drop (29 + pre.length))
      (by simp [lv]) ⟨_, rfl, by simp⟩ ?_ ?_
    · rintro i it it' _ pre hk c y d hi n ⟨w, rfl, hw⟩ u
      have hi : i.val = 29 + pre.length := hi
      simp only [List.length_drop, lv] at hk
      simp only [List.getElem_drop] at u
      have l0 : (v.val.take 29 ++ pre).length = i.val := by simp [lv, hi]
      rw [List.drop_eq_getElem_cons (by omega)] at hw
      have g := (vec_at (v := w) (i := i) (x := v.val[29 + pre.length]) (by rw [hw, ← l0, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl)).2
      have u : S.nunatak_corescircuitGatesInst.keep c (Batch.Build.vec [(v.val[29 + pre.length], top)]) (some v.val[29 + pre.length]) = ok (y, d) := u
      simp only [kits.coin_loop1.body, n, bind_tc_ok, unc, alloc.vec.Vec.index_slice_index, g, lift, single_vec, u]
      have : i.val < w.val.length := by rw [hw, List.length_append, l0]; simp; omega
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, _, rfl, ?_⟩
      rw [hb, alloc.vec.Vec.set_val_eq, hw, ← l0, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
      simp [Nat.add_assoc]
    · rintro it it' _ n ⟨w, rfl, hw⟩
      simp only [kits.coin_loop1.body, n, bind_tc_ok, unc, spec_ok]
      refine ⟨_, rfl, rfl, ?_⟩
      rw [hw, List.drop_of_length_le (by rw [mapM_length u3]; simp [lv]), List.append_nil]
  refine spec_bind this ?_
  rintro ⟨_, w⟩ ⟨rfl, hw⟩
  dsimp only at hw
  have : w.val.length = 40 := by rw [hw, List.length_append, mapM_length u3]; simp [lv]
  simp only [unc]
  step as ⟨w', hw'⟩
  simp [hw', hw]

end Refine.Serac.Proof.Scripts
