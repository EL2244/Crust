import Refine.NunatakCores.Proof.Layout.Runs.Dealer
/-! # The dithers, by line and by signer -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable {c c' : circuit.Builder}

/-- The wires so far, by line and digit, and by signer and digit. -/
def byLine (u : List (List (List Wire))) (r e : ℕ) : List Wire := u.filterMap fun x => x[r]?.bind (·[e]?)
def bySigner (u : List (List (List Wire))) (top i : ℕ) : List Wire := (u[i / top]?.getD []).filterMap (·[i % top]?)
def Holds (L top n : ℕ) (u : List (List (List Wire))) (further : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Wire)))
    (dithers : alloc.vec.Vec (alloc.vec.Vec Wire)) : Prop :=
  further.val.map (lists ·.val) = ((List.range L).map fun r => (List.range top).map (byLine u r)) ∧
    lists dithers.val = (List.range (top * n)).map (bySigner u top)

theorem byLine_step (done cur row) (w : Wire) (r e) : byLine (done ++ [cur ++ [row ++ [w]]]) r e =
    byLine (done ++ [cur ++ [row]]) r e ++ if r = cur.length ∧ e = row.length then [w] else [] := by
  simp only [byLine, List.filterMap_append, List.append_assoc, List.append_cancel_left_eq, List.filterMap_cons, List.filterMap_nil]
  rcases lt_trichotomy r cur.length with h | rfl | h
  · simp [List.getElem?_append_left h, h.ne]
  · rcases lt_trichotomy e row.length with g | rfl | g
    · simp [List.getElem?_append_left g, g.ne]
    · simp
    · simp [List.getElem?_eq_none (l := row ++ [w]) (i := e) (by simp; omega), List.getElem?_eq_none g.le, g.ne']
  · simp [List.getElem?_eq_none (l := cur ++ [row ++ [w]]) (i := r) (by simp; omega),
      List.getElem?_eq_none (l := cur ++ [row]) (i := r) (by simp; omega), h.ne']
theorem bySigner_step (done cur row) (w : Wire) {top} (h : row.length < top) (i) : bySigner (done ++ [cur ++ [row ++ [w]]]) top i =
    bySigner (done ++ [cur ++ [row]]) top i ++ if i = top * done.length + row.length then [w] else [] := by
  have key : i = top * done.length + row.length ↔ i / top = done.length ∧ i % top = row.length := by
    constructor
    · rintro rfl
      exact ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h]; rfl, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
    · rintro ⟨a, b⟩; rw [← a, ← b, Nat.div_add_mod]
  simp only [bySigner, key]
  generalize i / top = j
  generalize i % top = e
  rcases lt_trichotomy j done.length with g | rfl | g
  · simp [List.getElem?_append_left g, g.ne]
  · rcases lt_trichotomy e row.length with g | rfl | g
    · simp [List.filterMap_cons, List.getElem?_append_left g, g.ne]
    · simp
    · simp [List.getElem?_eq_none (l := row ++ [w]) (i := e) (by simp; omega), List.getElem?_eq_none g.le, g.ne']
  · simp [List.getElem?_eq_none (l := done ++ [cur ++ [row ++ [w]]]) (i := j) (by simp; omega),
      List.getElem?_eq_none (l := done ++ [cur ++ [row]]) (i := j) (by simp; omega), g.ne']
theorem holds_row {L top n done cur F D} : Holds L top n (done ++ [cur ++ [[]]]) F D ↔ Holds L top n (done ++ [cur]) F D := by
  have a : byLine (done ++ [cur ++ [[]]]) = byLine (done ++ [cur]) := by
    funext r e
    simp only [byLine, List.filterMap_append, List.append_cancel_left_eq, List.filterMap_cons, List.filterMap_nil]
    rcases lt_trichotomy r cur.length with h | rfl | h
    · simp [List.getElem?_append_left h]
    · simp
    · simp [List.getElem?_eq_none (l := cur ++ [[]]) (i := r) (by simp; omega), List.getElem?_eq_none h.le]
  have b : bySigner (done ++ [cur ++ [[]]]) top = bySigner (done ++ [cur]) top := by
    funext i
    simp only [bySigner]
    generalize i / top = j
    rcases lt_trichotomy j done.length with g | rfl | g
    · simp [List.getElem?_append_left g]
    · simp
    · simp [List.getElem?_eq_none (l := done ++ [cur ++ [[]]]) (i := j) (by simp; omega),
        List.getElem?_eq_none (l := done ++ [cur]) (i := j) (by simp; omega)]
  rw [Holds, a, b, Holds]
theorem holds_signer {L top n done F D} : Holds L top n (done ++ [[]]) F D ↔ Holds L top n done F D := by
  have a : byLine (done ++ [[]]) = byLine done := by funext r e; simp [byLine]
  have b : bySigner (done ++ [[]]) top = bySigner done top := by
    funext i
    simp only [bySigner]
    generalize i / top = j
    rcases lt_trichotomy j done.length with g | rfl | g
    · simp [List.getElem?_append_left g]
    · simp
    · simp [List.getElem?_eq_none (l := done ++ [[]]) (i := j) (by simp; omega), List.getElem?_eq_none g.le]
  rw [Holds, a, b, Holds]
theorem range_set {α : Type} (n : ℕ) (f g : ℕ → α) (i : ℕ) (x : α) (h : g i = x) (h' : ∀ j, j ≠ i → g j = f j) :
    ((List.range n).map f).set i x = (List.range n).map g := by
  refine List.ext_getElem (by simp) fun j _ _ => ?_
  by_cases e : i = j
  · subst e; simp [h]
  · simp [List.getElem_set_ne e, h' j (Ne.symm e)]

theorem cell_clone (v : alloc.vec.Vec Wire) : alloc.vec.CloneVec.clone seed_engine.program.Wire.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := seed_engine.program.Wire.Insts.CoreCloneClone.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e]
theorem row_clone (v : alloc.vec.Vec (alloc.vec.Vec Wire)) :
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec seed_engine.program.Wire.Insts.CoreCloneClone) v = ok v := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneallocvecVec seed_engine.program.Wire.Insts.CoreCloneClone).clone)
    (s := v.slice) fun x _ => cell_clone x)
  simp [alloc.vec.CloneVec.clone, e]

variable (W : Words64) {signers : Slice Usize} {top L lanes : Usize} (ht : top.val ≤ 3) (hL : L.val ≤ 5) (hn : signers.val.length ≤ 32)
include W ht hL hn
theorem digits_runs {j r : Usize} {done cur row F D} (hj : j.val = done.length) (hj' : j.val < signers.val.length) (hr : r.val = cur.length)
    (hr' : r.val < L.val) (h : Holds L.val top.val signers.val.length (done ++ [cur]) F D)
    (e : times top.val (source (own signers.val[j.val].val) .Bit lanes.val) c = ok (row, c')) :
    layout.dithered_loop0_loop0_loop0 ⟨0#usize, top⟩ c signers top lanes F D j r ⦃ x =>
      ∃ F' D', x = (c', F', D') ∧ Holds L.val top.val signers.val.length (done ++ [cur ++ [row]]) F' D' ⦄ := by
  unfold layout.dithered_loop0_loop0_loop0
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c x => ∃ F' D', x = (c, F', D') ∧
    Holds L.val top.val signers.val.length (done ++ [cur ++ [pre]]) F' D') (by simp) ⟨_, _, rfl, holds_row.2 h⟩ ?_ ?_
  · rintro i it it' _ pre hk c y d hi n ⟨F, D, rfl, hF, hD⟩ e
    have hi : i.val = pre.length := by simpa using hi
    simp only [List.length_range] at hk
    simp only [source, own, word_of_val] at e
    obtain ⟨x, e1, rfl⟩ := call_ok e
    have lF : F.val.length = L.val := by simpa using congrArg List.length hF
    have lD : D.val.length = top.val * signers.val.length := by simpa [lists] using congrArg List.length hD
    have at1 : top.val * j.val + i.val < top.val * signers.val.length := by nlinarith
    have hrow : lists (F.val[r.val]'(by omega)).val = (List.range top.val).map (byLine (done ++ [cur ++ [pre]]) r.val) := by
      simpa [lF, hr'] using congrArg (·[r.val]?) hF
    have lrow : (F.val[r.val]'(by omega)).val.length = top.val := by simpa [lists] using congrArg List.length hrow
    have hcell : ((F.val[r.val]'(by omega)).val[i.val]'(by omega)).val = byLine (done ++ [cur ++ [pre]]) r.val i.val := by
      simpa [lists, lrow, hi, hk] using congrArg (·[i.val]?) hrow
    have hd : ∀ k (hk : k < D.val.length), D.val[k].val = bySigner (done ++ [cur ++ [pre]]) top.val k := fun k hk => by
      simpa [lists, hk, lD ▸ hk] using congrArg (·[k]?) hD
    simp only [layout.dithered_loop0_loop0_loop0.body, n, bind_tc_ok, unc]
    simp only [slice_index_eq signers j (k := j.val) rfl hj', bind_tc_ok, unc, e1]
    step as ⟨v, back, hv, hback⟩
    subst hv
    step as ⟨v1, back1, hv1, hback1⟩
    subst hv1
    have : ((F.val[r.val]'(by omega)).val[i.val]'(by omega)).val.length ≤ 33 := by
      rw [hcell]; exact (List.length_filterMap_le ..).trans (by simp; omega)
    step as ⟨v2, hv2⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨v3, back2, hv3, hback2⟩
    subst hv3
    have : (D.val[i2.val]'(by omega)).val.length ≤ 5 := by
      rw [hd, bySigner]
      refine (List.length_filterMap_le ..).trans ?_
      rw [show i2.val / top.val = done.length by rw [hi2, hi1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), hj]; rfl]
      simp; omega
    step as ⟨v4, hv4⟩
    refine ⟨_, rfl, _, _, rfl, ?_, ?_⟩
    · rw [hback, alloc.vec.Vec.set_val_eq, List.map_set, hF]
      refine range_set _ _ _ _ _ ?_ fun k hk => List.map_congr_left fun e _ => by simp [byLine_step, ← hr, hk]
      rw [hback1, alloc.vec.Vec.set_val_eq, lists, List.map_set, ← lists, hrow]
      refine (range_set _ _ _ _ _ ?_ fun k hk => by simp [byLine_step, ← hi, hk]).symm
      rw [byLine_step, if_pos ⟨hr, hi⟩, hv2, hcell]
    · rw [hback2, alloc.vec.Vec.set_val_eq, lists, List.map_set, ← lists, hD]
      refine range_set _ _ _ _ _ ?_ fun k hk => ?_
      · rw [bySigner_step _ _ _ _ hk, if_pos (by rw [hi2, hi1, hj, hi]), hv4, hd]
      · rw [bySigner_step _ _ _ _ ‹pre.length < top.val›, if_neg (by rw [← hj, ← hi, ← hi1, ← hi2]; exact hk), List.append_nil]
  · rintro it it' _ n ⟨F, D, rfl, h⟩
    simp only [layout.dithered_loop0_loop0_loop0.body, n, bind_tc_ok, unc, spec_ok]
    exact ⟨_, rfl, _, _, rfl, h⟩
theorem rows_runs {j : Usize} {done cur F D} (hj : j.val = done.length) (hj' : j.val < signers.val.length)
    (h : Holds L.val top.val signers.val.length done F D)
    (e : times L.val (times top.val (source (own signers.val[j.val].val) .Bit lanes.val)) c = ok (cur, c')) :
    layout.dithered_loop0_loop0 ⟨0#usize, L⟩ c signers top lanes F D j ⦃ x =>
      ∃ F' D', x = (c', F', D') ∧ Holds L.val top.val signers.val.length (done ++ [cur]) F' D' ⦄ := by
  unfold layout.dithered_loop0_loop0
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c x => ∃ F' D', x = (c, F', D') ∧
    Holds L.val top.val signers.val.length (done ++ [pre]) F' D') (by simp) ⟨_, _, rfl, holds_signer.2 h⟩ ?_ ?_
  · rintro i it it' _ pre hk c y d hi n ⟨F, D, rfl, h⟩ e
    have hi : i.val = pre.length := by simpa using hi
    simp only [List.length_range] at hk
    simp only [layout.dithered_loop0_loop0.body, n, bind_tc_ok, unc]
    refine spec_bind (digits_runs W ht hL hn hj hj' hi (by omega) h e) ?_
    rintro _ ⟨F', D', rfl, h⟩
    simp only [unc, spec_ok]
    exact ⟨_, rfl, _, _, rfl, h⟩
  · rintro it it' _ n ⟨F, D, rfl, h⟩
    simp only [layout.dithered_loop0_loop0.body, n, bind_tc_ok, unc, spec_ok]
    exact ⟨_, rfl, _, _, rfl, h⟩
theorem dithered_holds {u} (e : (nats signers.val).mapM (fun j => times L.val (times top.val (source (own j) .Bit lanes.val))) c = ok (u, c')) :
    layout.dithered c signers top L lanes ⦃ x d => Holds L.val top.val signers.val.length u x.1 x.2 ∧ d = c' ⦄ := by
  unfold layout.dithered
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec seed_engine.program.Wire.Insts.CoreCloneClone) _ top (cell_clone _) as ⟨v, hv⟩
  step with alloc.vec.from_elem_spec
    (core.clone.CloneallocvecVec (core.clone.CloneallocvecVec seed_engine.program.Wire.Insts.CoreCloneClone)) v L (row_clone v) as ⟨F, hF⟩
  have : top.val * signers.len.val ≤ Usize.max := by have := Nat.mul_le_mul ht hn; scalar_tac
  step as ⟨k, hk⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec seed_engine.program.Wire.Insts.CoreCloneClone) _ k (cell_clone _) as ⟨D, hD⟩
  have h0 : Holds L.val top.val signers.val.length [] F D := by
    refine ⟨?_, ?_⟩
    · rw [hF, show byLine [] = fun _ _ => [] from rfl]; simp [lists, hv, List.map_const']
    · rw [lists, hD, show bySigner [] top.val = fun _ => [] from rfl]; simp [List.map_const', hk]
  have : layout.dithered_loop0 ⟨0#usize, signers.len⟩ c signers top L lanes F D ⦃ x =>
      ∃ F' D', x = (c', F', D') ∧ Holds L.val top.val signers.val.length u F' D' ⦄ := by
    unfold layout.dithered_loop0
    refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c x => ∃ F' D', x = (c, F', D') ∧
      Holds L.val top.val signers.val.length pre F' D') (by simp [nats]) ⟨_, _, rfl, h0⟩ ?_ ?_
    · rintro i it it' _ pre hk c y d hi n ⟨F, D, rfl, h⟩ e
      have hi : i.val = pre.length := by simpa using hi
      simp only [nats, List.length_map, List.getElem_map, ← hi] at hk e
      simp only [layout.dithered_loop0.body, n, bind_tc_ok, unc]
      refine spec_bind (rows_runs W ht hL hn hi hk h e) ?_
      rintro _ ⟨F', D', rfl, h⟩
      simp only [unc, spec_ok]
      exact ⟨_, rfl, _, _, rfl, h⟩
    · rintro it it' _ n ⟨F, D, rfl, h⟩
      simp only [layout.dithered_loop0.body, n, bind_tc_ok, unc, spec_ok]
      exact ⟨_, rfl, _, _, rfl, h⟩
  refine spec_bind this ?_
  rintro _ ⟨F', D', rfl, h⟩
  simpa [unc] using h

theorem dithered_runs {u} (e : (nats signers.val).mapM (fun j => times L.val (times top.val (source (own j) .Bit lanes.val))) c = ok (u, c')) :
    layout.dithered c signers top L lanes ⦃ x d =>
      x.1.val.map (lists ·.val) = ((List.range L.val).map fun line => (List.range top.val).map fun e => u.map fun x => (x[line]!)[e]!) ∧
      lists x.2.val = (u.flatMap fun x => (List.range top.val).map fun e => x.map (·[e]!)) ∧ d = c' ⦄ := by
  have l0 : u.length = signers.val.length := by simpa [nats] using mapM_length e
  have l1 : ∀ x ∈ u, x.length = L.val ∧ ∀ y ∈ x, y.length = top.val := fun x hx => by
    obtain ⟨j, -, c, c', h⟩ := mapM_mem e x hx
    exact ⟨times_length h, fun y hy => by obtain ⟨_, -, _, _, h⟩ := mapM_mem h y hy; exact times_length h⟩
  refine spec_mono (dithered_holds W ht hL hn e) ?_
  rintro ⟨⟨F, D⟩, d⟩ ⟨⟨hF, hD⟩, rfl⟩
  refine ⟨hF.trans (List.map_congr_left fun r hr => List.map_congr_left fun i hi => ?_), hD.trans ?_, rfl⟩
  · rw [byLine, ← List.filterMap_eq_map]
    refine List.filterMap_congr fun x hx => ?_
    have hr : r < x.length := by rw [(l1 x hx).1]; exact List.mem_range.1 hr
    have hi : i < x[r].length := by rw [(l1 x hx).2 _ (List.getElem_mem hr)]; exact List.mem_range.1 hi
    simp [hr, hi]
  · rw [← l0]
    clear l0 e hF hD
    induction u using List.reverseRecOn with
    | nil => simp
    | append_singleton u x ih =>
      rw [List.flatMap_append, ← ih fun y hy => l1 y (by simp [hy]), List.length_append, List.length_singleton, Nat.mul_succ, List.range_add,
        List.map_append, List.map_map, List.flatMap_singleton]
      congr 1
      · refine List.map_congr_left fun i hi => ?_
        have : i / top.val < u.length := Nat.div_lt_of_lt_mul (List.mem_range.1 hi)
        simp [bySigner, List.getElem?_append_left this]
      · refine List.map_congr_left fun i hi => ?_
        have hi := List.mem_range.1 hi
        simp only [Function.comp, bySigner, Nat.mul_add_div (show 0 < top.val by omega), Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
        rw [← List.filterMap_eq_map]
        simp only [Nat.add_zero, List.getElem?_concat_length, Option.getD_some]
        refine List.filterMap_congr fun y hy => ?_
        have : i < y.length := by rw [(l1 x (by simp)).2 y hy]; exact hi
        simp [this]

end Refine.NunatakCores.Proof.Lay
