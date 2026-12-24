import Refine.GlazeKeygen.Proof.Begin
import Refine.GlazeKeygen.Proof.Points
/-! # The openings and their tests -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (run_bind run_need run_map run_pure run_orElse run_take run_done run_within branch_ok branch_err residual_err take need within done)
open Refine.Pingo.Sto (cell vget vmut sget aget grid_spec bang_set)
open ControlFlow
namespace Cer
theorem packed_val : store.PACKED.val = 736 := by simp [store.PACKED]
theorem centred_le {c : Class} (f : Facts c) : c.centred ≤ 15 ∧ c.polys ≤ 15 ∧ c.par.k ≤ 8 := by
  have := f.sizes
  unfold Class.centred Class.polys
  split <;> omega
theorem any_ne {α : Type} [DecidableEq α] (f : α → α → Result Bool) (h : ∀ x y, f x y = ok (decide (x ≠ y))) : ∀ u v : List α, u.length = v.length →
    (u.zip v).anyM (m := Result) (fun x => match x with | (a, b) => f a b) = ok (decide (u ≠ v))
  | [], [], _ => by simp [pure]
  | a :: u, b :: v, e => by
    rw [List.zip_cons_cons, List.anyM]
    dsimp only
    rw [h, bind_tc_ok]
    by_cases c : a = b
    · simpa [c] using any_ne f h u v (by simpa using e)
    · simp [c, pure]
theorem all_eq {α : Type} [DecidableEq α] (f : α → α → Result Bool) (h : ∀ x y, f x y = ok (decide (x ≠ y))) : ∀ u v : List α, u.length = v.length →
    (u.zip v).allM (m := Result) (fun x => match x with | (a, b) => do let c ← f a b; ok (decide ¬ c = true)) = ok (decide (u = v))
  | [], [], _ => by simp [pure]
  | a :: u, b :: v, e => by
    rw [List.zip_cons_cons, List.allM]
    dsimp only
    rw [h, bind_tc_ok, bind_tc_ok]
    by_cases c : a = b
    · simpa [c] using all_eq f h u v (by simpa using e)
    · simp [c, pure]
theorem poly_ne (a b : Poly) : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU32 a b = ok (decide (a ≠ b)) := by
  have e : a = b ↔ a.val = b.val := ⟨congrArg _, Aeneas.Std.Array.ext _ _⟩
  have u (x y : U32) : core.cmp.PartialEqU32.ne x y = ok (decide (x ≠ y)) := by simp
  unfold core.array.equality.PartialEqArray.ne core.array.equality.PartialEqArray.eq
  rw [if_pos (by simp), all_eq _ u _ _ (by simp)]
  simp [e]
theorem has_eq {v v' : List Poly} {n g g'} (h : Has v n g) (h' : Has v' n g') : v = v' ↔ ∀ e < 256 * n, g e = g' e := by
  refine ⟨fun c e he => by rw [← (h.2 e he).2, c, (h'.2 e he).2], fun c => List.ext_getElem (h.1.trans h'.1.symm) fun j a b => ?_⟩
  have hj : j < n := h.1 ▸ a
  refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) fun i p p' => ?_)
  have hi : i < 256 := by simpa using p
  have x := h.at hj hi
  have y := h'.at hj hi
  rw [cell, list_at _ _ a, list_at _ _ p] at x
  rw [cell, list_at _ _ b, list_at _ _ p'] at y
  have := (ZMod.natCast_eq_natCast_iff' _ _ q).1 (x.2.trans ((c _ (by omega)).trans y.2.symm))
  rw [Nat.mod_eq_of_lt x.1, Nat.mod_eq_of_lt y.1] at this
  exact UScalar.eq_of_val_eq this
theorem app (hw : Words64) (v : Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ 2 ^ 60) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  have := Pingo.Words64.max hw
  step as ⟨r, e⟩; exact e
/-- One opening. -/
def opener (s : Setup) (sid listed : Bytes) (j : ℕ) : P ((ℕ → Fq) × (ℕ → Fq)) := do
  let op ← take s.opening
  need (hashed "glaze/key-commit" (sid ++ two j ++ op) 64 = slice listed 64 j) .Test
  within (op.take (s.opening - 32)) do pure (← unpack s.c.centred, ← unpack s.c.par.k)
variable [pingo.Keys]

theorem long_spec (v : Slice Poly) {n g} (h : Has v.val n g) : run.long v ⦃ b => (b = true ↔ ∃ e < 256 * n, 2 ^ 18 ≤ |(g e).valMinAbs|) ⦄ := by
  have ce : run.CENTRE ⦃ c => c.val = 2 ^ 18 ⦄ := by unfold run.CENTRE; step as ⟨c, e⟩; rw [e]; simp [I32.size, I32.numBits]; decide
  have lv : v.len.val = n := by simp [h.1]
  unfold run.long run.long_loop0
  refine index_loop _ (fun j (b : Bool) => (b = true ↔ ∃ e < 256 * j, 2 ^ 18 ≤ |(g e).valMinAbs|)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' b hj e p
    rw [lv] at hj
    simp only [run.long_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have : run.long_loop0_loop0 ⟨0#usize, 256#usize⟩ v b j ⦃ c => (c = true ↔ ∃ e < 256 * (j.val + 1), 2 ^ 18 ≤ |(g e).valMinAbs|) ⦄ := by
      unfold run.long_loop0_loop0
      refine index_loop _ (fun i (b : Bool) => (b = true ↔ ∃ e < 256 * j.val + i, 2 ^ 18 ≤ |(g e).valMinAbs|)) _ _ _ _ (by simp) p ?_ ?_
      · rintro i it it' b hi e p
        have hi : i.val < 256 := hi
        simp only [run.long_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        step with sget v j (by rw [h.1]; exact hj) as ⟨a, ea⟩
        step with aget a i hi as ⟨y, ey⟩
        have m := h.at hj hi
        rw [cell, ← ea, ← ey] at m
        step with Mldsa.centre_spec y m.1 as ⟨z, ez⟩
        have ez : z.val = (g (256 * j.val + i.val)).valMinAbs := by rw [ez, ← m.2, ← modpm_eq, Nat.mod_eq_of_lt m.1]
        have bd := ZMod.natAbs_valMinAbs_le (g (256 * j.val + i.val))
        have : core.num.I32.abs z ⦃ w => w.val = |z.val| ⦄ := by
          unfold core.num.I32.abs
          simp only [q] at bd
          split
          · step as ⟨w, hw⟩
            rw [hw, abs_of_neg ‹_›]
          · exact (spec_ok _).2 (abs_of_nonneg (by omega)).symm
        step with this as ⟨w, ew⟩
        step with ce as ⟨c, ec⟩
        refine ⟨_, rfl, ?_⟩
        rw [Bool.or_eq_true, p, ← Nat.add_assoc, Nat.exists_lt_succ_right, decide_eq_true_iff, ge_iff_le, IScalar.le_equiv, ec, ew, ez]
      · rintro it it' b e p
        simp only [run.long_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, p⟩
    step with this as ⟨c, hc⟩
    exact ⟨_, rfl, hc⟩
  · rintro it it' b e p
    simp only [run.long_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, lv ▸ p⟩
theorem aligned_spec (v : Slice (Vec Poly)) (t : Usize) (n : ℕ) (y : ℕ → ℕ → Fq) (ht : 1 ≤ t.val ∧ t.val ≤ v.length ∧ v.length ≤ 25)
    (hv : ∀ j < v.length, Has (v.val[j]!).val n (y j)) :
    run.aligned v t ⦃ b => (b = true ↔ ∀ j < v.length, ∀ e < 256 * n, through t.val (y · e) (j + 1) = y j e) ⦄ := by
  have lv : v.length = v.val.length := rfl
  unfold run.aligned run.aligned_loop
  refine span_scan stepsSize _ (fun k => ∀ j < k, ∀ e < 256 * n, through t.val (y · e) (j + 1) = y j e) _ _ _
    (fun j hj e _ => through_node (by omega) (y · e) hj) ?_ ?_
  · intro j it it' _ hj e p
    have hj : j.val < v.val.length := by simpa using hj
    have cj := Pingo.Sto.cast_small (b := .U32) j (by omega) (by simp)
    simp only [run.aligned_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i, ei⟩
    step with through_spec v t i n y ⟨ht.1, ht.2.1, by omega⟩ (by omega) hv as ⟨a, ha⟩
    step with sget v j hj as ⟨b, eb⟩
    have hb := eb ▸ hv j.val hj
    have iff := has_eq ha hb
    rw [ei, cj, Nat.cast_add, Nat.cast_one] at iff
    unfold alloc.vec.partial_eq.PartialEqVec.ne
    rw [if_pos (ha.1.trans hb.1.symm), any_ne _ poly_ne _ _ (ha.1.trans hb.1.symm), bind_tc_ok]
    split
    · rename_i c
      exact (spec_ok _).2 (.inr ⟨_, rfl, by simpa using ⟨j.val, hj, by simpa [iff] using c⟩⟩)
    · rename_i c
      exact (spec_ok _).2 (.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨p, by simpa [iff] using c⟩⟩)
  · intro it it' e p
    simp only [run.aligned_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [max_eq_right (by simpa using ht.2.1)] at p
    exact (spec_ok _).2 ⟨_, rfl, by simpa using p⟩
/-- A loop that joins row l of t with row l of u, for each l below n. -/
theorem rows_loop {β : Type} (op : Fq → Fq → Fq) (f : Poly → Poly → Result Poly)
    (hf : ∀ a b, Mldsa.Red a → Mldsa.Red b → f a b ⦃ r => Mldsa.Red r ∧ Mldsa.rq r = Vector.zipWith op (Mldsa.rq a) (Mldsa.rq b) ⦄)
    (body : Span × Vec Poly → Result (ControlFlow (Span × Vec Poly) β)) (out : Vec Poly → β) (u t : Vec Poly) (n : Usize) {g g'}
    (ht : Has t.val n.val g) (hu : Has u.val n.val g') (hs : ∀ l it it' v, nextOf it = ok (some l, it') → body (it, v) = do
      let (a, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Poly) v l
      let a1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Poly) u l
      let a2 ← f a a1
      ok (cont (it', back a2))) (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (.done (out v))) :
    loop body (⟨0#usize, n⟩, t) ⦃ r => ∃ v, r = out v ∧ Has v.val n.val fun c => op (g c) (g' c) ⦄ := by
  refine index_loop _ (fun l (v : Vec Poly) => Has v.val n.val fun c => if c / 256 < l then op (g c) (g' c) else g c)
    _ _ _ _ (by simp) (ht.congr fun _ _ => (if_neg (Nat.not_lt_zero _)).symm) ?_ ?_
  · rintro l it it' v hl e p
    rw [hs l it it' v e]
    refine spec_bind (vmut v l (by rw [p.1]; exact hl)) ?_
    rintro ⟨a, back⟩ ⟨rfl, hb⟩
    simp only [uncurry_apply_pair]
    refine spec_bind (vget u l (by rw [hu.1]; exact hl)) ?_
    rintro _ rfl
    exact spec_bind (hf _ _ (p.red hl) (hu.red hl)) fun r ⟨u1, u2⟩ => (spec_ok _).2 ⟨_, rfl, hb r ▸ Has.row' op _ hl p _ r (fun i hi => (hu.at hl hi).2) u1 u2⟩
  · rintro it it' v e p
    rw [hd it it' v e]
    exact (spec_ok _).2 ⟨_, rfl, v, rfl, p.congr fun c hc => if_pos (by omega)⟩
/-- What the openings leave: the sum of the first parts, and the images. -/
def Opened (s : Setup) (y : List ((ℕ → Fq) × (ℕ → Fq))) (sums : Vec Poly) (images : Vec (Vec Poly)) : Prop :=
  Has sums.val s.c.centred (fun e => (y.map (·.1 e)).sum) ∧ images.val.length = y.length ∧ ∀ j < y.length, Has (images.val[j]!).val s.c.par.k y[j]!.2
theorem opened_runs (hw : Words64) {x s} (h : IsSetup x s) (sid : Digest) (listed openings : Slice U8) (hl : listed.length = 64 * s.c.N) :
    Runs (run.opened x sid listed openings) ((range s.c.N).mapM (opener s (bytes sid.val) (bytes listed.val)) (bytes openings.val)).run fun r y =>
      match y with
      | .ok v => if v.2 = [] then ∃ a b, r = .Ok (a, b) ∧ v.1.length = s.c.N ∧ Opened s v.1 a b else r = .Err .Malformed
      | .error e => r = .Err e := by
  have F := h.cls.facts
  have f := centred_le F; have pv := packed_val; have N := F.sizes.2.2.1
  have ll : listed.val.length = 64 * s.c.N := hl
  have op : s.opening = 736 * (s.c.centred + s.c.par.k) + 32 := rfl
  have mx := Pingo.Words64.max hw
  unfold run.opened run.opened_loop0
  refine Glaze.Runs.step ?_; step with Pingo.reader_new_spec openings as ⟨r, _, hr⟩
  refine Glaze.Runs.step (spec_mono h.opened fun polys ep => ?_)
  refine Glaze.Runs.step (spec_mono h.cls.parts ?_)
  rintro ⟨l, k⟩ ⟨-, (ek : k.val = _)⟩
  simp only [uncurry_apply_pair]
  refine Glaze.Runs.step ?_; step as ⟨first, ef⟩
  have ef : first.val = s.c.centred := by omega
  refine Glaze.Runs.step (spec_mono (grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 first) fun g ⟨g1, g2⟩ => ?_)
  refine Glaze.Runs.step (spec_mono h.cls.n fun n en => ?_)
  rw [← en]
  refine Pingo.mapM_loop _ _ (fun ys m (z : Slice U8 × Usize × Vec Poly × Vec (Vec Poly)) => Left ⟨z.1, z.2.1⟩ m ∧ Opened s ys z.2.2.1 z.2.2.2) _ n _ _
    ⟨hr, ⟨g1.trans ef, fun c hc => by rw [g2 _ (by omega) _ (by omega)]; exact ⟨by decide, rfl⟩⟩, rfl, by simp⟩ ?_ ?_
  · rintro j it it' ⟨b, a, st, im⟩ ys m hj e ly ⟨q1, q2, q3, q4⟩
    dsimp only at q1 q2 q3 q4
    simp only [run.opened_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine Glaze.Runs.step ?_; step as ⟨i1, e1⟩
    refine Glaze.Runs.step ?_; step as ⟨i2, e2⟩
    unfold opener
    rw [run_bind]
    refine (Pingo.Kg.take_at q1 i2 s.opening (by rw [e2, e1, pv, ep, op])).bind (fun o r1 _ m1 _ ho h1 _ => ?_) fun e _ _ => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok (by first | exact ⟨_, rfl, rfl⟩ | rfl)
    obtain ⟨rfl, lo⟩ := ho
    have lo' : o.val.length = s.opening := by simpa using lo
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Glaze.Runs.step ?_; step with number_spec j as ⟨w, ew⟩
    refine Glaze.Runs.step (spec_mono (hash_spec "glaze/key-commit" _ (labels _ (by decide)) _) fun y hy => ?_)
    refine Glaze.Runs.step ?_; step with Pingo.Kg.digest64_spec hy as ⟨d, hd⟩
    refine Glaze.Runs.step ?_; step as ⟨i3, e3⟩
    refine Glaze.Runs.step ?_; step as ⟨i4, e4⟩
    refine Glaze.Runs.step ?_; step as ⟨i5, e5⟩
    refine Glaze.Runs.step ?_; step as ⟨u, hu, _⟩
    have ed : bytes d.val = hashed "glaze/key-commit" (bytes sid.val ++ two j.val ++ bytes o.val) 64 := by rw [hd]; simp [ew]
    rw [Array.Insts.CoreCmpPartialEqSlice.ne, Pingo.Kg.same_list, ed, hu, Pingo.Kg.cut_slice _ 64 j.val _ _ e3 (by omega), run_bind, run_need,
      Option.bind_eq_bind, Option.bind_some]
    by_cases c : hashed "glaze/key-commit" (bytes sid.val ++ two j.val ++ bytes o.val) 64 = slice (bytes listed.val) 64 j.val
    swap
    · rw [decide_eq_false c, if_neg c]; simp only [map_eq_pure_bind, bind_tc_ok, pure_bind, Bool.not_false, if_true]
      exact Glaze.Runs.ok (by first | exact ⟨_, rfl, rfl⟩ | rfl)
    rw [decide_eq_true c, if_pos c]
    simp only [map_eq_pure_bind, bind_tc_ok, pure_bind, Bool.not_true, Bool.false_eq_true, if_false]
    refine Glaze.Runs.step ?_; step as ⟨i6, e6⟩
    refine Glaze.Runs.step ?_; step as ⟨s5, es5, ls5⟩
    have e6 : i6.val = 736 * s.c.centred := by rw [e6, pv, ef]
    obtain ⟨s6, es6⟩ : ∃ t : Slice U8, t.val = o.val.slice (736 * s.c.centred) (736 * (s.c.centred + s.c.par.k)) :=
      ⟨.from _ (by simp [List.slice]; omega), Slice.from_val ..⟩
    have l6 : s6.length = 736 * s.c.par.k := by rw [Slice.length, es6]; simp [List.slice]; omega
    have split : (bytes o.val).take (s.opening - 32) = bytes s5.val ++ (bytes s6.val ++ []) := by
      rw [es5, es6, List.slice, List.slice, e6, List.append_nil, ← bytes_append, ← bytes_take, List.drop_zero, Nat.sub_zero, op, Nat.add_sub_cancel,
        show 736 * (s.c.centred + s.c.par.k) = 736 * s.c.centred + 736 * s.c.par.k by omega, List.take_add, Nat.add_sub_cancel_left]
    rw [run_within, split, run_bind, Option.bind_eq_bind, Option.map_bind]
    refine Glaze.Runs.bind (unpack_spec hw s5 s.c.centred (by rw [ls5]; omega) (by omega) _) ?_
    rintro (p1 | e) (e' | ⟨y1, t⟩) - hy
    · exact hy.elim
    rotate_left
    · cases (show e = e' from hy); simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok (by first | exact ⟨_, rfl, rfl⟩ | rfl)
    · exact hy.elim
    obtain ⟨h5, rfl⟩ := hy
    simp only [branch_ok, bind_tc_ok, Function.comp]
    refine Glaze.Runs.step ?_; step as ⟨i7, e7⟩
    refine Glaze.Runs.step ?_; step as ⟨i8, e8⟩
    refine Glaze.Runs.step ?_; step as ⟨s7, es7, _⟩
    obtain rfl : s7 = s6 := by rw [Slice.eq_iff, es7, es6, e7, e8, pv, ef, ep]
    rw [run_bind, Option.bind_eq_bind, Option.map_bind]
    refine Glaze.Runs.bind (unpack_spec hw s7 s.c.par.k l6 (by omega) _) ?_
    rintro (p2 | e) (e' | ⟨y2, t⟩) - hy
    · exact hy.elim
    rotate_left
    · cases (show e = e' from hy); simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok (by first | exact ⟨_, rfl, rfl⟩ | rfl)
    · exact hy.elim
    obtain ⟨h6, rfl⟩ := hy
    simp only [branch_ok, bind_tc_ok, Function.comp, run_pure, Pingo.Sto.run_pure', Option.map_some, if_true]
    refine Glaze.Runs.some ?_
    step as ⟨im', ei⟩
    refine spec_bind (rows_loop (· + ·) _ Mldsa.add_assign_spec _ (fun v => (r1.b, r1.at, v)) p1 st first (ef ▸ q2) (ef ▸ h5)
      (fun _ _ _ _ e => by simp only [run.opened_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair])
      fun _ _ _ e => by simp only [run.opened_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]) ?_
    rintro _ ⟨v, rfl, hv⟩
    refine (spec_ok _).2 ⟨_, rfl, h1, (ef ▸ hv).congr fun c _ => by simp, by simp [ei, q3], fun i hi => ?_⟩
    dsimp only
    rw [ei]
    rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi) with hi | rfl
    · rw [list_at _ i (by simp; omega), list_at _ i (by simp; omega), List.getElem_append_left (by omega), List.getElem_append_left hi,
        ← list_at _ i (by omega), ← list_at _ i hi]
      exact q4 i hi
    · rw [list_at _ _ (by simp; omega), list_at _ _ (by simp), List.getElem_append_right (by omega), List.getElem_append_right le_rfl]
      simpa [q3] using h6
  · rintro it it' ⟨b, a, st, im⟩ ys m e ly ⟨q1, q2⟩
    simp only [run.opened_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with Pingo.done_spec q1 as ⟨d, hd⟩
    rw [hd]
    split
    · simp only [branch_ok, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, _, _, rfl, ly, q2⟩
    · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by first | exact ⟨_, rfl, rfl⟩ | rfl)
end Cer

end Refine.GlazeKeygen
