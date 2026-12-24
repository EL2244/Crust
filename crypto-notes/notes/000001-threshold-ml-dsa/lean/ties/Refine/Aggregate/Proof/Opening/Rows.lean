import Refine.Aggregate.Proof.Opening.Abs
import Rust.AggregateVerify.Funs.OuterOpening
open Aggregate.Reader aggregate_verify.outer.opening aggregate_verify.outer.params

namespace Refine.Aggregate.Opening
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading aggregate_verify
open Refine.Aggregate.Math.Opening Refine.Aggregate.Math.Rows
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Field (range_loop min_usize_spec two_pt_map two_idx_spec)

theorem rows_getD (l : List U64) {i : ℕ} (h : i < l.length) : (ln l).getD i 0 = l[i].val := by
  simp [List.getD_eq_getElem?_getD, h]

theorem rows_samples : SAMPLES.val = 5 := by simp [SAMPLES]

theorem rows_ln_push (l : List U64) (x : U64) : ln (l ++ [x]) = ln l ++ [x.val] := by simp

theorem rows_set {α : Type} [Inhabited α] (l : List α) (x : α) {i j : ℕ} (h : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  by_cases e : j = i
  · subst e; simp [h]
  · simp [e, List.getElem!_eq_getElem?_getD]

@[step] theorem least_from_spec (xs : Slice U64) (floor : U64) :
    least_from xs floor ⦃ r => r.val = leastFrom (ln xs.val) floor.val (2 ^ 64 - 1) ⦄ := by
  unfold least_from least_from_loop
  refine range_loop _ xs.val.length (fun q (l : U64) => l.val = leastLoop (ln xs.val) floor.val (2 ^ 64 - 1) q)
    _ _ _ (by simp) (by simp) (by simp [leastLoop, core.num.U64.MAX, U64.rMax]) ?_ ?_
  · rintro i it it' s hi eq h
    unfold least_from_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    have hg := rows_getD xs.val hi
    step as ⟨x, hx⟩
    rw [leastLoop, hg, ← h, ← hx]
    split
    · step as ⟨y, hy⟩
      split
      · step as ⟨z, hz⟩
        exact ⟨z, rfl, by rw [if_pos (by scalar_tac), hz, hx]⟩
      · exact (spec_ok _).2 ⟨s, rfl, by rw [if_neg (by scalar_tac)]⟩
    · exact (spec_ok _).2 ⟨s, rfl, by rw [if_neg (by scalar_tac)]⟩
  · rintro it s eq h
    unfold least_from_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by rw [h, leastFrom, List.length_map]⟩

@[step] theorem distinct_rows_spec (xs : Slice U64) (h : ∀ x ∈ xs.val, x.val < 2 ^ 64 - 1) :
    distinct_rows xs ⦃ v => ln v.val = (ln xs.val).toFinset.sort (· ≤ ·) ⦄ := by
  unfold distinct_rows distinct_rows_loop
  refine spec_bind (least_from_spec xs 0#u64) fun n0 h0 => ?_
  have hx : ∀ x ∈ ln xs.val, x < 2 ^ 64 - 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h y hy
  have hM : core.num.U64.MAX.val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax]
  refine loop.spec_decr_nat (fun x => xs.val.length - x.1.val.length)
    (fun x => ∃ floor, ln x.1.val ++ rowsFrom (ln xs.val) floor = rowsFrom (ln xs.val) 0 ∧
      x.2.val = leastFrom (ln xs.val) floor (2 ^ 64 - 1)) _ _ _ ?_
    ⟨0, by simp [alloc.vec.Vec.with_capacity], by simpa using h0⟩
  rintro ⟨out, next⟩ ⟨floor, h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold distinct_rows_loop.body
  split
  · rename_i hlt
    have hlt' : leastFrom (ln xs.val) floor (2 ^ 64 - 1) < 2 ^ 64 - 1 := by rw [← h2, ← hM]; exact hlt
    rw [rowsFrom_step hlt', ← h2] at h1
    have hl := congrArg List.length h1
    have hle := rowsFrom_length_le (ln xs.val) 0
    simp only [List.length_append, List.length_map, List.length_cons] at hl hle
    have hxs : xs.val.length ≤ Usize.max := by scalar_tac
    rw [← h2] at hlt'
    refine spec_bind (alloc.vec.Vec.push_spec out next (by omega)) fun o1 ho1 => ?_
    step as ⟨i, hi⟩
    refine spec_bind (least_from_spec xs i) fun n1 hn1 => (spec_ok _).2 ⟨⟨next.val + 1, ?_, by rw [hn1, hi]⟩, ?_⟩
    · rw [← h1, ho1]; simp
    · simp only [ho1, List.length_append, List.length_singleton]; omega
  · rename_i hlt
    have hlt' : ¬ leastFrom (ln xs.val) floor (2 ^ 64 - 1) < 2 ^ 64 - 1 := by rw [← h2, ← hM]; exact hlt
    rw [rowsFrom_end hx hlt', List.append_nil, rowsFrom_zero] at h1
    exact (spec_ok _).2 h1

@[step] theorem place_spec (l : Slice U64) (x : U64) (hl : (ln l.val).Pairwise (· < ·)) (hx : x.val ∈ ln l.val) :
    place l x ⦃ j => j.val < l.val.length ∧ j.val = (ln l.val).idxOf x.val ⦄ := by
  unfold place place_loop
  refine loop.spec_decr_nat (fun j => l.val.length - j.val)
    (fun j => j.val ≤ l.val.length ∧ ∀ i < j.val, (ln l.val).getD i 0 < x.val) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro j ⟨h1, h2⟩
  have fin : ¬ (j.val < (ln l.val).length ∧ (ln l.val).getD j.val 0 < x.val) →
      j.val < l.val.length ∧ j.val = (ln l.val).idxOf x.val := fun e => by
    have := place_of_loop hl hx (by simpa using h1) h2 e
    exact ⟨by simpa using this.1, this.2.2⟩
  unfold place_loop.body
  dsimp only
  split
  · have hj : j.val < l.val.length := by scalar_tac
    have hg := rows_getD l.val hj
    step as ⟨y, hy⟩
    split
    · step as ⟨j1, hj1⟩
      refine ⟨by omega, fun i hi => ?_, by omega⟩
      by_cases e : i = j.val
      · rw [e, hg, ← hy]; scalar_tac
      · exact h2 i (by omega)
    · exact (spec_ok _).2 (fin fun e => by rw [hg, ← hy] at e; scalar_tac)
  · exact (spec_ok _).2 (fin fun e => by rw [List.length_map] at e; scalar_tac)

@[step] theorem query_rows_spec (index : Slice U64) (t depth : Usize) (h : index.val.length = (t.val + 1) / 2)
    (hd : depth.val ≤ 32) :
    query_rows index t depth ⦃ v => ln v.val = (List.range t.val).map (queryRow (ln index.val) depth.val) ⦄ := by
  unfold query_rows query_rows_loop
  refine range_loop _ t.val (fun q (v : Vec U64) => ln v.val = (List.range q).map (queryRow (ln index.val) depth.val))
    _ _ _ rfl (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro q it it' v hq eq hv
    unfold query_rows_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    obtain ⟨b0, b1, b2⟩ := query_bounds hq
    rw [← h] at b0 b1 b2
    have hlen : v.val.length = q.val := by simpa using congrArg List.length hv
    have hI : index.len.val = index.val.length := by simp
    step as ⟨i1, hi1⟩
    rw [hI] at hi1
    step as ⟨i2, hi2⟩
    step as ⟨i4, hi4⟩
    rw [hI] at hi4
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    have hp : 2 ^ depth.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hd
    have h0 : 0 < 2 ^ depth.val := by positivity
    have h7 : i7.val = 2 ^ depth.val := by
      rw [hi7, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    refine spec_bind (alloc.vec.Vec.push_spec v i9 (by scalar_tac)) fun v1 hv1 => (spec_ok _).2 ⟨v1, rfl, ?_⟩
    rw [hv1, List.range_succ, List.map_append, rows_ln_push, hv, List.map_singleton]
    congr 2
    rw [queryRow, List.length_map, rows_getD _ b1, hi9, UScalar.val_and, hi6, hi8, h7, hi5, hi4, hi2]
    simp only [hi1]
  · rintro it s eq h
    unfold query_rows_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, h⟩

theorem rows_differ_inner (p : Array (Array S2 2#usize) 5#usize) (s : Usize) (hs : s.val < 5) (all : Bool)
    (h : all = true ↔ Differ (fun i => toE2 p.val[i]!.val[0]!) s.val 0) :
    differ_loop0_loop0 { start := 0#usize, «end» := s } p all s
      ⦃ r => r = true ↔ Differ (fun i => toE2 p.val[i]!.val[0]!) s.val s.val ⦄ := by
  unfold differ_loop0_loop0
  refine range_loop _ s.val (fun j (b : Bool) => b = true ↔ Differ (fun i => toE2 p.val[i]!.val[0]!) s.val j)
    _ _ _ rfl (by simp) h ?_ ?_
  · rintro j it it' b hj eq hb
    unfold differ_loop0_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine spec_bind (two_idx_spec p j (by scalar_tac)) fun a ha => ?_
    refine spec_bind (two_idx_spec a 0#usize (by simp)) fun s1 h1 => ?_
    refine spec_bind (two_idx_spec p s (by scalar_tac)) fun a1 ha1 => ?_
    refine spec_bind (two_idx_spec a1 0#usize (by simp)) fun s2 h2 => ?_
    refine spec_bind (S2_ne_default_spec s1 s2) fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hb, hc, differ_step, h1, h2, ha, ha1]
    rfl
  · rintro it b eq hb
    unfold differ_loop0_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨b, rfl, hb⟩

@[step] theorem differ_spec (p : Array (Array S2 2#usize) 5#usize) :
    differ p ⦃ r => r = true ↔ Distinct (pairs5 p) ⦄ := by
  unfold differ differ_loop0
  refine range_loop _ 5 (fun s (b : Bool) => b = true ↔ Differ (fun i => toE2 p.val[i]!.val[0]!) s 0)
    _ _ _ rows_samples (by simp) (iff_of_true rfl (differ_start _)) ?_ ?_
  · rintro s it it' b hs eq hb
    unfold differ_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine spec_bind (rows_differ_inner p s hs b hb) fun c hc => (spec_ok _).2 ⟨c, rfl, ?_⟩
    rw [hc, differ_next]
  · rintro it b eq hb
    unfold differ_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨b, rfl, hb.trans (differ_end _ (pairs5 p) fun _ => rfl)⟩

@[step] theorem pairs_spec (b : Slice S2) (h : 10 ≤ b.val.length) :
    pairs b ⦃ p => pairs5 p = fun s => (pt (l2 b.val) (2 * s.val), pt (l2 b.val) (2 * s.val + 1)) ⦄ := by
  unfold pairs pairs_loop
  refine range_loop _ 5 (fun s (p : Array (Array S2 2#usize) 5#usize) => ∀ i < s,
      (toE2 p.val[i]!.val[0]!, toE2 p.val[i]!.val[1]!) = (pt (l2 b.val) (2 * i), pt (l2 b.val) (2 * i + 1)))
    _ _ _ rows_samples (by simp) (by simp) ?_ ?_
  · rintro s it it' p hs eq hp
    unfold pairs_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨y, hy⟩
    refine spec_bind (Array.update_spec p s _ (by scalar_tac)) fun a ha => (spec_ok _).2 ⟨a, rfl, fun j hj => ?_⟩
    have hl : p.val.length = 5 := by simp
    rw [ha, Array.set_val_eq, rows_set _ _ (by omega)]
    by_cases e : j = s.val
    · have e1 : pt (l2 b.val) (2 * j) = toE2 x := by
        rw [hx, ← two_pt_map toE2 _ _ (by omega), hi, e]; rfl
      have e2 : pt (l2 b.val) (2 * j + 1) = toE2 y := by
        rw [hy, ← two_pt_map toE2 _ _ (by omega), hi2, hi1, e]; rfl
      rw [if_pos e, e1, e2]
      simp [Array.make]
    · rw [if_neg e]
      exact Prod.mk.inj (hp j (by omega))
  · rintro it p eq hp
    unfold pairs_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨p, rfl, funext fun s => hp s.val s.2⟩

end Refine.Aggregate.Opening
