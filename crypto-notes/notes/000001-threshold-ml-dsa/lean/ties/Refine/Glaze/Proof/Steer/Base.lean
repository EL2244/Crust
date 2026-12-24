import Refine.Glaze.Statement.Parts.Steer
import Refine.Glaze.Proof.Combine
/-! # The table of steering, and shared facts -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop centre1 Poly intProduct)
open Ans (q_eq get_set)
open Comb (vec_read format_set)

/-- A row laid out as (-f, f, -f). -/
def lay (f : ℕ → ℤ) (j : ℕ) : ℤ := if j < 256 then -f j else if j < 512 then f (j - 256) else -f (j - 512)
/-- The table T holds the key S. -/
structure TableIs (T : steer.Table) (S : Steering.Key) : Prop where
  format : S.P = par (setOf T.format) ∧ S.spread = spreadOf T.format
  cell : T.cell.val = S.cell ∧ 0 ≤ S.cell ∧ S.cell < 2 ^ 14
  lens : T.coarse_pos.val.length = S.P.k ∧ T.coarse_neg.val.length = S.P.k ∧ T.second.val.length = S.P.k ∧
    ∀ s < 2, (T.cols.val[s]!).val.length = S.P.k
  cols : ∀ s < 2, ∀ k < S.P.k, ∀ i < 256, (((T.cols.val[s]!).val[k]!).val[i]!).val = S.col s k i ∧ 0 ≤ S.col s k i ∧ S.col s k i < q
  second : ∀ k < S.P.k, ∀ j < 768, (((T.second.val[k]!).val[j]!).val : ℤ) = lay (fun i => phase (S.col 1 k i)) j % 2 ^ 16
  pos : ∀ k < S.P.k, ∀ j < 768, (((T.coarse_pos.val[k]!).val[j]!).val : ℤ) = coarse (lay (fun i => phase (S.col 0 k i)) j)
  neg : ∀ k < S.P.k, ∀ j < 768, (((T.coarse_neg.val[k]!).val[j]!).val : ℤ) = coarse (-lay (fun i => phase (S.col 0 k i)) j)
  t0 : T.t0.val.map ip = S.t0 ∧ S.P.k ≤ T.t0.val.length ∧ ∀ x ∈ T.t0.val, Small 40 (ip x)
  reach : T.reach.1.val * 2 ^ 16 / q / 16 = reach S ∧ 0 ≤ T.reach.1.val ∧ T.reach.1.val < 2 ^ 19 ∧
    T.reach.2.val = reach' S ∧ 0 ≤ reach' S ∧ reach' S < 2 ^ 19

theorem k_le (f : params.Format) : 6 ≤ (par (setOf f)).k ∧ (par (setOf f)).k ≤ 8 := by cases f <;> decide
theorem TableIs.k {T S} (h : TableIs T S) : 6 ≤ S.P.k ∧ S.P.k ≤ 8 := h.format.1 ▸ k_le _
/-- The rows v hold the values f. -/
def Has {ty : Type} [Inhabited ty] (val : ty → ℤ) (v : List (Std.Array ty 256#usize)) (n : ℕ) (f : ℕ → ℕ → ℤ) : Prop :=
  v.length = n ∧ ∀ k < n, ∀ i < 256, val (v[k]!).val[i]! = f k i
abbrev u32 (x : U32) : ℤ := x.val
abbrev i64 (x : I64) : ℤ := x.val
theorem clone_array {ty : Type} {N : Usize} (inst : core.clone.Clone ty) (h : ∀ x, inst.clone x = ok x) (a : Std.Array ty N) :
    (core.clone.CloneArray N inst).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => (h x))
  exact e
/-- vec![[x; 256]; n]. -/
theorem rows_spec {ty : Type} [Inhabited ty] (inst : core.clone.Clone ty) (h : ∀ x, inst.clone x = ok x) (x : ty) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray 256#usize inst) (Array.repeat 256#usize x) n ⦃ v =>
      v.val.length = n.val ∧ ∀ k < n.val, ∀ i < 256, (v.val[k]!).val[i]! = x ⦄ := by
  refine spec_mono (alloc.vec.from_elem_spec _ _ n (clone_array inst h _)) fun u ⟨eu, lu⟩ => ⟨lu, fun k hk i hi => ?_⟩
  rw [eu, getElem!_pos (List.replicate _ _) k (by simpa using hk), List.getElem_replicate, repeat_get _ _ _ hi]
/-- One write into row k. -/
theorem row_set {ty : Type} [Inhabited ty] (v : List (Std.Array ty 256#usize)) (k : ℕ) (hk : k < v.length) (i : Usize) (hi : i.val < 256)
    (x : ty) (k' i' : ℕ) : ((v.set k (v[k].set i x))[k']!).val[i']! = if k' = k ∧ i' = i.val then x else (v[k']!).val[i']! := by
  rw [get_set _ _ _ _ hk]
  by_cases c : k' = k
  · rw [if_pos c, Mldsa.set_get _ _ _ _ hi, c, getElem!_pos v k hk]; simp
  · rw [if_neg c, if_neg (fun h => c h.1)]
theorem rem_euclid_spec (x y : I64) (hy : 0 < y.val) : core.num.I64.rem_euclid x y ⦃ r => r.val = x.val % y.val ⦄ := by
  have h1 := Int.emod_nonneg x.val hy.ne'
  have h2 := Int.emod_lt_of_pos x.val hy
  have hb : IScalar.inBounds .I64 (x.val % y.val) := by
    have := y.hBounds
    simp only [IScalar.inBounds, IScalarTy.I64_numBits_eq] at *
    omega
  have := IScalar.tryMkOpt_eq .I64 (x.val % y.val)
  rw [core.num.I64.rem_euclid, if_neg (by omega), IScalar.tryMk]
  cases h : IScalar.tryMkOpt .I64 (x.val % y.val) with
  | none => rw [h] at this; exact absurd hb this
  | some z => rw [h] at this; exact (spec_ok _).2 this.1
theorem max_spec (x y : I64) : core.cmp.Ord.max.trait_default core.cmp.OrdI64 x y ⦃ r => r.val = max x.val y.val ⦄ := by
  step as ⟨r, e⟩
  rw [e, core.cmp.impls.OrdI64.max]
  split <;> scalar_tac
theorem abs_spec (x : I64) (h : -2 ^ 62 ≤ x.val) : core.num.I64.abs x ⦃ r => r.val = |x.val| ⦄ := by
  unfold core.num.I64.abs
  split
  · step as ⟨y, e⟩
    rw [e, abs_of_neg ‹_›]
  · exact (spec_ok _).2 (abs_of_nonneg (by omega)).symm
/-- A range of signed words steps by one. -/
def Steps {ty : IScalarTy} (inst : core.iter.range.Step (IScalar ty)) : Prop :=
  (∀ r : core.ops.range.Range (IScalar ty), r.start.val < r.end.val → ∃ s : IScalar ty, s.val = r.start.val + 1 ∧
    core.iter.range.IteratorRange.next inst r = ok (some r.start, ⟨s, r.end⟩)) ∧
  ∀ r : core.ops.range.Range (IScalar ty), ¬ r.start.val < r.end.val → core.iter.range.IteratorRange.next inst r = ok (none, r)
theorem steps32 : Steps core.iter.range.StepI32 := by
  refine ⟨fun r h => ?_, fun r h => ?_⟩
  · have h2 : r.start.val + (1#usize : Usize).val ≤ IScalar.max .I32 := by
      have := r.end.hBounds; simp only [IScalar.max, IScalarTy.numBits] at *; scalar_tac
    refine ⟨IScalar.ofIntCore (r.start.val + (1#usize : Usize).val) (by scalar_tac), by simp, ?_⟩
    simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
      core.cmp.PartialOrdI32, core.clone.CloneI32, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI32.lt,
      core.clone.impls.CloneI32.clone, core.iter.range.IScalarStep.forward_checked, dif_pos h2]
    simp [h]
  · simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
      core.cmp.PartialOrdI32, core.clone.CloneI32, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI32.lt]
    simp [h]
theorem steps64 : Steps core.iter.range.StepI64 := by
  refine ⟨fun r h => ?_, fun r h => ?_⟩
  · have h2 : r.start.val + (1#usize : Usize).val ≤ IScalar.max .I64 := by
      have := r.end.hBounds; simp only [IScalar.max, IScalarTy.numBits] at *; scalar_tac
    refine ⟨IScalar.ofIntCore (r.start.val + (1#usize : Usize).val) (by scalar_tac), by simp, ?_⟩
    simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI64, core.iter.range.IScalarStep,
      core.cmp.PartialOrdI64, core.clone.CloneI64, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI64.lt,
      core.clone.impls.CloneI64.clone, core.iter.range.IScalarStep.forward_checked, dif_pos h2]
    simp [h]
  · simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI64, core.iter.range.IScalarStep,
      core.cmp.PartialOrdI64, core.clone.CloneI64, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI64.lt]
    simp [h]
/-- A loop on a range 0..n of signed words. I k s holds before turn k, and a turn may end the loop. -/
theorem signed_loop {ty : IScalarTy} {σ β : Type} {inst : core.iter.range.Step (IScalar ty)} (hi : Steps inst)
    (body : core.ops.range.Range (IScalar ty) × σ → Result (ControlFlow (core.ops.range.Range (IScalar ty) × σ) β))
    (I : ℕ → σ → Prop) (post : β → Prop) (n : ℕ) (b : IScalar ty) (hb : b.val = n)
    (hs : ∀ (k : ℕ) (i : IScalar ty) it it' s, i.val = k → k < n → core.iter.range.IteratorRange.next inst it = ok (some i, it') →
      I k s → body (it, s) ⦃ r => (∃ s', r = cont (it', s') ∧ I (k + 1) s') ∨ ∃ y, r = done y ∧ post y ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next inst it = ok (none, it') → I n s →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) (a : IScalar ty) (ha : a.val = 0) (s : σ) (h0 : I 0 s) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => (x.1.end.val - x.1.start.val).toNat)
    (fun x => x.1.end = b ∧ ∃ k : ℕ, (x.1.start.val : ℤ) = (k : ℤ) ∧ k ≤ n ∧ I k x.2) _ _ _ ?_ ⟨rfl, 0, ha, Nat.zero_le _, h0⟩
  rintro ⟨it, s⟩ ⟨e, k, hk, hle, hI⟩
  dsimp only at e hk hI
  by_cases c : k < n
  · obtain ⟨a', ea, en⟩ := hi.1 it (by rw [e, hb, hk]; exact_mod_cast c)
    refine spec_mono (hs k _ it _ s hk c en hI) ?_
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · refine ⟨⟨e, k + 1, by show a'.val = _; rw [ea, hk]; push_cast; rfl, c, h⟩, ?_⟩
      show (it.end.val - a'.val).toNat < (it.end.val - it.start.val).toNat
      rw [ea, e, hb, hk]; omega
    · exact h
  · obtain rfl : k = n := by omega
    refine spec_mono (hd it _ s (hi.2 it (by rw [e, hb, hk]; omega)) hI) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

end Refine.Glaze.Steer
