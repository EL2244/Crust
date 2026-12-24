import Refine.Aggregate.Proof.Layers.Fe
import Refine.Aggregate.Proof.Layers.Round
import Refine.Aggregate.Proof.Opening.Fold
import Refine.Aggregate.Proof.Opening.MathCore
import Refine.Aggregate.Proof.Rounds.Rounds
import Refine.Aggregate.Proof.Table.MathPoints
import Refine.Aggregate.Statement.Systems
import Rust.AggregateVerify.Funs.OuterSteps
open Aggregate.Circuit Aggregate.Iop.Fields Aggregate.Reader Refine.Aggregate.Field Refine.Aggregate.Layers Refine.Aggregate.Math aggregate_verify.layout aggregate_verify.outer.steps aggregate_verify.subfield

namespace Refine.Aggregate.Opening
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading aggregate_verify
open Refine.Aggregate.Math.Opening Refine.Aggregate.Math.Rows Refine.Aggregate.Math.Steps
open Aggregate.Iop.Fields (K E2 E4)

structure BatchRel (S : Sys K E2 E4) (rp : ℕ → E2) (b : outer.steps.Batch) (o : E2 × ((ℕ → E2) → E2)) : Prop where
  claim : toE2 b.claim = o.1
  len : b.delta.val.length = 64 ∧ b.rx.val.length = S.ly.m ∧ b.rs.val.length = 2 ∧ b.ts.val.length = S.ly.sl ∧
    b.m.val.length = 2
  weight : ∃ rh, LamOk b.lam rh ∧ ∀ r p P, Agree S.ly.mu r rp → Agree S.ly.mu p P →
    closeWeight S (l2 b.delta.val) r (l2 b.rx.val) (l2 b.rs.val) rh (l2 b.ts.val) (l2 b.m.val) p = o.2 P

noncomputable def xE : E2 := algebraMap K E2 xK

theorem switch_deref {α : Type} (v : Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

@[step] theorem switch_deref_mut {α : Type} (v : Vec α) : lift (alloc.vec.Vec.deref_mut v)
    ⦃ s back => s.val = v.val ∧ ∀ s', (back s').val = s'.val ⦄ := (spec_ok _).2 ⟨rfl, fun _ => rfl⟩

@[step] theorem switch_extend (v : Vec S2) (s : Slice S2) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice S2.Insts.CoreCloneClone v s ⦃ r =>
      r.val = v.val ++ s.val ∧ r.val.length = v.val.length + s.val.length ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := S2.Insts.CoreCloneClone.clone)
    (s := s) fun x _ => Field.S2_clone_eq x)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos (by simpa using h)]
  split
  · rename_i s' h'
    simp only [e] at h'
    cases h'
    simp
  · rename_i h'
    simp only [e] at h'
    cases h'
  · rename_i h'
    simp only [e] at h'
    cases h'

@[step] theorem switch_resize (v : Vec S2) (n : Usize) :
    alloc.vec.Vec.resize S2.Insts.CoreCloneClone v n S2.ZERO
      ⦃ r => l2 r.val = (l2 v.val).resize n.val 0 ∧ r.val.length = n.val ⦄ := by
  refine spec_mono (alloc.vec.Vec.resize_spec _ v n _ (Field.S2_clone_eq _)) fun r hr => ?_
  rw [hr]
  refine ⟨?_, by simp⟩
  simp only [List.resize]
  split <;> simp [List.map_take]

@[step] theorem switch_top (lay : base.Layout) (h : lay.mu.val ≤ 30) (hc : lay.cut.val ≤ 2 ^ lay.mu.val) :
    lay.top ⦃ r => r.val = 2 ^ lay.mu.val - lay.cut.val ⦄ := by
  unfold base.Layout.top
  have h1 : 2 ^ lay.mu.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) h
  step as ⟨i, hi⟩
  rw [Nat.shiftLeft_eq, one_mul, Field.size64, Nat.mod_eq_of_lt (by omega)] at hi
  step*

@[step] theorem switch_m (lay : base.Layout) (h : lay.mi.val ≤ 2 ^ 16) : lay.m ⦃ r => r.val = lay.mi.val + 5 ⦄ := by
  unfold base.Layout.m
  step*

theorem switch_dot (a b : List E2) : Field.dotL a b = dotS a b := dotL_eq_sum a b le_rfl

theorem switch_eq (a b : List S2) : eqPt (min a.length b.length) (pt2 a) (pt2 b) = eqS (l2 a) (l2 b) := by
  simp only [eqS, List.length_map]
  rfl

theorem switch_pt (l : List S2) {i : ℕ} (h : i < l.length) : pt (l2 l) i = toE2 l[i] := by
  simp [pt, List.getD_eq_getElem?_getD, h]

@[step] theorem times_x_spec (t : S2) :
    times_x t ⦃ z => toE2 z = toE2 t * xE ⦄ := by
  unfold times_x xE
  step*
  rw [Field.toE2_make, Field.toE2_limbs, ← Field.e2_mul_k, Field.of2_eq]
  have e1 : Fields.word i1.val = _ := i1_post
  have e3 : Fields.word i3.val = _ := i3_post
  rw [e1, e3, i_post, i2_post, mul_comm, mul_comm xK]
  simp [toK]

@[step] theorem packed_spec (s : Slice S2) :
    packed s ⦃ z => toE2 z = packedFrom xE (l2 s.val) 0 ⦄ := by
  unfold packed packed_loop
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => x.2.val ≤ s.val.length ∧
    toE2 x.1 = packedFrom xE (l2 s.val) x.2.val) _ _ _ ?_ ⟨by simp, ?_⟩
  · rintro ⟨t, z⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [packed_loop.body]
    step*
    · have hz : z1.val < (l2 s.val).length := by simp; scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [packedFrom_step _ _ hz, t1_post, s1_post, h2, s2_post, switch_pt _ (by simpa using hz),
        show z1.val + 1 = z.val by scalar_tac]
  · have := packedFrom_start xE (l2 s.val)
    simp only [List.length_map] at this
    simp [this]

@[step] theorem square_each_spec (s : Slice S2) :
    square_each s ⦃ r => l2 r.val = (l2 s.val).map (· ^ 2) ⦄ := by
  unfold square_each square_each_loop
  refine Field.range_loop _ s.val.length (fun j r => l2 r.val = squaredBelow (l2 s.val) j ∧ r.val.length = s.val.length)
    _ _ _ (by simp) (by simp) ⟨by simp [squaredBelow_zero], rfl⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    simp only [square_each_loop.body, e]
    step*
    refine ⟨_, rfl, ?_, by simp [s3_post, h2]⟩
    rw [squaredBelow_step _ (by simpa using hi), ← h1, s3_post, switch_pt _ (by omega)]
    simp [List.map_set, s2_post, s1_post, sq]
  · rintro it r e ⟨h1, h2⟩
    simp only [square_each_loop.body, e]
    step*
    have := squaredBelow_end (l2 s.val)
    simp only [List.length_map] at this
    exact ⟨_, rfl, h1.trans this⟩

@[step] theorem switch_claim_spec (coins : Slice S2) (s : Vec S2) :
    switch_claim coins s ⦃ z => toE2 z =
      dotS (l2 coins.val) (claimSums xE (l2 s.val) coins.val.length) ⦄ := by
  unfold switch_claim switch_claim_loop
  dsimp only
  refine spec_bind (Field.range_loop _ coins.val.length (fun j (x : Vec S2 × Vec S2) => l2 x.1.val = squares j (l2 s.val) ∧
    l2 x.2.val = claimSums xE (l2 s.val) j) (fun v => l2 v.val = claimSums xE (l2 s.val) coins.val.length) _ _ (by simp) (by simp)
    ⟨by simp [squares_zero], by simp [claimSums, alloc.vec.Vec.with_capacity]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    have hb : b.val.length = i.val := by simpa [claimSums] using congrArg List.length h2
    simp only [switch_claim_loop.body, e]
    step*
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [s3_post1, s4_post, s3_post, h1, squares_succ]
    · rw [claimSums_succ, ← h2, ← h1, sums1_post, ← switch_deref a, ← s2_post]
      simp
  · rintro it ⟨a, b⟩ e ⟨h1, h2⟩
    simp only [switch_claim_loop.body, e]
    step*
  · intro v hv
    refine spec_mono (two_dot_spec _ _) fun z hz => ?_
    rw [hz, switch_dot, ← hv, switch_deref]

@[step] theorem switch_weight_spec (coins : Slice S2) (rp : Vec S2) (p : Slice S2) :
    switch_weight coins rp p ⦃ z => toE2 z = dotS (l2 coins.val) (weightEach (l2 rp.val) (l2 p.val) coins.val.length) ⦄ := by
  unfold switch_weight switch_weight_loop
  dsimp only
  refine spec_bind (Field.range_loop _ coins.val.length (fun j (x : Vec S2 × Vec S2) => l2 x.1.val = squares j (l2 rp.val) ∧
    l2 x.2.val = weightEach (l2 rp.val) (l2 p.val) j) (fun v => l2 v.val = weightEach (l2 rp.val) (l2 p.val) coins.val.length) _ _ (by simp) (by simp)
    ⟨by simp [squares_zero], by simp [weightEach, alloc.vec.Vec.with_capacity]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    have hb : b.val.length = i.val := by simpa [weightEach] using congrArg List.length h2
    simp only [switch_weight_loop.body, e]
    step*
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [s2_post1, s3_post, s2_post, h1, squares_succ]
    · rw [weightEach_succ, ← h2, ← h1, each1_post, ← switch_deref a, ← switch_eq, ← s1_post]
      simp
  · rintro it ⟨a, b⟩ e ⟨h1, h2⟩
    simp only [switch_weight_loop.body, e]
    step*
  · intro v hv
    refine spec_mono (two_dot_spec _ _) fun z hz => ?_
    rw [hz, switch_dot, ← hv, switch_deref]

@[step] theorem stacked_loop_spec (n : Usize) (ty : U32) (v : Vec S2) (h : n.val ≤ 32) (hv : v.val.length ≤ 2 ^ 16) :
    stacked_loop ⟨0#usize, n⟩ ty v ⦃ r => l2 r.val = l2 v.val ++ (List.range n.val).map (bitsOf ty.val) ⦄ := by
  unfold stacked_loop
  refine Field.range_loop _ n.val (fun j r => l2 r.val = l2 v.val ++ (List.range j).map (bitsOf ty.val))
    _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e h1
    have hr : r.val.length = v.val.length + i.val := by simpa using congrArg List.length h1
    simp only [stacked_loop.body, e]
    step as ⟨i1, hi1, _⟩
    step as ⟨i2, hi2, _⟩
    simp only [lift, bind_tc_ok]
    step as ⟨r1, hr1⟩
    refine ⟨_, rfl, ?_⟩
    have e3 : (core.convert.num.FromU64U32.from i2).val = ty.val >>> i.val &&& 1 := by
      rw [← hi1]
      simp [hi2]
    rw [List.range_succ, List.map_append, ← List.append_assoc, ← h1, hr1, List.map_singleton, ← type_bit, ← e3]
    simp [Field.toE2_make]
  · rintro it r e h1
    simp only [stacked_loop.body, e]
    step*

@[step] theorem stacked_spec (lay : base.Layout) (stack : Stack) (ty : U32) (b : outer.steps.Batch) (p : Slice S2)
    {S : Sys K E2 E4} (hS : S.Ok) (hl : absLayout lay = S.ly) (hs : StackOk S stack) (hty : ty.val = S.ty)
    (hb : S.MU ≤ 30 ∧ S.M ≤ 35 ∧ S.lty ≤ 32) (hp : p.val.length = S.ly.mu) (hx : b.rx.val.length = S.ly.m)
    (hr : b.rs.val.length = 2) :
    stacked lay stack ty b p ⦃ r => ∃ point w, r = .Ok (point, w) ∧
      l2 point.val = stackList S.MU S.M S.lty S.ty (logicalList S.ly.lu (l2 p.val)) (l2 b.rx.val) (l2 b.rs.val) ∧
      toE2 w = eqS (l2 b.ts.val) (logicalList S.ly.lu (l2 p.val)) *
        eqv ((logicalList S.ly.lu (l2 p.val)).drop S.ly.sl).length (pt ((logicalList S.ly.lu (l2 p.val)).drop S.ly.sl))
          ((S.ly.top - 2 ^ S.ly.sl) >>> S.ly.sl) ⦄ := by
  unfold stacked
  obtain ⟨-, h1, h2, h3, h4, h5, -⟩ := hS
  obtain ⟨k1, k2, k3⟩ := hs
  have m1 : lay.mu.val = S.ly.mu := congrArg Layout.mu hl
  have m2 : lay.lu.val = S.ly.lu := congrArg Layout.lu hl
  have m3 : lay.sl.val = S.ly.sl := congrArg Layout.sl hl
  have m4 : S.ly.top = 2 ^ lay.mu.val - lay.cut.val := by rw [← hl]; rfl
  have p1 : 0 < 2 ^ S.ly.sl := by positivity
  have p2 : 2 ^ lay.mu.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : lay.cut.val ≤ 2 ^ lay.mu.val := by omega
  have h0 : ∀ n, (alloc.vec.Vec.with_capacity subfield.S2 n).val = [] := fun _ => rfl
  have h0' : ∀ n, (alloc.vec.Vec.with_capacity subfield.S2 n).val.length = 0 := fun _ => rfl
  step as ⟨u, rest, hu, hrest, hu', hrest'⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨s, hs, hs'⟩
  have := h0' i2
  step as ⟨y1, hy1, ly1⟩
  step as ⟨y2, hy2, ly2⟩
  step as ⟨s1, hs1, hs1'⟩
  step as ⟨y, hy3, ly3⟩
  have hy : l2 y.val = logicalList S.ly.lu (l2 p.val) := by
    simp [hy3, hy2, hy1, h0, hs, hs1, hu', hrest', logicalList, m2, List.slice, List.map_take, List.map_drop]
  have ly : y.val.length = S.ly.mu := by scalar_tac
  clear hy1 hy2 hy3 hs hs1 hu' hrest'
  step as ⟨top, htop⟩
  step as ⟨i4, hi4, _⟩
  rw [Nat.shiftLeft_eq, one_mul, Field.size64, m3, Nat.mod_eq_of_lt (by omega)] at hi4
  step as ⟨o, ho⟩
  obtain _ | z := o
  · exact absurd ho (by simp only [not_lt]; omega)
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok]
  obtain ⟨-, hz, -⟩ := ho
  step as ⟨i5, hi5, _⟩
  have e5 : i5.val = (S.ly.top - 2 ^ S.ly.sl) >>> S.ly.sl := by rw [hi5, hz, htop, hi4, m3, m4]
  have l5 : i5.val ≤ 2 ^ 30 := by
    rw [hi5, Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans (by omega)
  step as ⟨block, hblock⟩
  have eb : block.val = i5.val := by
    rw [hblock, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt l5 (Nat.pow_lt_pow_right (by norm_num)
      (lt_numBits (k := 30) (by norm_num))))
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5, hs5'⟩
  step with eq_bits_spec feOk_S2 as ⟨s6, hs6⟩
  step as ⟨w, hw⟩
  have ew : toE2 w = eqS (l2 b.ts.val) (l2 y.val) * eqv ((l2 y.val).drop S.ly.sl).length
      (pt ((l2 y.val).drop S.ly.sl)) ((S.ly.top - 2 ^ S.ly.sl) >>> S.ly.sl) := by
    rw [hw, hs4, hs6, eb, e5, ← switch_eq, ← m3, ← List.map_drop, ← hs5, List.length_map]
    simp only [Slice.length, switch_deref]
    rfl
  clear hw hs4 hs6
  have dx := congrArg List.length (switch_deref b.rx)
  have ds := congrArg List.length (switch_deref b.rs)
  step as ⟨q4, hq4, lq4⟩
  step as ⟨q5, hq5, lq5⟩
  step as ⟨i6, hi6⟩
  step as ⟨q6, hq6, lq6⟩
  step as ⟨q7, hq7, lq7⟩
  step as ⟨q8, hq8⟩
  refine ⟨_, _, rfl, ?_, by rw [ew, hy]⟩
  have happ : ∀ a b : List S2, l2 (a ++ b) = l2 a ++ l2 b := fun _ _ => List.map_append
  rw [hq8, hq7, happ, hq6, hq5, happ, hq4, hy, hi6, k1, k2, k3, hty, switch_deref, switch_deref]
  rfl

@[step] theorem close_spec (o : outer.opening.Opened) (b : outer.steps.Batch) (rho : Vec S2) (w : Array S2 2#usize)
    {mu n : ℕ} {G : ℕ → E2} {st : St E2 5} (h : OpenedRel mu n o G st) (hn : n ≤ mu) (hmu : mu ≤ 30) :
    close o b rho w ⦃ r => r = .Ok () ↔ Passes
      (dotS (l2 b.delta.val) (weightEach (l2 rho.val) st.ro b.delta.val.length) + dotS (l2 b.m.val) (l2 w.val)) n G st ⦄ := by
  unfold close
  step*
  rw [r_post, s6_post, s2_post, s5_post, switch_dot, s4_post, ← h.point]
  simp only [switch_deref, Array.val_to_slice]

def Guarded (sl lty : ℕ) (c : Claimed) : Prop :=
  2 ≤ c.stmt.val.length ∧ c.stmt.val.length ≤ 2 ^ sl ∧ lty ≤ 32 ∧ c.ty.val < 2 ^ lty ∧
    c.stmt.val[1]!.val % 2 = 1 ∧ c.stmt.val[1]!.val < 2 ^ 16

@[step] theorem guards_spec (lay : base.Layout) (stack : Stack) (c : Claimed) (h : lay.sl.val ≤ 31) :
    guards lay stack c ⦃ r => r = .Ok () ↔ Guarded lay.sl.val stack.lty.val c ⦄ := by
  unfold guards Guarded
  have h7 : 1 <<< 16 % U64.size = 2 ^ 16 := by rw [Field.size64]; decide
  have hand : ∀ x : U64, (x &&& 1#u64).val = x.val % 2 := fun x => by
    rw [UScalar.val_and]; exact Nat.and_one_is_mod _
  have ht : c.ty.val < 2 ^ 32 := by scalar_tac
  simp only [Rounds.check_eq]
  split
  · simp; scalar_tac
  rename_i g1
  have e1 : c.stmt.val[1]! = c.stmt.val[1]'(by scalar_tac) := getElem!_pos c.stmt.val 1 (by scalar_tac)
  step with one_shl as ⟨i2, hi2⟩
  split
  · simp; scalar_tac
  split
  · simp; scalar_tac
  split
  · step as ⟨i3, hi3⟩
    rw [Nat.shiftRight_eq_div_pow] at hi3
    by_cases h0 : i3 = 0#u32
    · have : c.ty.val < 2 ^ stack.lty.val := by
        rw [h0] at hi3
        exact (Nat.div_eq_zero_iff_lt (by positivity)).1 hi3.symm
      simp only [h0, decide_true, if_true, core.result.Result.is_err]
      step*
      rw [hand, i4_post] at i5_post
      rw [h7] at i7_post
      have a1 : 2 ≤ c.stmt.val.length := by scalar_tac
      have a2 : c.stmt.val.length ≤ 2 ^ lay.sl.val := by rw [← hi2]; scalar_tac
      have a3 : stack.lty.val ≤ 32 := by scalar_tac
      have a5 : i5 = 1#u64 ↔ i5.val = 1 := by rw [UScalar.eq_equiv]; rfl
      have a6 : i6 < i7 ↔ (c.stmt.val[1]'(by omega)).val < 2 ^ 16 := by rw [← i7_post, ← i6_post]; rfl
      simp only [e1, a1, a2, a3, this, true_and, a5, a6, i5_post, Bool.and_eq_true, decide_eq_true_eq]
      split <;> rename_i hh
      · exact iff_of_true rfl hh
      · exact iff_of_false (fun h => nomatch h) hh
    · have : ¬ c.ty.val < 2 ^ stack.lty.val := fun hlt => h0 (by
        rw [Nat.div_eq_of_lt hlt] at hi3
        scalar_tac)
      simp [h0, core.result.Result.is_err, this]
  · step*
    rw [hand, i4_post] at i5_post
    rw [h7] at i7_post
    have : c.ty.val < 2 ^ stack.lty.val := by rwa [show stack.lty.val = 32 by scalar_tac]
    have a1 : 2 ≤ c.stmt.val.length := by scalar_tac
    have a2 : c.stmt.val.length ≤ 2 ^ lay.sl.val := by rw [← hi2]; scalar_tac
    have a3 : stack.lty.val ≤ 32 := by scalar_tac
    have a5 : i5 = 1#u64 ↔ i5.val = 1 := by rw [UScalar.eq_equiv]; rfl
    have a6 : i6 < i7 ↔ (c.stmt.val[1]'(by omega)).val < 2 ^ 16 := by rw [← i7_post, ← i6_post]; rfl
    simp only [e1, a1, a2, a3, this, true_and, a5, a6, i5_post, Bool.and_eq_true, decide_eq_true_eq]
    split <;> rename_i hh
    · exact iff_of_true rfl hh
    · exact iff_of_false (fun h => nomatch h) hh

end Refine.Aggregate.Opening
