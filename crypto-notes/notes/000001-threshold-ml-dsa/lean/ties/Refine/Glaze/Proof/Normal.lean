import Refine.Glaze.Proof.Normal.Radius
/-! # The rounder, and all samplers of normal.rs -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

open Rust.Scalar ControlFlow Fx Nm
namespace Nm
@[step] theorem REACH_spec : normal.REACH ⦃ r => r.val = 224 ⦄ := by
  unfold normal.REACH normal.ROUND_DEVIATION; step as ⟨r, e⟩; simpa using e
@[step] theorem PLACES_spec : normal.PLACES ⦃ r => r.val = 449 ⦄ := by
  unfold normal.PLACES
  step as ⟨i, e⟩
  simp only [lift, bind_tc_ok]
  have v : (IScalar.hcast .Usize i).val = 224 := by
    rw [IScalar.hcast_val_eq, e]; cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  step as ⟨j, ej⟩
  step as ⟨r, er⟩
  omega
theorem mass_top : Normal.mass 448 < 2 ^ 128 := by unfold Normal.mass tables.ROUND; decide +kernel
theorem mass_succ (j : ℕ) : Normal.mass (j + 1) = Normal.mass j + (nats tables.ROUND.val)[(((j + 1 : ℕ) : ℤ) - 224).natAbs]! :=
  Finset.sum_range_succ _ _
theorem mass_le {j : ℕ} (h : j < 449) : Normal.mass j < 2 ^ 128 :=
  (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans_lt mass_top
theorem keep_fine : Fine (ints tables.KEEP.val) (2 ^ 112) := by unfold tables.KEEP; decide +kernel
theorem place_spec (r) (hr : Normal.IsRounder r) (u : U128) :
    normal.Rounder.place r u ⦃ p => p.val = (List.range 449).countP (Normal.mass · ≤ u.val) ⦄ := by
  unfold normal.Rounder.place
  step as ⟨n, en⟩
  have len : r.sums.val.length = 449 := by simpa using congrArg List.length hr
  have count : normal.Rounder.place_loop ⟨0#usize, n⟩ r u 0#u64 ⦃ a =>
      a.val + (List.range 449).countP (Normal.mass · ≤ u.val) = 449 ⦄ := by
    unfold normal.Rounder.place_loop
    refine index_loop _ (fun k a => a.val + (List.range k).countP (Normal.mass · ≤ u.val) = k) _ _ _ _ (by simp) rfl ?_ ?_
    · rintro i it it' a hi e h
      have hi : i.val < 449 := en ▸ hi
      simp only [normal.Rounder.place_loop.body, e, bind_tc_ok, lift]
      step as ⟨s, es⟩
      have vs : s.val = Normal.mass i.val := by
        have := congrArg (·[i.val]?) hr
        rw [List.getElem?_map, List.getElem?_range hi, nats, List.getElem?_map, List.getElem?_eq_getElem (by omega)] at this
        rw [es]; exact Option.some.inj this
      have o := (osub u s).2
      generalize core.num.U128.overflowing_sub u s = p at o ⊢
      obtain ⟨_, b⟩ := p
      simp only [uncurry_apply_pair]
      have c := fromBool64 b
      have c' : (UScalar.cast_fromBool .U64 b).val ≤ 1 := by split at c <;> omega
      step as ⟨a1, ea⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.countP_append, List.countP_singleton, ea, c, ← vs]
      dsimp only at o
      by_cases w : b = true
      · have := o.1 w; rw [if_pos w, if_neg (by simpa using this)]; omega
      · have := mt o.2 w; rw [if_neg w, if_pos (by simpa using this)]; omega
    · rintro it it' a e h
      simp only [normal.Rounder.place_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, en ▸ h⟩
  step with count as ⟨a, ea⟩
  step as ⟨m, em⟩
  simp only [lift, bind_tc_ok]
  have vm : (UScalar.cast .U64 m).val = 449 := by rw [UScalar.cast_val_eq, em]; rfl
  step as ⟨p, ep⟩
  omega
theorem rest_le (c : ℤ) : |c - roundedUp c 64 * 2 ^ 64| ≤ 2 ^ 63 := by
  have := roundedUp_near c 64 (by omega)
  rwa [abs_sub_comm, mul_comm] at this
theorem square_le {r : ℤ} (h : |r| ≤ 2 ^ 63) : |rounded (r * r) 64| ≤ 2 ^ 62 + 1 := by
  have h1 := abs_le.1 (rounded_near (r * r) 64 (by omega))
  have : |r * r| ≤ 2 ^ 63 * 2 ^ 63 := by rw [abs_mul]; exact mul_le_mul h h (abs_nonneg _) (by positivity)
  have := abs_le.1 this
  rw [abs_le]; omega
theorem twice_le {y r : ℤ} (hy : |y| ≤ 225) (h : |r| ≤ 2 ^ 63) : |2 * y * r| ≤ 450 * 2 ^ 63 := by
  rw [abs_mul, abs_mul, abs_two]; exact mul_le_mul (by omega) h (abs_nonneg _) (by positivity)
end Nm

theorem rounder_new_spec : normal.Rounder.new ⦃ r => Normal.IsRounder r ⦄ := by
  unfold normal.Rounder.new
  step as ⟨n0, _⟩
  step as ⟨n, en⟩
  have sums : normal.Rounder.new_loop ⟨0#usize, n⟩ (alloc.vec.Vec.with_capacity U128 n0) 0#u128 ⦃ v =>
      nats v.val = (List.range 449).map Normal.mass ⦄ := by
    unfold normal.Rounder.new_loop
    refine index_loop _ (fun k (s : Vec U128 × U128) => nats s.1.val = (List.range k).map Normal.mass ∧
      s.2.val + (nats tables.ROUND.val)[((k : ℤ) - 224).natAbs]! = Normal.mass k) _ _ _ _ (by simp) ⟨rfl, by simp [Normal.mass]⟩ ?_ ?_
    · rintro i it it' ⟨v, acc⟩ hi e ⟨a1, a2⟩
      have hi : i.val < 449 := en ▸ hi
      dsimp only at a1 a2
      simp only [normal.Rounder.new_loop.body, e, bind_tc_ok, lift]
      have vi : (UScalar.hcast .I128 i).val = i.val := by
        rw [UScalar.hcast_val_eq]; exact bmod128 (by rw [Nat.abs_cast]; omega)
      step as ⟨r, er⟩
      step as ⟨y, ey⟩
      step as ⟨z, ez⟩
      step as ⟨m, em⟩
      have vm : (IScalar.hcast .Usize m).val = ((i.val : ℤ) - 224).natAbs := by
        have : m.val = ((i.val : ℤ) - 224).natAbs := by
          rw [em, core.cmp.impls.OrdI128.max_val]; omega
        rw [IScalar.hcast_val_eq, this, Int.emod_eq_of_lt (by omega) ?_, Int.toNat_natCast]
        cases System.Platform.numBits_eq <;> simp only [UScalarTy.numBits, *] <;> omega
      have lm : (IScalar.hcast .Usize m).val < 225 := by omega
      step as ⟨x, ex⟩
      have vx : (nats tables.ROUND.val)[((i.val : ℤ) - 224).natAbs]! = x.val := by
        rw [← vm, ex, getElem!_pos _ _ (by simpa using lm)]; simp [nats]
      have top := mass_le hi
      have hm := max128
      step as ⟨a, ea⟩
      have : v.val.length = i.val := by simpa using congrArg List.length a1
      step as ⟨w, ew⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · show nats w.val = _
        rw [ew, List.range_succ, List.map_append, ← a1, nats, List.map_append, List.map_singleton, List.map_singleton, ea, ← a2, vx]; rfl
      · show a.val + _ = _
        rw [mass_succ, ea, ← a2, vx]
    · rintro it it' ⟨v, acc⟩ e ⟨a1, _⟩
      simp only [normal.Rounder.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, en ▸ a1⟩
  step with sums as ⟨v, ev⟩
  exact ev
theorem round_le {c f i y} (h : Normal.round c f i = some y) : |y.1 - roundedUp c 64| ≤ 224 ∧ i + 24 ≤ y.2 := by
  obtain ⟨j, e, le⟩ := firstKept_place h
  refine ⟨?_, le⟩
  dsimp only at e
  split at e
  · rename_i w
    rw [← Option.some.inj e, abs_le]; omega
  · cases e
theorem Nm.try_spec {f j} (r d) (x : I128) (hr : Normal.IsRounder r) (bx : |x.val| ≤ 2 ^ 63) (g : Gives d f j) (n : ℕ) (K : Prop)
    [Decidable K] (hn : n = (List.range 449).countP (Normal.mass · ≤ Normal.wide (read f j 24)))
    (hk : K ↔ n < 449 ∧ (number ((read f j 24).drop 16) : ℤ) < Normal.chebyshev (ints tables.KEEP.val)
      ((2 * ((n : ℤ) - 224) * x.val - rounded (x.val * x.val) 64) * 2 ^ 40) / 2 ^ 48) :
    normal.Rounder.round_loop.body r x d ⦃ o => ∃ (d' : draw.Draw) (y : I128), Gives d' f (j + 24) ∧ y.val = (n : ℤ) - 224 ∧
      o = if K then done (d', y) else cont d' ⦄ := by
  have hW := WIDE_val
  have hF := FRAC_val
  unfold normal.Rounder.round_loop.body
  step with wide_spec d g as ⟨u, d1, eu, g1⟩
  rw [← wide_read f j 8] at eu
  step with place_spec r hr u as ⟨p, ep⟩
  have lp : p.val ≤ 449 := by rw [ep]; exact List.countP_le_length.trans (by simp)
  have ep : p.val = n := by rw [hn, ← show u.val = Normal.wide (read f j 24) from eu, ep]
  subst ep
  clear hn eu
  simp only [lift, bind_tc_ok]
  have vp : (UScalar.hcast .I128 p).val = p.val := by
    rw [UScalar.hcast_val_eq]; exact bmod128 (by rw [Nat.abs_cast]; omega)
  step as ⟨k, ek⟩
  step as ⟨y, ey⟩
  rw [vp, ek] at ey
  step as ⟨y2, ey2⟩
  have b1 := twice_le (y := y.val) (by rw [abs_le]; omega) bx
  have b2 := square_le bx
  have v4 : (core.num.I128.wrapping_mul y2 x).val = 2 * y.val * x.val := by
    rw [core.num.I128.wrapping_mul_val_eq, ey2]; exact bmod128 (b1.trans_lt (by norm_num))
  step with mul_spec' x x (b2.trans_lt (by norm_num)) as ⟨s, es⟩
  rw [← ey, ← v4, ← es] at hk
  rw [← v4, abs_le] at b1
  rw [← es, abs_le] at b2
  step as ⟨a, ea⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨t, et⟩
  have ba : |a.val * 2 ^ 40| ≤ 2 ^ 112 := by rw [abs_le]; omega
  have vt : t.val = a.val * 2 ^ 40 := by
    rw [et, e8, e7, hW, hF, Int.shiftLeft_eq, bmod_small (ba.trans_lt (by norm_num))]
  step with chebyshev_spec (Array.to_slice tables.KEEP) t (vt ▸ ba) (by simpa using keep_fine) as ⟨v, ev⟩
  have ev : v.val = Normal.chebyshev (ints tables.KEEP.val) t.val := by simpa using ev
  rw [← ea, ← vt, ← ev] at hk
  step as ⟨i10, e10⟩
  step as ⟨w, ew⟩
  rw [e10, hW, hF, shr_eq] at ew
  step as ⟨n, en⟩
  have vn : (UScalar.cast .U64 n).val = 449 := by rw [UScalar.cast_val_eq, en]; rfl
  step with zero_mask as ⟨m, hm⟩
  have hm : Mask m (p.val = 449) := hm.congr (by rw [UScalar.val_xor, vn]; exact Nat.xor_eq_zero_iff)
  step with widen_spec _ hm.not as ⟨o, eo⟩
  step as ⟨z, d2, ez, g2⟩
  have vk := (sign_and eo w).2
  have lz := lt64 z
  have vz : (UScalar.hcast .I128 z).val = z.val := by
    rw [UScalar.hcast_val_eq]; exact bmod128 (by rw [Nat.abs_cast]; omega)
  have last : number ((read f j 24).drop 16) = z.val := by
    rw [ez, show 24 = 16 + 8 from rfl, read_add, List.drop_left' (read_length ..)]
  simp only [ct.open, bind_tc_ok]
  rw [last, ← show w.val = v.val / 2 ^ 48 from ew] at hk
  have test : UScalar.hcast .I128 z < w &&& o ↔ p.val < 449 ∧ (z.val : ℤ) < w.val := by
    show (UScalar.hcast .I128 z).val < (w &&& o).val ↔ _
    rw [vz, vk]; split <;> omega
  by_cases q : K
  · simp only [test.2 (hk.1 q), decide_true, if_true]
    exact (spec_ok _).2 ⟨d2, y, g2, ey, (if_pos q).symm⟩
  · simp only [mt (fun h => hk.2 (test.1 h)) q, decide_false, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨d2, y, g2, ey, (if_neg q).symm⟩
theorem round_runs {f i} (r d) (c : I128) (hr : Normal.IsRounder r) (hc : |c.val| < 2 ^ 120) (h : Gives d f i) :
    Runs (normal.Rounder.round r d c) (Normal.round c.val f i) fun r y => r.1.val = y.1 ∧ Gives r.2 f y.2 := by
  have hW := WIDE_val
  have hF := FRAC_val
  have loop : ∀ x : I128, x.val = c.val - roundedUp c.val 64 * 2 ^ 64 → Runs (normal.Rounder.round_loop r d x)
      (Normal.round c.val f i) fun r y => roundedUp c.val 64 + r.2.val = y.1 ∧ Gives r.1 f y.2 := by
    intro x ex
    have bx : |x.val| ≤ 2 ^ 63 := ex ▸ rest_le c.val
    obtain ⟨keep, e1, e2⟩ : ∃ keep : Bytes → Option ℤ, Normal.round c.val = firstKept 24 keep ∧ ∀ b (n : ℕ),
        n = (List.range 449).countP (Normal.mass · ≤ Normal.wide b) → keep b =
          if n < 449 ∧ (number (b.drop 16) : ℤ) < Normal.chebyshev (ints tables.KEEP.val)
            ((2 * ((n : ℤ) - 224) * x.val - rounded (x.val * x.val) 64) * 2 ^ 40) / 2 ^ 48
          then some (roundedUp c.val 64 + ((n : ℤ) - 224)) else none := ⟨_, rfl, fun b n hn => by rw [hn, ex]⟩
    unfold normal.Rounder.round_loop
    rw [e1]
    refine Runs.firstKept _ _ _ _ (fun d j => Gives d f j) _ d i h fun d j g => ?_
    obtain ⟨n, hn⟩ : ∃ n, n = (List.range 449).countP (Normal.mass · ≤ Normal.wide (read f j 24)) := ⟨_, rfl⟩
    have e := e2 _ n hn
    have one := try_spec r d x hr bx g n _ hn Iff.rfl
    clear e1 e2 hn
    refine spec_mono one ?_
    rintro _ ⟨d', y, g', ey, rfl⟩
    split at e <;> rename_i q <;> rw [e]
    · exact ⟨_, if_pos q, by rw [← ey], g'⟩
    · exact ⟨_, if_neg q, g'⟩
  unfold normal.Rounder.round fixed.ONE
  have := abs_lt.1 hc
  refine Runs.step ?_; step as ⟨one, e0⟩
  rw [hF, Int.shiftLeft_eq, bmod_small (by norm_num)] at e0
  refine Runs.step ?_; step as ⟨half, e1⟩
  have e1 : half.val = 2 ^ 63 := by rw [e1, e0]; decide
  refine Runs.step ?_; step as ⟨s, e2⟩
  refine Runs.step ?_; step as ⟨base, e3⟩
  have vb : base.val = roundedUp c.val 64 := by rw [e3, hF, shr_eq, e2, e1]; rfl
  have bb : -2 ^ 57 ≤ base.val ∧ base.val ≤ 2 ^ 57 := by rw [vb, roundedUp]; omega
  refine Runs.step ?_; step as ⟨t, e4⟩
  rw [hF, Int.shiftLeft_eq, bmod_small (by rw [abs_lt]; omega)] at e4
  refine Runs.step ?_; step as ⟨x, e5⟩
  have l := loop x (by rw [e5, e4, vb])
  cases e : Normal.round c.val f i with
  | none => rw [e] at l; rw [show normal.Rounder.round_loop r d x = .div from l]; show _ = _; simp
  | some y =>
    rw [e] at l
    have b := abs_le.1 (round_le e).1
    refine Runs.some (spec_bind l ?_)
    rintro ⟨d1, z⟩ ⟨a, g⟩
    dsimp only at a g
    step as ⟨v, ev⟩
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨?_, g⟩
    show (IScalar.cast .I64 v).val = _
    rw [IScalar.cast_val_eq, ← a, ← vb, ← ev]
    exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)

theorem Runs.also {α β : Type} {x : Result α} {s : Option β} {R : α → β → Prop} {Q : β → Prop} (h : Runs x s R)
    (hq : ∀ y, s = Option.some y → Q y) : Runs x s fun a y => R a y ∧ Q y := by
  cases s with
  | none => exact h
  | some y => exact spec_mono h fun _ r => ⟨r, hq y rfl⟩
theorem normals : Normals := by
  refine ⟨rounder_new_spec, fun d f i g => ⟨?_, fun n => vector_wide_runs d n g, fun s hs => ?_, fun r c hr hc => ?_⟩⟩
  · exact ((standard_runs d g).also fun y e => (standard_lt e).1).mono fun _ _ _ h => ⟨h.1.1, h.2.trans_lt (by norm_num), h.1.2⟩
  · refine spec_mono (radius_spec d s hs g) ?_
    rintro ⟨r, d'⟩ ⟨e, g'⟩
    have := radius_le s.val f i hs
    exact ⟨e, e ▸ this.1, e ▸ this.2.trans_le (by norm_num), g'⟩
  · exact ((round_runs r d c hr hc g).also fun y e => (round_le e).1).mono fun _ _ _ h => ⟨h.1.1, h.2, h.1.2⟩

end Refine.Glaze
