import Refine.RimeEarned.Proof.Groups.Run.Commit.Tests
/-! # The draws of round 3 -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn.Cm
variable {x : groups.run.KeyGen} {u : Run}
omit [rime_earned.Ext] in section
theorem vec_range_mut {T : Type} (v : alloc.vec.Vec T) (i j : Usize) (hij : i.val ≤ j.val) (hj : j.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨i, j⟩
      ⦃ s back => s.val.length = j.val - i.val ∧ ∀ t, (back t).val = v.val.setSlice! i.val t.val ⦄ := by
  simp only [alloc.vec.Vec.index_mut]
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i, j⟩ v.slice hij hj) fun ⟨s, back⟩ ⟨_, t2, t3⟩ => ?_
  dsimp only at t2 t3
  exact (spec_ok _).2 ⟨by show s.length = _; omega, fun t => by show (back t).val = _; rw [t3, Slice.setSlice!_val]; rfl⟩
theorem part_set {α : Type} (l s : List α) (n a b : ℕ) (hs : s.length = n) (ha : n * (a + 1) ≤ l.length) (hb : b ≤ a) :
    part (l.setSlice! (n * a) s) (n * b) n = if b = a then s else part l (n * b) n := by
  rw [Nat.mul_succ] at ha
  rw [setSlice_fit _ _ _ (by omega), part]
  split_ifs with c
  · rw [c, List.append_assoc, List.drop_left' (by simp; omega), List.take_left' hs]
  · have : n * (b + 1) ≤ n * a := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this
    rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega), part,
      List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
end
theorem draw_own_call {s} (h : Knows s x.i x.seeds u.k) (hr : bytes x.run.val = u.run) : groups.run.KeyGen.draw_own x s ⦃ r =>
    match r with
    | .Ok y => (∃ a ∈ u.k.part (u.draw 5 0 64), Holds 15 y.1.val a ∧ Within 3840 (2 ^ 15) a) ∧ u.k.drawn = some (bytes y.2.val)
    | .Err e => e = .Fault ∧ (u.k.part (u.draw 5 0 64) = none ∨ u.k.drawn = none) ⦄ := by
  unfold groups.run.KeyGen.draw_own
  refine spec_bind (draw_call _ x _ _ (by simp)) fun w hw => spec_bind (part_call h w) fun p hp => spec_bind (drawn_spec h) fun o ho => ?_
  rw [show bytes w.val = u.draw 5 0 64 by rw [hw, hr]; rfl] at hp
  generalize u.k.part (u.draw 5 0 64) = y at hp
  cases hp with
  | none => exact (spec_ok _).2 ⟨rfl, .inl rfl⟩
  | some hp =>
    cases o with
    | none => exact (spec_ok _).2 ⟨rfl, .inr ho.symm⟩
    | some _ => exact (spec_ok _).2 ⟨⟨_, rfl, hp⟩, ho.symm⟩
theorem draw_sums_call {s} (h : Knows s x.i x.seeds u.k) (hd : IsDesc x.d u.d) (row : u.k.ρ = u.d.ρ)
    (hl : x.sums.val.length = 15 * (u.d.ρ.N - 1)) : groups.run.KeyGen.draw_sums x s ⦃ good x' =>
      (good = true ↔ ∀ j ∈ u.others, (u.k.sum j).isSome) ∧ ∃ w, x' = { x with sums := w } ∧ (good = true → Sums x' u) ⦄ := by
  have := @usize_big
  have p := h.party
  rw [row] at p
  unfold groups.run.KeyGen.draw_sums
  refine spec_bind (class_polys hd.cls) fun both hb => spec_bind (n_call hd) fun n ⟨hn, lo, hi⟩ => ?_
  step as ⟨m, hm⟩
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec SignedPoly × Bool => y.1.val.length = 15 * (u.d.ρ.N - 1) ∧
    (y.2 = true ↔ ∀ a < u.d.ρ.N - 1, (u.k.sum (other u.k.i a)).isSome) ∧
    ∀ a < u.d.ρ.N - 1, ∀ z ∈ u.k.sum (other u.k.i a), Wraps 32 15 (part y.1.val (15 * a) 15) z) ?_ fun ⟨w, good⟩ ⟨a1, a2, a3⟩ =>
    (spec_ok _).2 ⟨by rw [all_others p.2]; exact a2, w, rfl, fun g => ⟨a1, fun a ha => ?_⟩⟩
  swap
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (a2.1 g a ha)
    rw [hz]; exact a3 a ha z hz
  unfold groups.run.KeyGen.draw_sums_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec SignedPoly × Bool) => y.1.val.length = 15 * (u.d.ρ.N - 1) ∧
    (y.2 = true ↔ ∀ a < k, (u.k.sum (other u.k.i a)).isSome) ∧
    ∀ a < k, ∀ z ∈ u.k.sum (other u.k.i a), Wraps 32 15 (part y.1.val (15 * a) 15) z) _ _ _ _ (by simp) ⟨hl, by simp, by simp⟩ ?_ ?_
  · rintro a it it' ⟨w, good⟩ ha e ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    have ha : a.val < u.d.ρ.N - 1 := by omega
    unfold groups.run.KeyGen.draw_sums_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (other_call _ a (by omega)) fun j hj => ?_
    replace hj : j.val = other u.k.i a.val := p.1 ▸ hj
    refine spec_bind (sum_spec h j (by rw [hj, row]; exact (other_lt ha).1)) fun o ho => ?_
    rw [hj] at ho
    generalize ey : u.k.sum (other u.k.i a.val) = y at ho
    cases ho with
    | none =>
      refine (spec_ok _).2 ⟨_, rfl, a1, by simp only [Bool.false_eq_true, false_iff]; exact fun q => by simpa [ey] using q a.val (by omega),
        fun b hb z hz => ?_⟩
      by_cases c : b = a.val
      · rw [c, ey] at hz; cases hz
      · exact a3 b (by omega) z hz
    | @some v z hv =>
      dsimp only
      step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
      rw [hb] at h3 h5
      refine spec_bind (vec_range_mut w i3 i5 (by omega) (by omega)) fun ⟨s1, back⟩ ⟨b1, b2⟩ => ?_
      have lv := hv.1
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp only [Slice.length, deref_val]; omega)) fun s3 q3 =>
        (spec_ok _).2 ⟨_, rfl, ?_, ?_, fun b hb' z' hz => ?_⟩
      · show (back s3).val.length = _
        rw [b2, List.length_setSlice!, a1]
      · dsimp only; rw [a2, Nat.forall_lt_succ_right (n := a.val), ey]; simp
      · show Wraps 32 15 (part (back s3).val _ _) z'
        rw [b2, q3, deref_val, show i3.val = 15 * a.val by omega, part_set _ _ 15 _ b lv (by omega) (by omega)]
        split_ifs with c
        · rw [c, ey] at hz; cases hz; exact hv
        · exact a3 b (by omega) z' hz
  · rintro it it' ⟨w, good⟩ e h
    unfold groups.run.KeyGen.draw_sums_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm, hn] at h⟩
theorem draws_call (h : Core x u) (hs : bytes x.sid.val = u.k.sid) (ht : bytes x.salt.val = u.k.salt) (hr : bytes x.run.val = u.run)
    (hl : x.sums.val.length = 15 * (u.d.ρ.N - 1)) : groups.run.KeyGen.draws x ⦃ r x' =>
    match r with
    | .Ok v => (∃ a ∈ u.k.part (u.draw 5 0 64), Holds 15 v.val a ∧ Within 3840 (2 ^ 15) a) ∧ (∀ j ∈ u.others, (u.k.sum j).isSome) ∧
        ∃ w dr, x' = { x with sums := w, drawn := dr } ∧ u.k.drawn = some (bytes dr.val) ∧ Sums x' u
    | .Err e => e = .Fault ∧ (u.k.part (u.draw 5 0 64) = none ∨ u.k.drawn = none ∨ ¬ ∀ j ∈ u.others, (u.k.sum j).isSome) ⦄ := by
  unfold groups.run.KeyGen.draws
  refine spec_bind (source_new h.desc.cls _ _) fun s hsrc => ?_
  have K : Knows s x.i x.seeds u.k := ⟨by rw [h.row, ← hs, ← ht]; exact hsrc, by rw [h.row]; exact h.party, h.own, by rw [h.row]; exact h.shared⟩
  obtain ⟨r, er, hr'⟩ := spec_imp_exists (draw_own_call K hr)
  rw [er]
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, cm_residual]
    exact (spec_ok _).2 ⟨hr'.1, hr'.2.imp_right .inl⟩
  | Ok y =>
    obtain ⟨p, dr⟩ := y
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (draw_sums_call K h.desc h.row hl) fun ⟨good, x1⟩ ⟨g1, w, ex, g2⟩ => ?_
    subst ex
    simp only [Std.uncurry_apply_pair]
    split_ifs with g
    swap
    · exact (spec_ok _).2 ⟨rfl, .inr (.inr fun q => g (g1.2 q))⟩
    rw [show groups.run.KeyGen.draw_own { x with sums := w } s = groups.run.KeyGen.draw_own x s from rfl, er]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair, ct.open, whole_index]
    obtain ⟨⟨a, ea, ha⟩, hd⟩ := hr'
    refine spec_bind (differ_call _ _ rfl (by rw [deref_val]; exact ha.1.1)) fun i hi => ?_
    rw [if_pos (by simpa using IScalar.eq_of_val_eq (j := 0#i32) hi)]
    refine spec_bind (same_spec _ _) fun b hb => ?_
    rw [if_pos (hb.2 rfl)]
    exact (spec_ok _).2 ⟨⟨a, ea, ha⟩, g1.1 g, w, dr, rfl, hd, g2 g⟩
end Rn.Cm
end Refine.RimeEarned.Groups
