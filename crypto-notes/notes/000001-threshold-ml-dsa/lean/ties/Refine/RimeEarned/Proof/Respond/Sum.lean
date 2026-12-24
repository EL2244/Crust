import Refine.RimeEarned.Proof.Respond.Values
import Refine.RimeEarned.Proof.File
/-! # The sum of the responses -/
noncomputable section
namespace Refine.RimeEarned.Resp
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
theorem add_mod_spec (y : Slice Poly) (M : U32) (z : Slice Poly) {n X Z} (hn : n ≤ 8) (hM : 0 < M.val) (hy : Words n y.val X) (hz : Words n z.val Z)
    (hb : ∀ p < 256 * n, X p < 2 ^ 24 ∧ Z p < 2 ^ 24) : respond.add_mod y M z ⦃ r => Words n r.val fun p => (Z p + X p) % M.val ⦄ := by
  have lz : z.len.val = n := by simpa using hz.1
  unfold respond.add_mod respond.add_mod_loop
  refine spec_bind (places_spec _ (by omega)) fun k hk => ?_
  rw [lz] at hk
  refine index_loop _ (fun k (r : Slice Poly) => Words n r.val fun p => if p < k then (Z p + X p) % M.val else Z p) _ _ _ _ (by simp)
    (hz.start _) ?_ ?_
  · intro p it it' r hp e h
    have lr := h.1; have ly := hy.1
    unfold respond.add_mod_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (div_spec p) fun i hi => spec_bind (rem_spec p) fun j hj => ?_
    refine spec_bind (slice_index r i (by omega)) fun a ha => spec_bind (Mldsa.read_spec a j (show _ < 256 by omega)) fun u hu => ?_
    refine spec_bind (div_spec p) fun i' hi' => spec_bind (rem_spec p) fun j' hj' => ?_
    refine spec_bind (slice_index y i' (by omega)) fun a' ha' => spec_bind (Mldsa.read_spec a' j' (show _ < 256 by omega)) fun w hw => ?_
    have eu := h.read (by omega) hi hj ha hu
    have ew : (w.val : ℤ) = X p.val := by rw [← hy.2 _ (by omega), wordAt, ← hi', ← hj', ← ha', ← hw]
    have := hb p.val (by omega)
    refine spec_bind (U32.add_spec (by rw [U32.max_eq]; omega)) fun s hs => ?_
    refine spec_bind (div_spec p) fun i2 hi2 => spec_bind (rem_spec p) fun j2 hj2 => spec_bind (slice_mut r i2 (by omega)) ?_
    rintro ⟨a2, back⟩ ⟨e2, hback⟩
    refine spec_bind (U32.rem_spec _ (by omega)) fun t ht => spec_bind (Array.update_spec a2 j2 t (by simp; omega)) fun a3 e3 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback]
    exact h.write (by omega) hi2 hj2 e2 e3 (by rw [ht, hs, ← eu, ← ew]; push_cast; rfl)
  · intro it it' r e h
    unfold respond.add_mod_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.stop hk⟩
theorem clear_spec (h : IsRow x ρ) (b : Slice U8) (hb : b.val.length = 1 + 608 * ρ.l) :
    respond.clear x b ⦃ z => Words ρ.l z.val fun p => Group.opened (bytes b.val) p % q ⦄ := by
  have := h.sizes.k; have hQ := Mldsa.Q_val
  unfold respond.clear respond.clear_loop
  refine spec_bind (l1_spec h) fun n hn => spec_bind (values_spec b 1#usize 19#u32 n (m := 19) rfl (by omega) (by omega) (by simp; omega))
    fun z hz => ?_
  rw [hn] at hz
  refine spec_bind (places_spec _ (by rw [vec_len_val, hz.1]; omega)) fun k hk => ?_
  rw [vec_len_val, hz.1] at hk
  refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => Words ρ.l r.val fun p => if p < k then Group.opened (bytes b.val) p % q
    else unpacked 19 ((bytes b.val).drop 1) p) _ _ _ _ (by simp) (hz.start _) ?_ ?_
  · intro p it it' r hp e h
    have lr := h.1
    unfold respond.clear_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (div_spec p) fun i hi => spec_bind (vec_index r i (by omega)) fun a ha => spec_bind (rem_spec p) fun j hj => ?_
    refine spec_bind (Mldsa.read_spec a j (show _ < 256 by omega)) fun u hu => ?_
    have eu := h.read (by omega) hi hj ha hu
    have := unpacked_range 19 ((bytes b.val).drop 1) p.val
    refine spec_bind (U32.add_spec (by rw [hQ, U32.max_eq]; omega)) fun i2 h2 => ?_
    refine spec_bind (Pₘ := fun s : U32 => s.val = 2 ^ 18) (by step*) fun i3 h3 => ?_
    refine spec_bind (U32.sub_spec (by omega)) fun i4 h4 => spec_bind (U32.rem_spec _ (by omega)) fun t ht => ?_
    refine spec_bind (div_spec p) fun i' hi' => spec_bind (Signed.vec_write r i' (by omega)) ?_
    rintro ⟨a2, back⟩ ⟨e2, hback⟩
    refine spec_bind (rem_spec p) fun j' hj' => spec_bind (Array.update_spec a2 j' t (by simp; omega)) fun a3 e3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback]
    refine h.write (by omega) hi' hj' e2 e3 ?_
    have := h4.1
    rw [hQ] at ht
    rw [Group.opened, ← eu, show q = 8380417 from rfl]; omega
  · intro it it' r e h
    unfold respond.clear_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.stop hk⟩
/-- The word 1 at place b of polynomial 1. -/
theorem Words.unit {n v} {f : ℕ → ℤ} (h : Words n v fun p => if p < 256 then f p else 0) (hn : 2 ≤ n) {b : Usize} (hb : b.val < 128) {a a' : Poly}
    (ha : a = v[1]!) (ha' : a' = a.set b 1#u32) : Words n (v.set 1 a') (RimeCappedLevers.File.lift f b.val) := by
  have l := h.1
  refine ⟨by rw [List.length_set, l], fun p hp => ?_⟩
  rw [ha', ha, wordAt_set _ _ _ _ (by omega) (by omega), RimeCappedLevers.File.lift]
  by_cases c : p = 256 * 1 + b.val
  · rw [if_pos c, if_neg (by omega), if_pos (by omega)]; rfl
  · rw [if_neg c, h.2 p hp, if_neg (show ¬ p = 256 + b.val by omega)]
theorem lift_mod (u : ℕ → ℤ) (b p : ℕ) {M : ℤ} (hM : 1 < M) :
    RimeCappedLevers.File.lift (fun p => u p % M) b p = RimeCappedLevers.File.lift u b p % M := by
  unfold RimeCappedLevers.File.lift
  split_ifs
  · rfl
  · exact (Int.emod_eq_of_lt (by norm_num) hM).symm
  · rfl
theorem clear_sum_spec (h : IsRow x ρ) (v : Slice (alloc.vec.Vec U8)) (hv : ∀ b ∈ owned v.val, b.length = 1 + 608 * ρ.l ∨ b = [0]) {w U o}
    (hw : IsOffset ρ w U o) : respond.clear_sum x v w ⦃ (Option.Rel (fun z Z => Words ρ.l z.val fun p => Z p % q) ·
      (if [0] ∈ owned v.val then none else some fun p => U p + ((owned v.val).map (Group.opened · p)).sum)) ⦄ := by
  have := h.sizes.k; have hQ := Mldsa.Q_val; have q1 : (q : ℤ) = 8380417 := rfl
  obtain ⟨hb0, ⟨u₀, rfl, hu⟩, -⟩ := hw
  unfold respond.clear_sum
  refine spec_bind (l1_spec h) fun n hn => spec_bind (zero_rows _) fun z hz => ?_
  rw [hn] at hz
  have lz := hz.1
  refine spec_bind (lifted_spec w.u0) fun a1 ⟨r1, e1⟩ => spec_bind (Signed.vec_write z 0#usize (by simp; omega)) ?_
  rintro ⟨_, back⟩ ⟨-, hb⟩
  simp only [uncurry_apply_pair]
  have first : Words ρ.l (back a1).val fun p => if p < 256 then u₀ p % q else 0 := by
    rw [hb]
    refine ⟨by simpa using lz, fun p hp => ?_⟩
    rw [wordAt, get_set _ _ _ _ (by simp; omega), show (0#usize).val = 0 from rfl]
    dsimp only
    by_cases c : p < 256
    · have e := rq_at a1 c
      rw [e1, toRq, Vector.getElem_map, Mldsa.si_getElem _ _ c, (hu p c).1, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff'] at e
      have : (a1.val[p]!).val < q := r1 p c
      rw [if_pos (by omega), if_pos c, Nat.mod_eq_of_lt c, e, Int.emod_eq_of_lt (by omega) (by omega)]
    · rw [if_neg (by omega), if_neg c]; exact hz.2 p hp
  refine spec_bind (Signed.vec_write (back a1) 1#usize (by rw [first.1]; simp; omega)) ?_
  rintro ⟨a2, back1⟩ ⟨e2, hb1⟩
  refine spec_bind (Array.update_spec a2 w.b 1#u32 (by simp; omega)) fun a3 e3 => ?_
  have start : Words ρ.l (back1 a3).val fun p => RimeCappedLevers.File.lift u₀ w.b.val p % q := by
    rw [hb1]; exact (first.unit (by omega) hb0 e2 e3).congr fun p _ => lift_mod _ _ _ (by omega)
  generalize RimeCappedLevers.File.lift u₀ w.b.val = U at start ⊢
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Poly × Bool => (r.2 = true ↔ [0] ∉ owned v.val) ∧
    (r.2 = true → Words ρ.l r.1.val fun p => (U p + ((owned v.val).map (Group.opened · p)).sum) % q)) ?_ ?_
  · unfold respond.clear_sum_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec Poly × Bool) => (r.2 = true ↔ [0] ∉ (owned v.val).take k) ∧
      (r.2 = true → Words ρ.l r.1.val fun p => (U p + (((owned v.val).take k).map (Group.opened · p)).sum) % q))
      _ _ _ _ (by simp) ⟨by simp, fun _ => by simpa using start⟩ ?_ ?_
    · rintro l it it' ⟨r, whole⟩ hl e' ⟨h1, h2⟩
      have hl : l.val < v.val.length := by simpa using hl
      have hl' : l.val < (owned v.val).length := by rwa [owned_length]
      dsimp only at h1 h2
      unfold respond.clear_sum_loop.body
      simp only [e', bind_tc_ok]
      refine spec_bind (slice_index v l hl) fun b hb => ?_
      have eb : (owned v.val)[l.val]! = bytes b.val := by rw [owned_get _ hl, hb]
      have lb := hv _ (get_mem hl')
      rw [eb, bytes_length] at lb
      have one (e : bytes b.val = [0]) : b.val.length = 1 := by simpa using congrArg List.length e
      split <;> rename_i c
      · rw [Bool.and_eq_true, decide_eq_true_eq] at c
        have big : 1 < b.val.length := by have := c.2; scalar_tac
        have lb : b.val.length = 1 + 608 * ρ.l := lb.resolve_right fun e => by have := one e; omega
        refine spec_bind (slice_index v l hl) fun b' hb' => ?_
        rw [← hb] at hb'; subst hb'
        refine spec_bind (clear_spec h b'.deref (by simpa using lb)) fun y hy => ?_
        simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
        refine spec_bind (add_mod_spec y.deref _ r.slice (by omega) (by omega) (by rw [deref_val]; exact hy) (h2 c.1) fun p _ =>
          ⟨(Int.emod_lt_of_pos _ (by omega)).trans (by omega), (Int.emod_lt_of_pos _ (by omega)).trans (by omega)⟩) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_, fun _ => h'.congr fun p _ => ?_⟩
        · rw [take_succ_get _ _ hl', List.mem_append, not_or, ← h1, eb, List.mem_singleton]
          exact ⟨fun _ => ⟨c.1, fun e => by have := one e.symm; omega⟩, fun _ => rfl⟩
        · rw [map_take _ _ hl', List.sum_append, List.sum_singleton, eb, deref_val, hQ, q1]; omega
      · refine (spec_ok _).2 ⟨_, rfl, ?_, by simp⟩
        rw [take_succ_get _ _ hl', List.mem_append, not_or, ← h1, eb, List.mem_singleton]
        refine ⟨by simp, fun ⟨d, d'⟩ => absurd ?_ c⟩
        have := lb.resolve_right fun e => d' e.symm
        rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨d, by scalar_tac⟩
    · rintro it it' ⟨r, whole⟩ e' hr
      unfold respond.clear_sum_loop.body
      simp only [e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [owned_length])] at hr⟩
  rintro ⟨z2, whole⟩ ⟨h1, h2⟩
  simp only [uncurry_apply_pair]
  dsimp only at h1 h2
  split <;> rename_i c
  · rw [if_neg (h1.1 c)]; exact (spec_ok _).2 (.some (h2 c))
  · rw [if_pos (by by_contra n; exact c (h1.2 n))]; exact (spec_ok _).2 .none

theorem centre_loop_spec (M : U32) (hM : 2 ^ 20 - 3 ≤ M.val ∧ M.val ≤ 2 ^ 20) (z : alloc.vec.Vec Poly) {n} {f : ℕ → ℤ}
    (hz : Words n z.val (f · % M.val)) (k : Usize) (hk : k.val = 256 * n) : respond.masked_sum_loop2 ⟨0#usize, k⟩ M z
      ⦃ r => Words n r.val fun p => if f p % M.val < (M.val + 1) / 2 then f p % M.val else f p % M.val + 8380417 - M.val ⦄ := by
  have hQ := Mldsa.Q_val
  unfold respond.masked_sum_loop2
  refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => Words n r.val fun p => if p < k then
    (if f p % M.val < (M.val + 1) / 2 then f p % M.val else f p % M.val + 8380417 - M.val) else f p % M.val) _ _ _ _ (by simp) (hz.start _) ?_ ?_
  · intro p it it' r hp e h
    have lr := h.1
    unfold respond.masked_sum_loop2.body
    simp only [e, bind_tc_ok]
    refine spec_bind (div_spec p) fun i hi => spec_bind (vec_index r i (by omega)) fun a ha => spec_bind (rem_spec p) fun j hj => ?_
    refine spec_bind (Mldsa.read_spec a j (show _ < 256 by omega)) fun u hu => ?_
    have eu := h.read (by omega) hi hj ha hu
    have := Int.emod_lt_of_pos (f p.val) (show (0 : ℤ) < M.val by omega)
    refine spec_bind (core.num.U32.div_ceil_spec M 2#u32 (by simp)) fun i2 h2 => ?_
    replace h2 : i2.val = (M.val + 1) / 2 := h2
    refine spec_bind (Pₘ := fun s : U32 => (s.val : ℤ) = if f p.val % M.val < (M.val + 1) / 2 then f p.val % M.val
      else f p.val % M.val + 8380417 - M.val) ?_ fun t ht => ?_
    · split <;> rename_i d
      · have d : u.val < i2.val := d
        exact (spec_ok _).2 (by rw [if_pos (by omega), eu])
      · have d : ¬ u.val < i2.val := d
        refine spec_bind (U32.add_spec (by rw [hQ, U32.max_eq]; omega)) fun i3 h3 => spec_mono (U32.sub_spec (by omega)) fun s hs => ?_
        have := hs.1
        rw [if_neg (by omega)]; omega
    refine spec_bind (div_spec p) fun i' hi' => spec_bind (Signed.vec_write r i' (by omega)) ?_
    rintro ⟨a2, back⟩ ⟨e2, hback⟩
    refine spec_bind (rem_spec p) fun j' hj' => spec_bind (Array.update_spec a2 j' t (by simp; omega)) fun a3 e3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback]
    exact h.write (by omega) hi' hj' e2 e3 ht
  · intro it it' r e h
    unfold respond.masked_sum_loop2.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.stop hk⟩
theorem masked_sum_spec (h : IsRow x ρ) (v : Slice (alloc.vec.Vec U8)) (fits : ∀ b ∈ owned v.val, b.length = 640 * ρ.l) {w U o}
    (hw : IsOffset ρ w U o) (M : U32) (hM : 2 ^ 20 - 3 ≤ M.val ∧ M.val ≤ 2 ^ 20) : respond.masked_sum x v w M ⦃ z => z.length = ρ.l ∧
      AllRed z.val ρ.l ∧ vq z.val ρ.l = modq (polys ρ.l fun p => (U p + ((owned v.val).map (unpacked 20 · p)).sum).bmod M.val) ⦄ := by
  have := h.sizes.k
  obtain ⟨hb, ⟨u₀, rfl, hu⟩, -⟩ := hw
  unfold respond.masked_sum
  refine spec_bind (l1_spec h) fun n hn => spec_bind (zero_rows _) fun z hz => ?_
  rw [hn] at hz
  refine spec_bind (Pₘ := fun r => r.1 = w ∧ Words ρ.l r.2.val fun p => if p < 256 then u₀ p % M.val else 0) ?_ fun ⟨w', z1⟩ ⟨ew, h1⟩ => ?_
  · unfold respond.masked_sum_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => Words ρ.l r.val fun p => if p < k then u₀ p % M.val else 0) _ _ _ _ (by simp)
      (hz.start _) ?_ ?_
    · rintro i it it' r hi e hr
      have hi : i.val < 256 := hi
      have lr := hr.1
      obtain ⟨u1, u2⟩ := hu _ hi
      rw [abs_le] at u2
      unfold respond.masked_sum_loop0.body
      simp only [e, bind_tc_ok, lift]
      refine spec_bind (array_index w.u0 i hi) fun c hc => ?_
      rw [← hc] at u1
      have em : (UScalar.hcast .I32 M).val = M.val := by
        rw [UScalar.hcast_val_eq]; exact Signed.b32 (by rw [abs_lt]; omega)
      refine spec_bind (I32.mul_spec (x := 16#i32) (by rw [em, I32.min_eq]; simp; omega) (by rw [em, I32.max_eq]; simp; omega)) fun i3 h3 => ?_
      replace h3 : i3.val = 16 * M.val := by rw [h3, em]; rfl
      refine spec_bind (I32.add_spec (by rw [I32.min_eq]; omega) (by rw [I32.max_eq]; omega)) fun i4 h4 => ?_
      refine spec_bind (U32.rem_spec _ (by omega)) fun low hlow => ?_
      have el : (low.val : ℤ) = u₀ i.val % M.val := by
        have : ((IScalar.hcast .U32 i4).val : ℤ) = u₀ i.val + M.val * 16 := by
          rw [IScalar.hcast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega
        rw [hlow, Int.natCast_mod, this, Int.add_mul_emod_self_left]
      refine spec_bind (Signed.vec_write r 0#usize (by simp; omega)) ?_
      rintro ⟨a1, back⟩ ⟨e1, hb⟩
      refine spec_bind (Array.update_spec a1 i low (by simpa using hi)) fun a2 h6 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hb]
      exact hr.write (G := fun _ => 0) (by omega) (by simp; omega) (by omega) e1 h6 el
    · rintro it it' r e h
      unfold respond.masked_sum_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
  dsimp only at h1 ew
  subst w'
  simp only [uncurry_apply_pair]
  refine spec_bind (Signed.vec_write z1 1#usize (by rw [h1.1]; simp; omega)) ?_
  rintro ⟨a1, back⟩ ⟨e1, hb1⟩
  refine spec_bind (Array.update_spec a1 w.b 1#u32 (by simp; omega)) fun a2 h6 => ?_
  have h2 : Words ρ.l (back a2).val fun p => RimeCappedLevers.File.lift u₀ w.b.val p % M.val := by
    rw [hb1]; exact (h1.unit (by omega) hb e1 h6).congr fun p _ => lift_mod _ _ _ (by omega)
  generalize back a2 = z2 at h2
  generalize RimeCappedLevers.File.lift u₀ w.b.val = U at h2 ⊢
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Poly => Words ρ.l r.val fun p =>
    (U p + ((owned v.val).map (unpacked 20 · p)).sum) % M.val) ?_ fun z3 h3 => ?_
  · have lo := owned_length v.val
    unfold respond.masked_sum_loop1
    refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => Words ρ.l r.val fun p =>
      (U p + (((owned v.val).take k).map (unpacked 20 · p)).sum) % M.val) _ _ _ _ (by simp) (by simpa using h2) ?_ ?_
    · intro l it it' r hl e' hr
      have hl : l.val < v.val.length := by simpa using hl
      unfold respond.masked_sum_loop1.body
      simp only [e', bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      refine spec_bind (slice_index v l hl) fun b hb => ?_
      have eb : (owned v.val)[l.val]! = bytes b.val := by rw [owned_get _ hl, hb]
      have lb : b.val.length = 640 * ρ.l := by rw [← bytes_length, ← eb]; exact fits _ (get_mem (by omega))
      refine spec_bind (l1_spec h) fun m hm => spec_bind (values_spec b.deref 0#usize 20#u32 m (m := 20) rfl (by omega) (by omega) (by simp; omega))
        fun y hy => ?_
      rw [hm, deref_val, show (0#usize).val = 0 from rfl, List.drop_zero] at hy
      refine spec_bind (add_mod_spec y.deref M r.slice (by omega) (by omega) (by rw [deref_val]; exact hy) hr fun p _ =>
        ⟨(unpacked_range _ _ _).2.trans (by norm_num), (Int.emod_lt_of_pos _ (by omega)).trans (by omega)⟩) fun r' h' =>
        (spec_ok _).2 ⟨_, rfl, h'.congr fun p _ => ?_⟩
      rw [map_take _ _ (by omega), List.sum_append, List.sum_singleton, eb, Int.emod_add_emod, add_assoc]
    · intro it it' r e' hr
      unfold respond.masked_sum_loop1.body
      simp only [e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lo])] at hr⟩
  refine spec_bind (places_spec _ (by rw [vec_len_val, h3.1]; omega)) fun k hk => ?_
  rw [vec_len_val, h3.1] at hk
  refine spec_mono (centre_loop_spec M hM z3 h3 k hk) fun r hr => hr.mod_q fun p _ => ?_
  generalize U p + ((owned v.val).map (unpacked 20 · p)).sum = s
  have := Int.emod_lt_of_pos s (show (0 : ℤ) < M.val by omega)
  rw [Int.bmod_def, show (q : ℤ) = 8380417 from rfl]
  split_ifs
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, by push_cast; rw [add_zero]⟩
theorem sum_spec (h : IsRow x g.ρ) (v : Slice (alloc.vec.Vec U8)) (hv : ∀ b ∈ owned v.val, g.Framed b) {w u o}
    (hw : IsOffset g.ρ w u o) : respond.sum x v w ⦃ (Option.Rel (fun z Z => z.length = g.ρ.l ∧ AllRed z.val g.ρ.l ∧
      vq z.val g.ρ.l = modq (polys g.ρ.l Z)) · (g.sum u (owned v.val))) ⦄ := by
  unfold respond.sum Group.sum
  unfold Group.Framed at hv
  have hk := h.kind
  cases e : x.kind <;> rw [e] at hk <;> simp only [← hk, kind] at hv ⊢
  · refine spec_mono (clear_sum_spec h v (fun b hb => (hv b hb).imp_left And.left) hw) fun r hr => ?_
    generalize (if [0] ∈ owned v.val then none else _ : Option (ℕ → ℤ)) = s at hr
    cases hr with
    | none => exact .none
    | some a => exact .some (a.mod_q fun p _ => ⟨Int.emod_lt_of_pos _ (by decide), ZMod.intCast_mod _ _⟩)
  · refine spec_bind (Pₘ := fun s : U32 => s.val = 2 ^ 20) (by step*) fun M hM => ?_
    refine spec_bind (masked_sum_spec h v hv hw M (by omega)) fun z hz => (spec_ok _).2 (.some ?_)
    rwa [hM] at hz
  · refine spec_bind prime_val fun M hM => ?_
    refine spec_bind (masked_sum_spec h v (fun b hb => (hv b hb).1) hw M (by rw [hM]; decide)) fun z hz => (spec_ok _).2 (.some ?_)
    rwa [hM] at hz
end Refine.RimeEarned.Resp
