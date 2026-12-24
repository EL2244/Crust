import Refine.Serac.Proof.Keygen.Lists
/-! # Masks and bounds -/
noncomputable section
namespace Refine.Serac.Proof.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Wire Public)
open Refine.Serac.Keygen Turn
variable {r : run.Run}

/-- The digits of mask i. -/
def maskOf (bits : List Fp) (i top : ℕ) : List Fp := (bits.drop (108 + 40 * i)).take 40 ++ (bits.drop (9 * top)).take 9
def place (i top j : ℕ) : ℕ := if j < 40 then 108 + 40 * i + j else 9 * top + j - 40
theorem maskOf_facts {bits : List Fp} {i top : ℕ} (h : bits.length = 188) (hi : i < 2) (ht : top < 12) :
    (maskOf bits i top).length = 49 ∧ ∀ j < 49, (maskOf bits i top)[j]! = bits[place i top j]! := by
  refine ⟨by simp [maskOf]; omega, fun j hj => ?_⟩
  rw [maskOf, two_get (m := 40) (by simp; omega), place]
  split <;> simp only [List.getElem!_eq_getElem?_getD] <;> rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  congr 2; omega
theorem digit_spec (i top j : Usize) (hi : i.val < 2) (ht : top.val < 12) (hj : j.val < 49) :
    keygen.digit i top j ⦃ x => x.val = place i.val top.val j.val ⦄ := by
  have := consts; have := @usize_big
  unfold keygen.digit place
  step as ⟨low, hl⟩
  have hl : low.val = 40 := by omega
  split
  · rw [if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    have : low.val * i.val ≤ 80 := by rw [hl]; omega
    step as ⟨b, hb⟩
    rw [hl] at hb
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    simp_all
  · rw [if_neg (by scalar_tac)]
    have : keygen.program.TOP_DIGITS.val * top.val = 9 * top.val := by simp [*]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    omega
theorem sum_take {l : List Fp} {k : ℕ} (h : k < l.length) :
    ((l.take (k + 1)).mapIdx fun j b => b * 2 ^ j).sum = ((l.take k).mapIdx fun j b => b * 2 ^ j).sum + l[k]! * 2 ^ k := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.mapIdx_append, getElem!_pos l k h]
  simp [h.le]
theorem masked_spec (bits digits : Slice U64) (i top : Usize) (s : U64) {y : List Fp} {x : Fp} (hb : HoldsP bits.val y) (hy : y.length = 188)
    (hi : i.val < 2) (ht : top.val < 12) (hd : digits.val.length = 196) (hs : IsP s x) : keygen.masked bits i top digits s ⦃ s' d =>
      IsP s' (x + ((maskOf y i.val top.val).mapIdx fun j b => b * 2 ^ j).sum) ∧ d.val.length = 196 ∧ ∀ j,
        if 98 * i.val ≤ j ∧ j < 98 * i.val + 98 then IsP d.val[j]! (maskOf y i.val top.val)[j % 49]! else d.val[j]! = digits.val[j]! ⦄ := by
  have cs := consts; have := @usize_big; have := hb.length
  obtain ⟨m1, m2⟩ := maskOf_facts hy hi ht
  unfold keygen.masked keygen.masked_loop
  refine index_loop _ (fun k (z : Slice U64 × U64) => IsP z.2 (x + (((maskOf y i.val top.val).take k).mapIdx fun j b => b * 2 ^ j).sum) ∧
    z.1.val.length = 196 ∧ ∀ j, if 98 * i.val ≤ j ∧ j < 98 * i.val + 98 ∧ j % 49 < k then IsP z.1.val[j]! (maskOf y i.val top.val)[j % 49]!
      else z.1.val[j]! = digits.val[j]!) _ _ _ _ (by simp) ⟨by simpa using hs, hd, by simp⟩ ?_ ?_
  · rintro k it it' ⟨d, s⟩ hk e ⟨I1, I2, I3⟩
    rw [cs.1] at hk
    dsimp only at I1 I2 I3
    simp only [keygen.masked_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (digit_spec i top k hi ht hk) fun p hp => ?_
    have : p.val < 188 := by rw [hp, place]; split <;> omega
    step as ⟨b, eb⟩
    have b1 := eb ▸ hb.at (i := p.val) (by omega)
    rw [hp, ← m2 _ hk] at b1
    step as ⟨i2, f2⟩
    have : i2.val * keygen.program.DIGITS.val = 98 * i.val := by rw [cs.1]; omega
    step as ⟨i3, f3⟩
    step as ⟨i4, f4⟩
    step as ⟨d1, g1⟩
    step as ⟨i5, f5⟩
    step as ⟨i6, f6⟩
    have : i6.val * keygen.program.DIGITS.val = 98 * i.val + 49 := by rw [cs.1]; omega
    step as ⟨i7, f7⟩
    step as ⟨i8, f8⟩
    step as ⟨d2, g2⟩
    step as ⟨i9, f9⟩
    have pw : 2 ^ k.val ≤ 2 ^ 48 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have f9 : i9.val = 2 ^ k.val := by
      rw [f9, Nat.shiftLeft_eq, one_mul, U64.size_eq]; exact Nat.mod_eq_of_lt (by omega)
    refine spec_bind (mulP' (by have := b1.1; rw [wideP_eq] at this; rw [f9]; nlinarith)) fun w hw => spec_bind (addP' I1 hw) fun s' hs' =>
      (spec_ok _).2 ⟨_, rfl, ?_, by simp [g2, g1, I2], fun j => ?_⟩
    · rwa [sum_take (by omega), ← add_assoc, ← b1.2, show (2 : Fp) ^ k.val = resP i9 by rw [resP, f9]; push_cast; rfl]
    · dsimp only
      rw [g2, g1, Slice.set_val_eq, Slice.set_val_eq, get_set _ _ _ _ (by simp; omega), get_set _ _ _ _ (by omega)]
      have J := I3 j
      by_cases c : j = i8.val ∨ j = i4.val
      · rw [if_pos (by omega), show j % 49 = k.val by omega]
        rcases c with c | c
        · rwa [if_pos c]
        · rwa [if_neg (by omega), if_pos c]
      · rw [if_neg (show ¬ j = i8.val by omega), if_neg (show ¬ j = i4.val by omega)]
        split at J
        · rwa [if_pos (by omega)]
        · rwa [if_neg (by omega)]
  · rintro it it' ⟨d, s⟩ e ⟨I1, I2, I3⟩
    simp only [keygen.masked_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rw [cs.1] at I1 I3
    refine ⟨_, rfl, by rwa [List.take_of_length_le m1.le] at I1, I2, fun j => ?_⟩
    have J := I3 j
    split at J
    · rwa [if_pos (by omega)]
    · rwa [if_neg (by omega)]

theorem caps_at (i : Usize) (hi : i.val < 2) : Array.index_usize key.CAPS i ⦃ y => y.val = cap i.val ⦄ := by
  rw [arr_at (n := 2#usize) _ i _ rfl hi, spec_ok]
  obtain e | e : i.val = 0 ∨ i.val = 1 := by omega
  all_goals rw [e]; simp [key.CAPS, cap, Array.make]
theorem cap_lt {i : ℕ} (hi : i < 2) : cap i < 2 ^ 24 := by interval_cases i <;> decide
theorem ends_spec (d : U64) (y : I64) {x : Fp} {c : ℕ} (hd : IsP d x) (hy : y.val = c) (hc : c < 2 ^ 24) : keygen.ends d y ⦃ a => ∃ u v w,
    a.val = [u, v, w] ∧ u.val = x.val + 1 ∧ v.val = (x - c).val ∧ IsP w (if x.val < c then 1 else 0) ⦄ := by
  have h := hd.1
  rw [wideP_eq] at h
  have cast : (IScalar.hcast .U64 y).val = c := by rw [IScalar.hcast_val_eq, hy]; simp; omega
  unfold keygen.ends
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  refine spec_bind (subP' hd (isP_of_val cast (by rw [wideP_eq]; omega))) fun v hv => (spec_ok _).2 ⟨_, _, _, rfl, by rw [hu, hd.val], hv.val, ?_⟩
  rw [← hd.val]
  split
  · rw [decide_eq_true (show d < IScalar.hcast .U64 y by rw [UScalar.lt_equiv, cast]; assumption)]; exact isP_one
  · rw [decide_eq_false (show ¬ d < IScalar.hcast .U64 y by rw [UScalar.lt_equiv, cast]; assumption)]; exact isP_zero
theorem bounds_spec (d : Slice U64) (b : Array U64 4#usize) {D : List Fp} (h : HoldsP d.val D) (hD : D.length = 2) :
    keygen.Keygen.compare_masks_loop ⟨0#usize, 2#usize⟩ d b ⦃ a =>
      nats a.val = (List.range 2).flatMap fun i => [D[i]!.val + 1, (D[i]! - cap i).val] ⦄ := by
  have := h.length
  unfold keygen.Keygen.compare_masks_loop
  refine index_loop _ (fun k (a : Array U64 4#usize) => nats (a.val.take (2 * k)) = (List.range k).flatMap fun i => [D[i]!.val + 1, (D[i]! - cap i).val])
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' a hi e I
    have hi : i.val < 2 := hi
    have la : a.val.length = 4 := a.property
    simp only [keygen.Keygen.compare_masks_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, f1⟩
    step as ⟨i2, f2⟩
    step as ⟨i3, f3⟩
    step as ⟨s, back, hs, hl, hb⟩
    step as ⟨x, hx⟩
    refine spec_bind (caps_at i hi) fun y hy => spec_bind (ends_spec x y (hx ▸ h.at _) hy (cap_lt hi)) fun z ⟨u, v, w, ez, eu, ev, _⟩ => ?_
    step as ⟨s1, h1, l1⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s s1 (by show Slice.length _ = Slice.length _; omega) as ⟨s2, h2⟩
    refine ⟨_, rfl, ?_⟩
    have e2 : s2.val = [u, v] := by rw [h2, h1]; simp [ez, List.slice]
    rw [hb, e2, List.range_succ, List.flatMap_append, ← I, List.setSlice!, f1, la]
    simp only [List.length_cons, List.length_nil, show min 2 (4 - 2 * i.val) = 2 by omega]
    rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]
    simp [nats, eu, ev]
  · intro it it' a e I
    simp only [keygen.Keygen.compare_masks_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at I⟩

end Refine.Serac.Proof.Keygen
