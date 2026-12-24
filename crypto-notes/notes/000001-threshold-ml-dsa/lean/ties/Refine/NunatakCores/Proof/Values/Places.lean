import Refine.NunatakCores.Proof.Values.Lanes
/-! # Values at the places of a slot -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof


theorem count_places (W : Words64) (runs : alloc.vec.Vec (Usize × Usize)) (h : (spread (pairs runs)).length < 2 ^ 32) :
    values.count runs ⦃ r => r.val = (spread (pairs runs)).length ⦄ := by
  have M := Copy.usize_max W
  unfold values.count values.count_loop
  refine index_loop _ (fun r (s : Usize) => s.val = (spread ((pairs runs).take r)).length) _ _ _ _ (by simp) (by simp [spread]) ?_ ?_
  · intro r it it' y hr e ey
    have hr' : r.val < runs.val.length := by simpa using hr
    have hr2 : r.val < (pairs runs).length := by rwa [pairs_length]
    have e1 := congrArg List.length (spread_take_succ _ _ hr2)
    have e2 := spread_take_le (pairs runs) (r.val + 1)
    rw [pairs_at _ _ hr'] at e1
    simp only [List.length_append, List.length_range'] at e1
    simp only [values.count_loop.body, e, bind_tc_ok]
    step as ⟨z1, z2, hz⟩
    obtain rfl : z2 = runs.val[r.val].2 := congrArg Prod.snd hz
    step as ⟨t, ht⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' y e ey
    simp only [values.count_loop.body, e, bind_tc_ok]
    rw [vec_len_val, ← pairs_length, List.take_length] at ey
    exact ⟨_, rfl, ey⟩

variable {T : Type} [Inhabited T]
theorem run_values (l : List T) (o a n : ℕ) (h : o + a + n ≤ l.length) :
    (l.drop (o + a)).take n = (List.range' a n).map fun i => l[o + i]! := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have : i < n := by simpa using h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range', Nat.one_mul]
  rw [getElem!_pos l _ (by omega)]
  congr 1; omega

variable (W : Words64)
include W
theorem gather_item (copy : core.marker.Copy T) (hc : ∀ x, copy.cloneInst.clone x = .ok x) (all : Slice T) (n x : Usize)
    (runs : alloc.vec.Vec (Usize × Usize)) (out : alloc.vec.Vec T) (hx : (x.val + 1) * n.val ≤ all.val.length)
    (ho : out.val.length + (spread (pairs runs)).length < 2 ^ 64) (hw : Within (pairs runs) n.val) :
    values.gather_loop0_loop0 copy ⟨0#usize, runs.len⟩ all n runs out x
      ⦃ r => r.val = out.val ++ (spread (pairs runs)).map fun l => all.val[x.val * n.val + l]! ⦄ := by
  have M := Copy.usize_max W
  have la := all.property
  have e0 : (x.val + 1) * n.val = x.val * n.val + n.val := by ring
  unfold values.gather_loop0_loop0
  refine index_loop _ (fun r (s : alloc.vec.Vec T) => s.val = out.val ++ (spread ((pairs runs).take r)).map fun l => all.val[x.val * n.val + l]!)
    _ _ _ _ (by simp) (by simp [spread]) ?_ ?_
  · intro r it it' y hr e ey
    have hr' : r.val < runs.val.length := by simpa using hr
    have hr2 : r.val < (pairs runs).length := by rwa [pairs_length]
    have e1 := spread_take_succ _ _ hr2
    have e2 := spread_take_le (pairs runs) (r.val + 1)
    have e3 := hw _ (List.getElem_mem hr2)
    rw [pairs_at _ _ hr'] at e1 e3
    dsimp only at e1 e3
    have e4 := congrArg List.length e1
    have e5 := congrArg List.length ey
    simp only [List.length_append, List.length_range', List.length_map] at e4 e5
    simp only [values.gather_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨x1, x2, hx'⟩
    obtain rfl : x1 = runs.val[r.val].1 := congrArg Prod.fst hx'
    step as ⟨i2, hi2⟩
    step as ⟨s, s1, s2⟩
    step as ⟨z1, z2, hz⟩
    obtain rfl : z2 = runs.val[r.val].2 := congrArg Prod.snd hz
    have ls : runs.val[r.val].2.val ≤ s.length := by rw [s2, Slice.length]; omega
    step as ⟨u, u1, u2⟩
    have eu : u.val = (List.range' runs.val[r.val].1.val runs.val[r.val].2.val).map fun i => all.val[x.val * n.val + i]! := by
      rw [← run_values _ _ _ _ (by omega), u1, s1, hi2, hi]; simp [List.slice]
    refine spec_bind (extend_spec' _ hc y u (by rw [eu]; simp; omega)) fun v hv => ?_
    exact ⟨_, rfl, by rw [hv, ey, e1, eu]; simp⟩
  · intro it it' y e ey
    simp only [values.gather_loop0_loop0.body, e, bind_tc_ok]
    rw [vec_len_val, ← pairs_length, List.take_length] at ey
    exact ⟨_, rfl, ey⟩
@[step] theorem gather_spec {T : Type} [Inhabited T] (copy : core.marker.Copy T) (hc : ∀ x, copy.cloneInst.clone x = .ok x) (all : Slice T) (n : Usize)
    (runs : alloc.vec.Vec (Usize × Usize)) (hr : (spread (pairs runs)).length < 2 ^ 32) (hn : 0 < n.val) (ha : all.val.length < 2 ^ 32)
    (hw : Within (pairs runs) n.val) : values.gather copy all n runs ⦃ r => r.val = gathered all.val n.val (spread (pairs runs)) ⦄ := by
  have M := Copy.usize_max W
  have big : ∀ k ≤ all.val.length / n.val, k * (spread (pairs runs)).length ≤ 2 ^ 32 * (2 ^ 32 - 1) - (2 ^ 32 - 1) := fun k hk => by
    have : k ≤ 2 ^ 32 - 1 := by have := Nat.div_le_self all.val.length n.val; omega
    exact (Nat.mul_le_mul this (Nat.le_sub_one_of_lt hr)).trans (by norm_num)
  unfold values.gather values.gather_loop0
  step as ⟨i1, h1⟩
  refine spec_bind (count_places W runs hr) fun i2 h2 => ?_
  have := big i1.val (by simp [h1])
  step as ⟨i3, h3⟩
  step as ⟨i5, h5⟩
  have e5 : i5.val = all.val.length / n.val := by simp [h5]
  refine index_loop _ (fun k (s : alloc.vec.Vec T) => s.val = (List.range k).flatMap (fun x => (spread (pairs runs)).map fun l => all.val[x * n.val + l]!) ∧
    s.val.length = k * (spread (pairs runs)).length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro x it it' y hx e ⟨ey, ly⟩
    have := big x.val (by omega)
    have hx' : (x.val + 1) * n.val ≤ all.val.length := (Nat.mul_le_mul_right _ (by omega)).trans (Nat.div_mul_le_self all.val.length n.val)
    simp only [values.gather_loop0.body, e, bind_tc_ok]
    refine spec_bind (gather_item W copy hc all n x runs y hx' (by omega) hw) fun v hv => ?_
    refine ⟨_, rfl, by rw [hv, ey, List.range_succ, List.flatMap_append]; simp, ?_⟩
    rw [hv, List.length_append, ly, List.length_map]; ring
  · rintro it it' y e ⟨ey, -⟩
    simp only [values.gather_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [ey, e5, gathered]⟩

/-- y is all with the items before x written, and the places P of item x. -/
def Put (all part : List T) (n : ℕ) (places P : List ℕ) (x : ℕ) (y : List T) : Prop :=
  y.length = all.length ∧ ∀ i < all.length, y[i]! =
    if (i / n < x ∧ i % n ∈ places) ∨ (i / n = x ∧ i % n ∈ P) then part[i / n * places.length + places.idxOf (i % n)]! else all[i]!
theorem scatter_item (copy : core.marker.Copy T) (all y part : Slice T) (n t x : Usize)
    (runs : alloc.vec.Vec (Usize × Usize)) (hx : (x.val + 1) * n.val ≤ all.val.length) (hn : 0 < n.val)
    (hw : Within (pairs runs) n.val) (hd : (spread (pairs runs)).Nodup) (ht : t.val = x.val * (spread (pairs runs)).length)
    (hp : (x.val + 1) * (spread (pairs runs)).length ≤ part.val.length) (h : Put all.val part.val n.val (spread (pairs runs)) [] x.val y.val) :
    values.scatter_loop0_loop0 copy ⟨0#usize, runs.len⟩ y n runs part t x ⦃ r t' => t'.val = (x.val + 1) * (spread (pairs runs)).length ∧
      Put all.val part.val n.val (spread (pairs runs)) [] (x.val + 1) r.val ⦄ := by
  have M := Copy.usize_max W
  have la := all.property
  have lp := part.property
  have e0 : (x.val + 1) * n.val = x.val * n.val + n.val := by ring
  have e0' : (x.val + 1) * (spread (pairs runs)).length = x.val * (spread (pairs runs)).length + (spread (pairs runs)).length := by ring
  unfold values.scatter_loop0_loop0
  refine index_loop _ (fun r (s : Slice T × Usize) => s.2.val = t.val + (spread ((pairs runs).take r)).length ∧
    Put all.val part.val n.val (spread (pairs runs)) (spread ((pairs runs).take r)) x.val s.1.val) _ _ _ _ (by simp) ⟨by simp [spread], h⟩ ?_ ?_
  · rintro r it it' ⟨y, t'⟩ hr e ⟨et, ly, h⟩
    dsimp only at et ly h
    have hr' : r.val < runs.val.length := by simpa using hr
    have hr2 : r.val < (pairs runs).length := by rwa [pairs_length]
    have e1 := spread_take_succ _ _ hr2
    have e2 := spread_take_le (pairs runs) (r.val + 1)
    have e3 := hw _ (List.getElem_mem hr2)
    have e6 := fun d hd' => spread_fresh (pairs runs) r.val d hr2 hd' hd
    rw [pairs_at _ _ hr'] at e1 e3 e6
    dsimp only at e1 e3 e6
    have e4 := congrArg List.length e1
    simp only [List.length_append, List.length_range'] at e4
    simp only [values.scatter_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨x1, x2, hx'⟩
    obtain rfl : x1 = runs.val[r.val].1 := congrArg Prod.fst hx'
    step as ⟨i2, hi2⟩
    step as ⟨s, back, s1, s2, s3⟩
    step as ⟨z1, z2, hz⟩
    obtain rfl : z2 = runs.val[r.val].2 := congrArg Prod.snd hz
    have ls : runs.val[r.val].2.val ≤ s.length := by rw [s2, Slice.length]; omega
    step as ⟨u, back1, u1, u2, u3⟩
    step as ⟨w1, w2, hw'⟩
    obtain rfl : w2 = runs.val[r.val].2 := congrArg Prod.snd hw'
    step as ⟨i5, hi5⟩
    step as ⟨v, v1, v2⟩
    have lv : v.val.length = runs.val[r.val].2.val := by have : v.val.length = _ := v2; omega
    have ls' : s.val.length = y.val.length - i2.val := s2
    have : u.length = v.length := by rw [u2, v2]; omega
    step as ⟨c, hc'⟩
    step as ⟨a1, a2, ha⟩
    obtain rfl : a2 = runs.val[r.val].2 := congrArg Prod.snd ha
    step as ⟨t2, ht2⟩
    refine ⟨_, rfl, by dsimp only; omega, by simp [s3, ly], fun k hk => ?_⟩
    dsimp only
    have dm := Nat.div_add_mod k n.val
    rw [s3, u3, hc', e1]
    by_cases c1 : i2.val ≤ k ∧ k < i2.val + runs.val[r.val].2.val
    · have d1 : k / n.val = x.val := Nat.div_eq_of_lt_le (by omega) (by omega)
      have d2 : k % n.val = runs.val[r.val].1.val + (k - i2.val) := by rw [d1, Nat.mul_comm] at dm; omega
      rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), List.getElem!_setSlice!_middle _ _ _ _ (by omega), v1,
        List.getElem!_slice _ _ _ _ (by omega), if_pos (.inr ⟨d1, by rw [d2]; simp [List.mem_range'_1]; omega⟩), d1, d2,
        (e6 _ (by omega)).2.2]
      congr 1; omega
    · have e7 : ((y.val.setSlice! i2.val (s.val.setSlice! 0 v.val)))[k]! = y.val[k]! := by
        by_cases c2 : k < i2.val
        · rw [List.getElem!_setSlice!_same _ _ _ _ (.inl c2)]
        · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), List.getElem!_setSlice!_same _ _ _ _ (by omega), s1]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
          congr 2; omega
      rw [e7, h k hk]
      refine if_congr (or_congr_right (and_congr_right fun d1 => ?_)) rfl rfl
      rw [d1, Nat.mul_comm] at dm
      simp only [List.mem_append, List.mem_range'_1]
      exact ⟨.inl, fun z => z.resolve_right (by omega)⟩
  · rintro it it' ⟨y, t'⟩ e ⟨et, ly, h⟩
    simp only [values.scatter_loop0_loop0.body, e, bind_tc_ok]
    rw [vec_len_val, ← pairs_length, List.take_length] at et h
    refine ⟨_, rfl, by dsimp only at et ⊢; omega, ly, fun i hi => ?_⟩
    rw [h i hi]
    exact if_congr (by simp only [List.not_mem_nil, and_false, or_false, ← or_and_right]; exact and_congr_left fun _ => by omega) rfl rfl
set_option linter.unusedVariables false in
@[step] theorem scatter_spec {T : Type} [Inhabited T] (copy : core.marker.Copy T) (hc : ∀ x, copy.cloneInst.clone x = .ok x) (all : Slice T) (n : Usize)
    (runs : alloc.vec.Vec (Usize × Usize)) (part : Slice T) (hr : (spread (pairs runs)).length < 2 ^ 32) (hn : 0 < n.val)
    (ha : all.val.length < 2 ^ 32) (hw : Within (pairs runs) n.val) (hd : (spread (pairs runs)).Nodup)
    (hp : all.val.length / n.val * (spread (pairs runs)).length ≤ part.val.length) :
    values.scatter copy all n runs part ⦃ r => r.val = scattered all.val n.val (spread (pairs runs)) part.val ⦄ := by
  unfold values.scatter values.scatter_loop0
  step as ⟨i1, h1⟩
  have e1 : i1.val = all.val.length / n.val := by simp [h1]
  refine index_loop _ (fun k (s : Slice T × Usize) => s.2.val = k * (spread (pairs runs)).length ∧
    Put all.val part.val n.val (spread (pairs runs)) [] k s.1.val) _ _ _ _ (by simp) ⟨by simp, rfl, fun i _ => by simp⟩ ?_ ?_
  · rintro x it it' ⟨y, t⟩ hx e ⟨et, h⟩
    have hx' : (x.val + 1) * n.val ≤ all.val.length := (Nat.mul_le_mul_right _ (by omega)).trans (Nat.div_mul_le_self all.val.length n.val)
    simp only [values.scatter_loop0.body, e, bind_tc_ok]
    refine spec_bind (scatter_item W copy all y part n t x runs hx' hn hw hd et ((Nat.mul_le_mul_right _ (by omega)).trans hp) h) ?_
    rintro ⟨v, t'⟩ hv
    exact ⟨_, rfl, hv⟩
  · rintro it it' ⟨y, t⟩ e ⟨-, ly, h⟩
    simp only [values.scatter_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, List.ext_getElem (by simpa [scattered] using ly) fun i h1 h2 => ?_⟩
    have hi : i < all.val.length := ly ▸ h1
    have := h i hi
    rw [getElem!_pos y.val _ h1, getElem!_pos all.val _ hi, e1] at this
    simp only [scattered, List.getElem_mapIdx]
    rw [this]
    exact if_congr (by simp) rfl rfl

end Refine.NunatakCores.Proof
