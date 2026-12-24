import Refine.LargeEngine.Proof.Points.Inverse
/-! # The weights of interpolation -/
noncomputable section
namespace Refine.LargeEngine.Proof.Points
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring)
open Roots (set_same set_other sget vget vget' vmut' push_last push_before)
variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ : Ring}

theorem prod_erase_succ {R : Type} [CommRing R] (f : ℕ → R) (k i : ℕ) :
    ∏ j ∈ (range (k + 1)).erase i, f j = if k = i then ∏ j ∈ (range k).erase i, f j else (∏ j ∈ (range k).erase i, f j) * f k := by
  rw [range_add_one]
  split
  · subst_vars; rw [erase_insert (by simp), erase_eq_of_notMem (by simp)]
  · rw [erase_insert_of_ne ‹_›, prod_insert (by simp), mul_comm]

variable [L : Laws B ρ] (ne : ρ ≠ .Huge) {nodes targets : Slice Element} {x y : List (Pt ρ)} (hx : AreElems ρ nodes.val x)
  (hy : AreElems ρ targets.val y) (n : Usize) (hn : n.val = x.length)
include ne hx hn

theorem under_spec (i : Usize) (hi : i.val < x.length) {a : Element} (ha : IsElem ρ a 1) :
    points.lagrange_loop0_loop0 B ⟨0#usize, n⟩ nodes i a ⦃ r => IsElem ρ r (∏ k ∈ (range x.length).erase i.val, (x.getD i.val 0 - x.getD k 0)) ⦄ := by
  have lx := elems_length hx
  unfold points.lagrange_loop0_loop0
  refine index_loop _ (fun k (s : Element) => IsElem ρ s (∏ j ∈ (range k).erase i.val, (x.getD i.val 0 - x.getD j 0))) _ _ _ _ (by simp)
    (by simpa using ha) ?_ ?_
  · rintro k it it' s hk nx p
    simp only [points.lagrange_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, prod_erase_succ]
    split
    · rename_i c
      have c := (Roots.bne_val _ _).1 c
      simp only [sget nodes i (by omega), sget nodes k (by omega), bind_tc_ok]
      exact spec_bind (sub_spec ne (elems_at hx hi) (elems_at hx (by omega))) fun u hu => spec_bind (mul_spec ne p hu) fun v hv =>
        (spec_ok _).2 ⟨_, rfl, by rwa [if_neg c]⟩
    · rename_i c
      have c := not_not.1 (mt (Roots.bne_val _ _).2 c)
      exact (spec_ok _).2 ⟨_, rfl, by rwa [if_pos c]⟩
  · rintro it it' s nx p
    simp only [points.lagrange_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ p⟩
theorem below_spec (cap : x.length ≤ 512) (v : alloc.vec.Vec Element) (hv : v.val = []) :
    points.lagrange_loop0 B ⟨0#usize, n⟩ nodes n v ⦃ r => r.val.length = x.length ∧ ∀ i < x.length,
      IsElem ρ r.val[i]! (Ring.inverse (∏ k ∈ (range x.length).erase i, (x.getD i 0 - x.getD k 0))) ⦄ := by
  unfold points.lagrange_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec Element) => s.val.length = k ∧ ∀ i < k,
    IsElem ρ s.val[i]! (Ring.inverse (∏ k ∈ (range x.length).erase i, (x.getD i 0 - x.getD k 0)))) _ _ _ _ (by simp) ⟨by simp [hv], by simp⟩ ?_ ?_
  · rintro i it it' s hi nx ⟨l, p⟩
    simp only [points.lagrange_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (one_spec (ρ := ρ)) fun a ha => spec_bind (under_spec ne hx n hn i (by omega) ha) fun u hu =>
      spec_bind (inverse_spec ne hu) fun w hw => ?_
    step as ⟨s1, h1⟩
    refine ⟨_, rfl, by simp [h1, l], fun j hj => ?_⟩
    rw [h1]
    by_cases c : j = i.val
    · rwa [c, ← l, push_last, l]
    · rw [push_before (by omega)]; exact p j (by omega)
  · rintro it it' s nx p
    simp only [points.lagrange_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ p⟩
include hy
theorem after_spec (t : Usize) (ht : t.val < y.length) (v : alloc.vec.Vec Element) (l : v.val.length = x.length + 1)
    (last : IsElem ρ v.val[x.length]! 1) : points.lagrange_loop1_loop0 B ⟨0#usize, n⟩ nodes targets n v t ⦃ r => r.val.length = x.length + 1 ∧
      ∀ j ≤ x.length, IsElem ρ r.val[j]! (∏ k ∈ Ico j x.length, (y.getD t.val 0 - x.getD k 0)) ⦄ := by
  have lx := elems_length hx
  have ly := elems_length hy
  unfold points.lagrange_loop1_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec Element) => s.val.length = x.length + 1 ∧ ∀ j ≤ x.length, x.length - k ≤ j →
    IsElem ρ s.val[j]! (∏ k ∈ Ico j x.length, (y.getD t.val 0 - x.getD k 0))) _ _ _ _ (by simp) ⟨l, fun j h1 h2 => ?_⟩ ?_ ?_
  · obtain rfl : j = x.length := le_antisymm h1 h2
    simpa using last
  · rintro k it it' s hk nx ⟨l, p⟩
    simp only [points.lagrange_loop1_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    simp only [vget' s i (by omega), sget targets t (by omega), bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    simp only [sget nodes i2 (by omega), bind_tc_ok]
    refine spec_bind (sub_spec ne (elems_at hy ht) (elems_at hx (by omega))) fun u hu =>
      spec_bind (mul_spec ne (p i.val (by omega) (by omega)) hu) fun w hw => ?_
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    simp only [vmut' s i4 (by omega), bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using l, fun j h h' => ?_⟩
    rw [alloc.vec.Vec.set_val_eq]
    by_cases c : i4.val = j
    · rw [← c, set_same (by omega), prod_eq_prod_Ico_succ_bot (by omega), mul_comm, show i4.val + 1 = i.val by omega, show i4.val = i2.val by omega]
      exact hw
    · rw [set_other _ c]; exact p j h (by omega)
  · rintro it it' s nx ⟨l, p⟩
    simp only [points.lagrange_loop1_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun j h => p j h (by omega)⟩
theorem row_spec (cap : x.length ≤ 512) (t : Usize) (ht : t.val < y.length) (below after out : alloc.vec.Vec Element) (pre : List (Pt ρ))
    (lb : below.val.length = x.length)
    (hb : ∀ i < x.length, IsElem ρ below.val[i]! (Ring.inverse (∏ k ∈ (range x.length).erase i, (x.getD i 0 - x.getD k 0))))
    (la : after.val.length = x.length + 1) (ha : ∀ j ≤ x.length, IsElem ρ after.val[j]! (∏ k ∈ Ico j x.length, (y.getD t.val 0 - x.getD k 0)))
    (ho : AreElems ρ out.val pre) (lp : pre.length ≤ 2 ^ 20) {a : Element} (one : IsElem ρ a 1) :
    points.lagrange_loop1_loop1 B ⟨0#usize, n⟩ nodes targets below out after t a ⦃ r =>
      AreElems ρ r.val (pre ++ (List.range x.length).map (weightAt x (y.getD t.val 0))) ⦄ := by
  have lx := elems_length hx
  have ly := elems_length hy
  unfold points.lagrange_loop1_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec Element × Element) => AreElems ρ s.1.val (pre ++ (List.range k).map (weightAt x (y.getD t.val 0))) ∧
    IsElem ρ s.2 (∏ j ∈ range k, (y.getD t.val 0 - x.getD j 0))) _ _ _ _ (by simp) ⟨by simpa using ho, by simpa using one⟩ ?_ ?_
  · rintro i it it' ⟨o, s⟩ hi nx ⟨p, p'⟩
    dsimp only at p p'
    have lo := elems_length p
    rw [List.length_append, List.length_map, List.length_range] at lo
    simp only [points.lagrange_loop1_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget below i (by omega)]
    step as ⟨i1, h1⟩
    simp only [vget' after i1 (by omega), bind_tc_ok]
    refine spec_bind (mul_spec ne p' (ha i1.val (by omega))) fun u hu => spec_bind (mul_spec ne (hb i.val (by omega)) hu) fun w hw => ?_
    step as ⟨o1, e1⟩
    simp only [sget targets t (by omega), sget nodes i (by omega), bind_tc_ok]
    refine spec_bind (sub_spec ne (elems_at hy ht) (elems_at hx (by omega))) fun d hd => spec_bind (mul_spec ne p' hd) fun s1 e2 =>
      (spec_ok _).2 ⟨_, rfl, ?_, by rwa [prod_range_succ]⟩
    rw [h1, ← weightAt_eq x _ (by omega)] at hw
    dsimp only
    rw [e1, List.range_succ, List.map_append, ← List.append_assoc]
    exact List.rel_append p (.cons hw .nil)
  · rintro it it' ⟨o, s⟩ nx ⟨p, -⟩
    simp only [points.lagrange_loop1_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ p⟩
omit hn
theorem lagrange_spec (cap : x.length ≤ 512) (cap' : y.length ≤ 512) :
    points.lagrange B nodes targets ⦃ r => AreElems ρ r.val (weightTable x y) ⦄ := by
  have lx := elems_length hx
  have ly := elems_length hy
  have hn : nodes.len.val = x.length := by simpa using lx
  have hm : targets.len.val = y.length := by simpa using ly
  have size : x.length * y.length ≤ 512 * 512 := Nat.mul_le_mul cap cap'
  unfold points.lagrange points.lagrange_loop1
  simp only [L.ring, ne_huge ne, bind_tc_ok, massert, if_true]
  refine spec_bind (below_spec ne hx _ hn cap _ rfl) fun below ⟨lb, hb⟩ => ?_
  refine spec_bind (Usize.mul_spec (by rw [hn, hm]; have := @usize_big; omega)) fun i2 _ => spec_bind (one_spec (ρ := ρ)) fun a ha => ?_
  step as ⟨i3, h3⟩
  have cl : (core.clone.CloneArray 8#usize core.clone.CloneU64).clone a = ok a := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a fun _ _ => rfl)
    exact e
  step as ⟨after, e, la⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec Element × alloc.vec.Vec Element) => AreElems ρ s.1.val (weightTable x (y.take k)) ∧
    s.2.val.length = x.length + 1 ∧ IsElem ρ s.2.val[x.length]! 1) _ _ _ _ (by simp) ⟨.nil, by simp [e, h3, lx], ?_⟩ ?_ ?_
  · rwa [e, getElem!_pos _ _ (by simp [h3, lx]), List.getElem_replicate]
  · rintro t it it' ⟨o, s⟩ ht nx ⟨p, l, p'⟩
    dsimp only at p l p'
    simp only [points.lagrange_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have lp : (weightTable x (y.take t.val)).length ≤ 2 ^ 20 := by
      rw [weightTable_length]
      exact (Nat.mul_le_mul ((List.length_take_le' ..).trans cap') cap).trans (by norm_num)
    refine spec_bind (after_spec ne hx hy _ hn t (by omega) s l p') fun s1 ⟨l1, h1⟩ => spec_bind (one_spec (ρ := ρ)) fun b hb' =>
      spec_bind (row_spec ne hx hy _ hn cap t (by omega) below s1 o _ lb hb l1 h1 p lp hb') fun o1 e1 =>
        (spec_ok _).2 ⟨_, rfl, by rwa [weightTable_succ x y (by omega)], l1, by simpa using h1 _ le_rfl⟩
  · rintro it it' ⟨o, s⟩ nx ⟨p, -⟩
    simp only [points.lagrange_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm, List.take_length] at p⟩

end Refine.LargeEngine.Proof.Points
