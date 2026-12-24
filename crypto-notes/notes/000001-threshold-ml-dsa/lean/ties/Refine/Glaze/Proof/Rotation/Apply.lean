import Refine.Glaze.Proof.Rotation.Expand
/-! # apply -/
noncomputable section
namespace Refine.Glaze.Rotation
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze Classical Finset
open Common (Bytes)
open Mldsa (Gives read)

/-- The vector z holds the first 257 values of Z. -/
def Has (z : Vec I128) (Z : ℕ → ℤ) : Prop := z.val.length = 257 ∧ ∀ i < 257, (z.val[i]!).val = Z i
theorem sq257_entry (Z : ℕ → ℤ) {i : ℕ} (hi : i < 257) : Z i ^ 2 ≤ sq257 Z :=
  single_le_sum (f := fun i => Z i ^ 2) (fun _ _ => by positivity) (mem_range.2 hi)
theorem apply_dot_spec (z : Vec I128) (Z) (hz : Has z Z) (hZ : sq257 Z ≤ 2 ^ 169) (t : Usize) (v : Vec I64) (n : Usize)
    (hn : n.val = v.val.length) (hv : t.val + v.val.length = 257) (hq : sq (ints v.val) < 2 ^ 74) :
    rotation.Rotation.apply_loop1_loop0 ⟨0#usize, n⟩ z t v 0#i128 ⦃ r =>
      r.val = ∑ i ∈ range (ints v.val).length, (ints v.val)[i]! * Z (t.val + i) ⦄ := by
  have z0 := sq257_nonneg Z
  have bd (k : ℕ) (hk : k ≤ v.val.length) : |∑ i ∈ range k, (ints v.val)[i]! * Z (t.val + i)| ≤ 2 ^ 122 :=
    abs_of_sq (by norm_num) ((dot_le (ints v.val) t.val k Z (by simpa using hv) (by simpa using hk)).trans
      ((mul_le_mul hq.le hZ z0 (by norm_num)).trans (by norm_num)))
  unfold rotation.Rotation.apply_loop1_loop0
  refine index_loop _ (fun k s => s.val = ∑ i ∈ range k, (ints v.val)[i]! * Z (t.val + i)) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' s hi e hs
    have hi : i.val < v.val.length := hn ▸ hi
    have a := abs_le.1 (bd i.val hi.le)
    have b := abs_le.1 (bd (i.val + 1) hi)
    rw [sum_range_succ, ← hs, ints_at v hi] at b
    rw [← hs] at a
    have := hz.1
    simp only [rotation.Rotation.apply_loop1_loop0.body, e, bind_tc_ok, lift]
    step as ⟨x, ex⟩
    step as ⟨j, ej⟩
    step as ⟨y, ey⟩
    have p : (IScalar.cast .I128 x).val * y.val = (v.val[i.val]).val * Z (t.val + i.val) := by
      rw [wide, ex, ey, ← hz.2 _ (by omega), ← ej, getElem!_pos z.val _ (by omega)]
    step with times_spec _ y (by rw [p, abs_lt]; omega) as ⟨w, ew⟩
    step as ⟨s1, es⟩
    exact ⟨_, rfl, by rw [sum_range_succ, ← hs, ints_at v hi, es, ew, p]⟩
  · rintro it it' s e hs
    simp only [rotation.Rotation.apply_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, hn, ints_length]⟩
theorem apply_move_spec (z : Vec I128) (Z) (hz : Has z Z) (hZ : sq257 Z ≤ 2 ^ 169) (t : Usize) (v : Vec I64) (n : Usize) (a : I128)
    (hn : n.val = v.val.length) (hv : t.val + v.val.length = 257) (ha : ∀ i : ℕ, |a.val * (ints v.val)[i]!| ≤ 2 ^ 126) :
    rotation.Rotation.apply_loop1_loop1 ⟨0#usize, n⟩ z t v a ⦃ r =>
      Has r fun i => if t.val ≤ i then Z i - roundedUp (a.val * (ints v.val)[i - t.val]!) 40 else Z i ⦄ := by
  unfold rotation.Rotation.apply_loop1_loop1
  refine index_loop _ (fun k r => Has r fun i => if t.val ≤ i ∧ i < t.val + k then
    Z i - roundedUp (a.val * (ints v.val)[i - t.val]!) 40 else Z i) _ _ _ _ (by simp)
    ⟨hz.1, fun i hi => (hz.2 i hi).trans (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, hs⟩
    beta_reduce at hs
    have hi : i.val < v.val.length := hn ▸ hi
    have b := ha i.val
    have c := abs_le.1 (roundedUp_abs (s := 40) (b := 2 ^ 86) (by norm_num) (b.trans (by norm_num)))
    have zz := abs_le.1 (abs_of_sq (x := Z (t.val + i.val)) (b := 2 ^ 85) (by norm_num)
      ((sq257_entry Z (by omega)).trans (hZ.trans (by norm_num))))
    have old := hs (t.val + i.val) (by omega)
    rw [if_neg (by omega)] at old
    simp only [rotation.Rotation.apply_loop1_loop1.body, e, bind_tc_ok, lift]
    step as ⟨x, ex⟩
    have p : a.val * (IScalar.cast .I128 x).val = a.val * (ints v.val)[i.val]! := by rw [wide, ex, ints_at v hi]
    step with times_spec a _ (by rw [p]; omega) as ⟨w, ew⟩
    rw [p] at ew
    step as ⟨i4, e4⟩
    have e4' : i4.val = 2 ^ 39 := by rw [e4, shl128 (by norm_num)]; norm_num
    have := abs_le.1 b
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    have e6' : i6.val = roundedUp (a.val * (ints v.val)[i.val]!) 40 := by rw [e6, shr_eq, e5, e4', ew]; rfl
    step as ⟨j, ej⟩
    step as ⟨u, back, eu, eb⟩
    have eu' : u.val = Z (t.val + i.val) := by rw [eu, ← old, ← ej, getElem!_pos s.val _ (by omega)]
    step as ⟨y, ey⟩
    refine ⟨_, rfl, by simp [eb, l], fun k hk => ?_⟩
    rw [eb]
    beta_reduce
    by_cases c : k = j.val
    · subst c
      rw [if_pos (by omega), show j.val - t.val = i.val by omega, ← e6', ej, ← eu', ← ey, ← ej]
      simp_lists
    · have : (s.set j y).val[k]! = s.val[k]! := by simp_lists
      rw [this, hs k hk]
      exact if_congr (by omega) rfl rfl
  · rintro it it' s e ⟨l, hs⟩
    simp only [rotation.Rotation.apply_loop1_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun k hk => by rw [hs k hk]; exact if_congr (by omega) rfl rfl⟩
theorem applied_step (r y) {t : ℕ} (ht : t < 257) : applied r y t = reflect 40 r.vectors[t]! t (applied r y (t + 1)) := by
  rw [applied, show 257 - t = 257 - (t + 1) + 1 by omega, List.range'_succ]; rfl
theorem apply_code (r) (y : Slice I128) (h : ranges.rotation (rotOf r)) (hy : y.length = 257) (hn : sq (ints y.val) ≤ 2 ^ 168) :
    rotation.Rotation.apply r y ⦃ v => ints v.val = apply (rotOf r) (ints y.val) ⦄ := by
  have dim : rotation.DIM.val = 257 := by simp [rotation.DIM]
  have hy' : y.val.length = 257 := hy
  obtain ⟨h1, h2, h3, -, -, h6⟩ := id h
  have lv : r.vectors.val.length = 257 := by simpa [rotOf] using h1
  have ls : r.signs.val.length = 257 := by simpa [rotOf] using h3
  have lq : r.squares.val.length = 257 := by simpa [rotOf, lv] using congrArg List.length h2
  have first : rotation.Rotation.apply_loop0 ⟨0#usize, rotation.DIM⟩ r y (alloc.vec.Vec.with_capacity I128 rotation.DIM) ⦃ r' z =>
      r' = r ∧ Has z (applied (rotOf r) (ints y.val) 257) ⦄ := by
    unfold rotation.Rotation.apply_loop0
    refine index_loop _ (fun k z => z.val.length = k ∧ ∀ i < k, (z.val[i]!).val = (ints y.val)[i]! * -(rotOf r).signs[i]!)
      _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
    · rintro i it it' z hi e ⟨l, hz⟩
      rw [dim] at hi
      have sg := sign_of h hi
      have yy := abs_le.1 (abs_of_sq (x := (ints y.val)[i.val]!) (b := 2 ^ 84) (by norm_num) ((entry_le _ _).trans (hn.trans (by norm_num))))
      simp only [rotation.Rotation.apply_loop0.body, e, bind_tc_ok, lift]
      step as ⟨u, eu⟩
      have eu' : u.val = (ints y.val)[i.val]! := by rw [eu, getElem!_pos _ _ (by simpa [hy'] using hi)]; simp [ints]
      step as ⟨s, es⟩
      have es' : (IScalar.cast .I128 s).val = (rotOf r).signs[i.val]! := by
        have : s.val = (rotOf r).signs[i.val]! := by rw [es, getElem!_pos _ _ (h3 ▸ hi)]; simp [rotOf, ints]
        rw [IScalar.cast_val_eq, this]; exact bmod_small (k := 7) (by rcases sg with h | h <;> simp [h])
      step as ⟨m, em⟩
      step with times_spec u m (by rw [em, es', eu', abs_lt]; rcases sg with h | h <;> rw [h] <;> omega) as ⟨w, ew⟩
      step as ⟨z1, ez⟩
      refine ⟨_, rfl, by simp [ez, l], fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · rw [← hz k hk, ez]; simp_lists
      · rw [← eu', ← es', ← em, ← ew, ez]; simp_lists
    · rintro it it' z e ⟨l, hz⟩
      simp only [rotation.Rotation.apply_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, dim ▸ l, fun i hi => hz i (dim ▸ hi)⟩
  unfold rotation.Rotation.apply
  step with first as ⟨r', z, er, hz⟩
  subst er
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  unfold rotation.Rotation.apply_loop1
  refine down_loop _ (fun k z => Has z (applied (rotOf r') (ints y.val) k)) _ _ _ (dim ▸ hz) ?_ ?_
  · rintro t it it' z ht e hz
    rw [dim] at ht
    have hZ := applied_le _ _ h (by simpa using hy') hn (t.val + 1) ht
    obtain ⟨a1, a2, a3⟩ := h6 t.val ht
    rw [applied_step _ _ ht]
    simp only [rotation.Rotation.apply_loop1.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    have ev' : (rotOf r').vectors[t.val]! = ints v.val := by rw [ev, getElem!_pos _ _ (h1 ▸ ht)]; simp [rotOf]
    rw [ev'] at a1 a2 a3 ⊢
    have hv : t.val + v.val.length = 257 := by rw [ints_length] at a1; omega
    generalize applied (rotOf r') (ints y.val) (t.val + 1) = Z at hz hZ ⊢
    step with apply_dot_spec z Z hz hZ t v v.len (vec_len_val v) hv a3 as ⟨dot, ed⟩
    have z0 := sq257_nonneg Z
    have bd : |dot.val| ≤ 2 ^ 122 := ed ▸ abs_of_sq (by norm_num) ((dot_le (ints v.val) t.val _ Z (by simpa using hv) le_rfl).trans
      ((mul_le_mul a3.le hZ z0 (by norm_num)).trans (by norm_num)))
    obtain ⟨c1, c2⟩ := coefficient_le 40 (ints v.val) t.val Z (by simpa using hv)
    rw [← ed] at c1 c2
    have := abs_le.1 bd
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2' : i2.val = 2 ^ 40 := by rw [e2, shl128 (by norm_num)]; norm_num
    step as ⟨q, eq⟩
    have eq' : q.val = sq (ints v.val) := by
      have := congrArg (·[t.val]!) h2
      rw [getElem!_pos _ _ (by simpa [rotOf, lq] using ht), getElem!_pos _ _ (by simpa [h1] using ht), List.getElem_map,
        ← getElem!_pos (rotOf r').vectors _ (h1 ▸ ht), ev'] at this
      rw [← this, eq]; simp [rotOf, ints]
    have big : (4 : ℤ) * 4 ^ 40 * sq257 Z ≤ (2 ^ 126) ^ 2 := by omega
    step with mul_div_spec i1 i2 q (by rw [eq']; omega)
      (by rw [e1, e2', eq']; exact (abs_of_sq (by norm_num) (c1.trans big)).trans_lt (by norm_num)) as ⟨a, ea⟩
    rw [e1, e2', eq'] at ea
    step with apply_move_spec z Z hz hZ t v v.len a (vec_len_val v) hv (fun i => by rw [ea]; exact abs_of_sq (by norm_num) ((c2 i).trans big))
      as ⟨z1, hz1⟩
    refine ⟨_, rfl, ?_⟩
    rw [ea, ed] at hz1
    exact hz1
  · rintro it it' z e ⟨l, hz⟩
    simp only [rotation.Rotation.apply_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [apply, l]) fun i h1 h2 => ?_⟩
    have hi : i < 257 := by simpa [l] using h1
    have := hz i hi
    rw [getElem!_pos _ _ (l ▸ hi)] at this
    simp only [ints, apply, List.getElem_map, List.getElem_range]
    rw [this, applied, List.range_eq_range']; rfl
theorem apply_short (r y) (h : ranges.rotation r) (hy : y.length = 257) (hn : sq y ≤ 2 ^ 168) :
    (apply r y).length = 257 ∧ sq (apply r y) ≤ 2 ^ 169 := by
  have l : (apply r y).length = 257 := by simp [apply]
  refine ⟨l, le_trans (le_of_eq ?_) (applied_le r y h hy hn 0 (by omega))⟩
  rw [sq_eq_sum, l, sq257]
  refine sum_congr rfl fun i hi => ?_
  rw [getElem!_pos _ _ (l ▸ mem_range.1 hi)]
  simp only [apply, List.getElem_map, List.getElem_range]
  rw [applied, List.range_eq_range']

end Refine.Glaze.Rotation
