import Refine.GlazeJoined.Proof.Turn.Reflect
/-! # The columns before the last rounding -/
noncomputable section
namespace Refine.GlazeJoined.Turn
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze Glaze.Rotation

/-- What the vectors of Expand meet beyond the ranges. -/
def Lifted (x : List ℤ × ℤ) : Prop := (2 : ℤ) ^ 27 ≤ |x.1[0]!| ∧ x.2 = (if 0 ≤ x.1[0]! then 1 else -1) ∧ ∀ i : ℕ, |x.1[i + 1]!| ≤ 29 * 2 ^ 27
theorem reflection_lifted {m f i p} (h1 : 1 ≤ m) (h : reflection m f i = some p) : Lifted p.1 := by
  rw [reflection_eq] at h
  obtain ⟨⟨x, j⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨k, j', e'⟩ := retry_mem e
  obtain ⟨l, s⟩ := entries_le e'
  dsimp only at k l s
  have n : (2 : ℤ) ^ 27 ≤ Rotation.norm x := by
    have : 2 ^ 28 ≤ Nat.sqrt (4 * sq x).toNat := by rw [Nat.le_sqrt']; omega
    unfold Rotation.norm; omega
  have z : (lifted x)[0]! = x[0]! + sign x * Rotation.norm x := by rw [lifted, get_set _ _ _ _ (by omega), if_pos rfl]
  show Lifted (lifted x, sign x)
  unfold Lifted
  dsimp only
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [z, sign, le_abs]; split <;> omega
  · rw [z, sign]; split <;> split <;> omega
  · rw [lifted, get_set _ _ _ _ (by omega), if_neg (by omega)]
    by_cases c : i + 1 < x.length
    · rw [getElem!_pos x _ c]; exact s _ (List.getElem_mem c)
    · rw [getElem!_neg x _ c]; decide
theorem made_lifted {f n p} (hn : n ≤ 257) (h : Rotation.made f n = some p) : ∀ x ∈ p.1, Lifted x := by
  induction n generalizing p with
  | zero => cases h; nofun
  | succ n ih =>
    rw [Rotation.made, List.range'_concat, List.foldlM_append] at h
    obtain ⟨q, e, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [List.foldlM_cons, List.foldlM_nil, Nat.zero_add, Nat.one_mul, bind_pure] at h
    obtain ⟨x, e', rfl⟩ := Option.map_eq_some_iff.1 h
    intro y hy
    rcases List.mem_append.1 hy with c | c
    · exact ih (by omega) e y c
    · rw [List.mem_singleton.1 c]; exact reflection_lifted (by omega) e'
theorem expand_lifted {H s i k r} (h : expand H s i k = some r) (t : ℕ) (ht : t < 257) : Lifted (r.vectors[t]!, r.signs[t]!) := by
  rw [expand_eq] at h
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have l := (made_fine le_rfl e).1
  rw [getElem!_pos _ t (by simpa [l] using ht), getElem!_pos _ t (by simpa [l] using ht), List.getElem_map, List.getElem_map]
  exact made_lifted le_rfl e _ (List.getElem_mem _)

theorem round3 (g : I64) (h : |g.val| ≤ 2 ^ 40) {β : Type} (k : I64 → Result β) (post : β → Prop)
    (hk : ∀ v : I64, v.val = roundedUp g.val 3 → k v ⦃ post ⦄) :
    (do let i2 ← glaze_joined.rotation.DOWN - 1#u32
        let i3 ← 1#i64 <<< i2
        let i4 ← g + i3
        let i5 ← i4 >>> glaze_joined.rotation.DOWN
        k i5) ⦃ post ⦄ := by
  have := abs_le.1 h
  have d : glaze_joined.rotation.DOWN.val = 3 := by simp [glaze_joined.rotation.DOWN]
  step as ⟨n, hn⟩
  step as ⟨a, ha⟩
  rw [hn, d, shl64 (by norm_num)] at ha
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  exact hk c (by rw [hc, d, shr_eq, hb, ha]; rfl)

abbrev Short3 := I64 × alloc.vec.Vec I32 × I128
variable {r : Rot} (h : ranges.rotation r) (g : ∀ t < 257, Lifted (r.vectors[t]!, r.signs[t]!))
  (vs : Slice (alloc.vec.Vec I64)) (hv : vs.val.map (ints ·.val) = r.vectors)
include h g hv
theorem row_read (t : Usize) (ht : t.val < 257) : Slice.index_usize vs t ⦃ v => ints v.val = r.vectors[t.val]! ∧ v.val.length = 257 - t.val ⦄ := by
  have l : vs.val.length = 257 := by rw [← h.1, ← hv]; simp
  step as ⟨v, e⟩
  have : ints v.val = r.vectors[t.val]! := by rw [← hv, getElem!_pos _ _ (by simp; omega), List.getElem_map, e]
  exact ⟨this, by rw [← ints_length, this]; exact (h.2.2.2.2.2 _ ht).1⟩
theorem tail_spec (t n : Usize) (ht : t.val < 257) (hn : n.val = 257 - t.val) (w : alloc.vec.Vec I32) (hw : w.val = []) (q : I128)
    (hq : q.val = ((coarse r)[t.val]!)[0]! ^ 2) : glaze_joined.rotation.columns_loop0_loop0 ⟨1#usize, n⟩ vs t w q ⦃ w' q' =>
      w'.val.length + 1 = n.val ∧ q'.val = sq (coarse r)[t.val]! ∧
      ∀ i < w'.val.length, (w'.val[i]!).val = ((coarse r)[t.val]!)[i + 1]! ∧ |((coarse r)[t.val]!)[i + 1]!| ≤ 2 ^ 29 ⦄ := by
  obtain ⟨l1, l2⟩ := coarse_le r h t.val ht
  have cg (i : ℕ) : ((coarse r)[t.val]!)[i]! = roundedUp (r.vectors[t.val]!)[i]! 3 := by rw [coarse_get h ht, map_get]
  have bd (i : ℕ) : |((coarse r)[t.val]!)[i + 1]!| ≤ 2 ^ 29 := by
    rw [cg]; exact roundedUp_abs (by norm_num) (((g _ ht).2.2 i).trans (by norm_num))
  generalize (coarse r)[t.val]! = z at *
  unfold glaze_joined.rotation.columns_loop0_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec I32 × I128) => s.1.val.length + 1 = k ∧ s.2.val = ∑ i ∈ range k, z[i]! ^ 2 ∧
    ∀ i < s.1.val.length, (s.1.val[i]!).val = z[i + 1]!) _ _ _ _ (by simp; omega) ⟨by simp [hw], by simpa using hq, by simp [hw]⟩ ?_ ?_
  · rintro i it it' ⟨w, q⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [glaze_joined.rotation.columns_loop0_loop0.body, e, bind_tc_ok, lift]
    step with row_read h g vs hv t ht as ⟨v, v1, v2⟩
    step as ⟨x, ex⟩
    have ex' : x.val = (r.vectors[t.val]!)[i.val]! := by rw [← v1, ints_at v (by omega), ex]
    have b := (g _ ht).2.2 (i.val - 1)
    have b' := bd (i.val - 1)
    rw [show i.val - 1 + 1 = i.val by omega] at b b'
    refine round3 x (ex' ▸ b.trans (by norm_num)) _ _ fun y ey => ?_
    rw [ex', ← cg] at ey
    have ey' : (IScalar.cast .I32 y).val = z[i.val]! := by rw [down32 _ (ey ▸ b'.trans_lt (by norm_num)), ey]
    generalize IScalar.cast .I32 y = y' at ey' ⊢
    step as ⟨w1, e1⟩
    have lw : w1.val.length = i.val := by rw [e1]; simp; omega
    have at1 : w1.val[i.val - 1]! = y' := by rw [e1, ← h1]; simp
    step as ⟨j, ej⟩
    step with vec_get w1 j (by omega) as ⟨a, ea⟩
    step as ⟨j', ej'⟩
    step with vec_get w1 j' (by omega) as ⟨a', ea'⟩
    rw [ej, at1] at ea
    rw [ej', at1] at ea'
    subst ea ea'
    have wy : (IScalar.cast .I128 a').val = z[i.val]! := by
      rw [IScalar.cast_val_eq, ← ey']; exact Int.bmod_eq_of_le (by simp; scalar_tac) (by simp; scalar_tac)
    have p := part_le z (i.val + 1) (by omega)
    have p0 := part_le z i.val (by omega)
    rw [sum_range_succ] at p ⊢
    have p1 : (IScalar.cast .I128 a').val * (IScalar.cast .I128 a').val = z[i.val]! ^ 2 := by rw [wy, pow_two]
    step as ⟨m, em⟩
    step as ⟨q1, eq1⟩
    refine ⟨_, rfl, by dsimp only; omega, by rw [eq1, em, p1, h2], fun k hk => ?_⟩
    by_cases d : k = i.val - 1
    · rw [d, at1, ey', show i.val - 1 + 1 = i.val by omega]
    · rw [← h3 k (by dsimp only at hk; omega), e1]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show k < w.val.length by dsimp only at hk; omega)]
  · rintro it it' ⟨w, q⟩ e ⟨h1, h2, h3⟩
    simp only [glaze_joined.rotation.columns_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, by rw [sq_eq_sum, l1, ← hn]; exact h2, fun i hi => ⟨h3 i hi, bd i⟩⟩

theorem start_spec (cols : alloc.vec.Vec Col) (hc : Cols cols fun _ _ => 0) (s : alloc.vec.Vec Short3) (hs : s.val = []) :
    glaze_joined.rotation.columns_loop0 ⟨0#usize, glaze.rotation.DIM⟩ vs cols s ⦃ c s' => Cols c (fun j => columnAt r j 257) ∧
      s'.val.length = 257 ∧ ∀ t < 257, Coarse s'.val[t]! (coarse r)[t]! ⦄ := by
  have dim := dim_val
  have inner : glaze_joined.rotation.INNER.val = 40 := by simp [glaze_joined.rotation.INNER]
  have st (j : ℕ) (hj : j < 257) : columnAt r j 257 = fun i => if i = j then -r.signs[j]! * 2 ^ 40 else 0 := by
    rw [columnAt, show j + 1 - 257 = 0 by omega]; rfl
  unfold glaze_joined.rotation.columns_loop0
  refine index_loop _ (fun k (q : alloc.vec.Vec Col × alloc.vec.Vec Short3) => Cols q.1 (fun j => if j < k then columnAt r j 257 else fun _ => 0) ∧
    q.2.val.length = k ∧ ∀ t < k, Coarse q.2.val[t]! (coarse r)[t]!) _ _ _ _ (by simp) ⟨by simpa using hc, by simp [hs], nofun⟩ ?_ ?_
  · rintro t it it' ⟨c, s⟩ ht e ⟨⟨c1, c2⟩, h2, h3⟩
    dsimp only at c1 c2 h2 h3
    rw [dim] at ht
    obtain ⟨g1, g2, -⟩ := g _ ht
    dsimp only at g1 g2
    obtain ⟨l1, l2⟩ := coarse_le r h t.val ht
    have e0 := abs_of_sq (b := 2 ^ 37) (by norm_num) ((entry_le r.vectors[t.val]! 0).trans ((h.2.2.2.2.2 _ ht).2.2.le.trans (by norm_num)))
    have f0 := (entry_le (coarse r)[t.val]! 0).trans l2
    simp only [glaze_joined.rotation.columns_loop0.body, e, bind_tc_ok, lift]
    step with row_read h g vs hv t ht as ⟨v, v1, v2⟩
    step as ⟨x, ex⟩
    have ex' : x.val = (r.vectors[t.val]!)[0]! := by rw [← v1, ints_at v (by omega), ex]
    refine spec_bind (Pₘ := fun y : I64 => y.val = -r.signs[t.val]! * 2 ^ 40) ?_ fun y ey => ?_
    · rw [g2, ← ex']
      split
      · step as ⟨y, ey⟩
        rw [if_pos (by scalar_tac), ey, inner]; exact shl64 (by norm_num)
      · step as ⟨y, ey⟩
        rw [if_neg (by scalar_tac), ey, inner]; exact shl64 (by norm_num)
    step as ⟨a, back, ea, eb⟩
    step as ⟨a1, ea1⟩
    step with row_read h g vs hv t ht as ⟨v', v1', v2'⟩
    step as ⟨x', fx⟩
    have fx' : x'.val = (r.vectors[t.val]!)[0]! := by rw [← v1', ints_at v' (by omega), fx]
    refine round3 x' (fx' ▸ e0.trans (by norm_num)) _ _ fun first ef => ?_
    have ef' : first.val = ((coarse r)[t.val]!)[0]! := by rw [coarse_get h ht, map_get, ef, fx']
    have p1 : (IScalar.cast .I128 first).val * (IScalar.cast .I128 first).val = ((coarse r)[t.val]!)[0]! ^ 2 := by rw [wide, ef', pow_two]
    have := sq_nonneg ((coarse r)[t.val]!)[0]!
    step as ⟨q, eq⟩
    step as ⟨n, en⟩
    step with tail_spec h g vs hv t n ht (by omega) (alloc.vec.Vec.with_capacity I32 glaze.rotation.DIM) rfl q (eq.trans p1) as ⟨w, q', w1, w2, w3⟩
    step as ⟨s', es⟩
    refine ⟨_, rfl, ⟨by rw [eb]; simpa using c1, fun j hj i hi => ?_⟩, by rw [es]; simp [h2], fun u hu => ?_⟩
    · dsimp only
      rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
      split
      · subst j
        rw [if_pos (by omega), st _ ht, ea1, Array.set_val_eq, ent, get_set _ _ _ _ (by simp; omega)]
        beta_reduce
        split
        · exact ey
        · rw [ea, ← getElem!_pos c.val t.val (by omega)]; exact (c2 _ ht i hi).trans (congrFun (if_neg (lt_irrefl _)) i)
      · exact (c2 j hj i hi).trans (congrFun (if_congr (by omega) rfl rfl) i)
    · dsimp only
      by_cases d : u = t.val
      · rw [show s'.val[u]! = (first, w, q') by rw [es, d, ← h2]; simp, d]
        refine ⟨by dsimp only; omega, ⟨ef', ?_⟩, ⟨w2, l2⟩, w3⟩
        rw [← ef', ef, fx', roundedUp, le_abs]
        rw [le_abs] at g1; omega
      · rw [show s'.val[u]! = s.val[u]! by rw [es]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show u < s.val.length by omega)]]
        exact h3 u (by omega)
  · rintro it it' ⟨c, s⟩ e ⟨⟨c1, c2⟩, h2, h3⟩
    simp only [glaze_joined.rotation.columns_loop0.body, e, bind_tc_ok]
    rw [dim] at c2 h2 h3
    exact (spec_ok _).2 ⟨_, rfl, ⟨c1, fun j hj i hi => (c2 j hj i hi).trans (congrFun (if_pos hj) i)⟩, h2, h3⟩

end Refine.GlazeJoined.Turn
