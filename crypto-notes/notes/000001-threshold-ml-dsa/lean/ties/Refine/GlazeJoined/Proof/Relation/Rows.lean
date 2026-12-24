import Refine.GlazeJoined.Proof.Relation.Matrix
/-! # The rows of the matrix, and sums of squares -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument
attribute [local irreducible] Glaze.Runs

theorem fold_kept {f a} (n j : ℕ) (h : ∀ i < n, number (read f (a + 4 * i) 4) / 2 < 2147483548) :
    (List.range n).foldlM (fun (t : List ℤ × ℕ) i => (redraw f a i t.2).map fun q => (t.1 ++ [valueOf q.1], q.2)) ([], j) =
      some ((List.range n).map fun i => valueOf (number (read f (a + 4 * i) 4)), j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append, ih fun i hi => h i (by omega)]
    simp [redraw, fits, h n (by omega)]
theorem matrix_row_runs {f a} (s : mldsa.keccak.Stream) (hs : Gives s f a) (out : Slice I16) (ho : out.length = 257) :
    Runs (short.matrix_row s out) (matrixRow f a) fun r y => ints r.2.val = y.1 ∧ r.2.length = 257 ∧ Gives r.1 f y.2 := by
  unfold short.matrix_row
  have d := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have tail (w : Row) (t : mldsa.keccak.Stream) : (do
      let s5 ← lift (Array.to_slice short.SIZES)
      let i1 ← s5.len - 1#usize
      let size ← short.matrix_row_loop2 ⟨0#usize, i1⟩ w (Array.repeat 257#usize 0#u32)
      let o ← short.matrix_row_loop3 ⟨0#usize, short.DIM⟩ out w size
      ok (t, o)) ⦃ r => r.1 = t ∧ ints r.2.val = (List.range 257).map (fun i => valueOf w.val[i]!.val) ∧ r.2.length = 257 ⦄ := by
    step as ⟨s5, e5⟩
    have : s5.len.val = 191 := by rw [e5]; simp
    step as ⟨n, hn⟩
    step with count_spec w n (by omega) as ⟨size, hz⟩
    step with sign_spec w size hz out ho as ⟨o, h⟩
    exact ⟨h, by simpa using congrArg List.length h⟩
  have l0 (z : Row) : z.to_slice.length = 257 := by simp
  simp only [lift, Array.to_slice_mut, bind_tc_ok] at tail ⊢
  refine Glaze.Runs.step (spec_mono (words_spec s hs _ (l0 _).le) ?_)
  rintro ⟨s2, s3⟩ ⟨l, v, g⟩
  simp only [l0] at l v g
  simp only [uncurry_apply_pair]
  generalize hw : (Array.repeat 257#usize 0#u32).from_slice s3 = w
  have v : ∀ i < 257, w.val[i]!.val = number (read f (a + 4 * i) 4) := fun i hi => by rw [← hw, Array.from_slice_val _ _ l]; exact v i hi
  have any : short.matrix_row_loop0 ⟨0#usize, short.DIM⟩ w false ⦃ b => b = false → ∀ i < 257, w.val[i]!.val / 2 < 2147483548 ⦄ := by
    unfold short.matrix_row_loop0
    refine index_loop _ (fun k b => b = false → ∀ i < k, w.val[i]!.val / 2 < 2147483548) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' b hi e q
      simp only [short.matrix_row_loop0.body, e, bind_tc_ok]
      step with at_row w i (d ▸ hi) as ⟨x, hx⟩
      step with past_spec x as ⟨p, hp⟩
      refine ⟨_, rfl, fun z k hk => ?_⟩
      rw [Bool.or_eq_false_iff] at z
      by_cases c : k = i.val
      · rw [c, ← hx]; by_contra n; rw [hp.2 (not_lt.1 n)] at z; exact absurd z.2 (by simp)
      · exact q z.1 k (by omega)
    · intro it it' b e q
      simp only [short.matrix_row_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨b, rfl, by rwa [d] at q⟩
  refine Glaze.Runs.step (spec_mono any fun b hb => ?_)
  simp only [ct.open, bind_tc_ok]
  rw [matrixRow_eq]
  split
  · have := Glaze.Runs.index_loop (fun (x : Span × mldsa.keccak.Stream × Row) => short.matrix_row_loop1.body x.1 x.2.1 x.2.2)
      (fun (t : List ℤ × ℕ) i => (redraw f a i t.2).map fun q => (t.1 ++ [valueOf q.1], q.2))
      (fun k x t => Gives x.1 f t.2 ∧ t.1 = (List.range k).map (fun i => valueOf x.2.val[i]!.val) ∧ ∀ i, k ≤ i → x.2.val[i]! = w.val[i]!)
      (fun x t => Gives x.1 f t.2 ∧ t.1 = (List.range 257).map fun i => valueOf x.2.val[i]!.val) 0#usize short.DIM (s2, w) ([], a + 1028) (by simp)
      ⟨g, rfl, fun _ _ => rfl⟩ ?_ ?_
    · rw [d, show (0#usize).val = 0 from rfl, Nat.sub_zero, ← List.range_eq_range'] at this
      rw [← Option.map_id' (x := List.foldlM _ _ _)]
      refine Glaze.Runs.map this ?_
      rintro ⟨t, w2⟩ y - ⟨h1, h2⟩
      refine spec_mono (tail w2 t) fun r ⟨a, b, c⟩ => ⟨b.trans h2.symm, c, a ▸ h1⟩
    · rintro i it it' ⟨t, x⟩ ⟨y, j⟩ - hi e ⟨h1, h2, h3⟩
      rw [d] at hi
      simp only [short.matrix_row_loop1.body, e, bind_tc_ok]
      refine Glaze.Runs.map (redraw_runs a t h1 x i hi (by rw [h3 _ le_rfl, v _ hi])) ?_
      rintro ⟨t', x'⟩ q - ⟨a1, a2, a3⟩
      refine (spec_ok _).2 ⟨_, rfl, a1, ?_, fun k hk => (a3 k (by omega)).trans (h3 k (by omega))⟩
      dsimp only at h2 a2 a3 ⊢
      rw [List.range_succ, List.map_append, h2, ← a2]
      exact congrArg (· ++ _) (List.map_congr_left fun k m => by rw [a3 k (by have := List.mem_range.1 m; omega)])
    · rintro it it' ⟨t, x⟩ y e ⟨h1, h2, -⟩
      simp only [short.matrix_row_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, by rwa [d] at h2⟩
  · rename_i nb
    rw [fold_kept 257 _ fun i hi => v i hi ▸ hb (by simpa using nb) i hi]
    refine Glaze.Runs.some (spec_mono (tail w s2) fun r ⟨e, b, c⟩ => ⟨?_, c, e ▸ g⟩)
    dsimp only
    rw [b]
    exact List.map_congr_left fun i m => by rw [v i (List.mem_range.1 m)]
theorem setSlice_at {α : Type} (p r y : List α) (h : y.length ≤ r.length) : (p ++ r).setSlice! p.length y = p ++ (y ++ r.drop y.length) := by
  simp [List.setSlice!, List.take_append, List.drop_append, Nat.min_eq_left h]
theorem runs_map {α β γ : Type} {x : Result α} {s : Option β} {g : β → γ} {R : α → γ → Prop} (h : Runs x s fun a y => R a (g y)) : Runs x (s.map g) R := by
  unfold Glaze.Runs at *
  cases s <;> exact h
theorem matrix_runs' {l L} (h : LayoutIs l L) {T} (s : mldsa.keccak.Stream) (hs : Gives s (challenges cshake "glaze-joined/proof" T "matrix") 0) :
    Runs (short.matrix l.test s) (testMatrix cshake L T) fun r y => ints r.1.val = y := by
  unfold short.matrix short.matrix_loop testMatrix many
  have d := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rows := h.test.1
  have rb : l.test.rows.val ≤ 82 := by have := (rows_of h).1; omega
  have big := @usize_big
  refine Glaze.Runs.step ?_
  step as ⟨n, hn⟩
  refine Glaze.Runs.step ?_
  step as ⟨g, hg, lg⟩
  rw [← rows]
  refine runs_map (Glaze.Runs.draws_loop _ _ (fun xs j (x : mldsa.keccak.Stream × alloc.vec.Vec I16) => Gives x.1 _ j ∧
    x.2.val.length = 257 * l.test.rows.val ∧ ints (x.2.val.take (257 * xs.length)) = xs.flatten) (fun (r : alloc.vec.Vec I16 × mldsa.keccak.Stream) y => ints r.1.val = y.1.flatten)
    l.test.rows (s, g) 0 ⟨hs, by rw [show g.val.length = n.val from lg, hn, d, mul_comm], rfl⟩ ?_ ?_)
  · rintro k it it' ⟨t, v⟩ xs j hk e lx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [short.matrix_loop.body, e, bind_tc_ok]
    refine Glaze.Runs.step ?_
    step as ⟨i, hi⟩
    refine Glaze.Runs.step ?_
    step as ⟨i1, hi1⟩
    refine Glaze.Runs.step ?_
    step as ⟨i2, hi2⟩
    rw [d] at hi hi2
    obtain ⟨⟨u, back⟩, e1, -, u2, u3⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i, i2⟩ v.slice
      (show i.val ≤ i2.val by omega) (show i2.val ≤ v.val.length by omega))
    have e2 : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice I16) v ⟨i, i2⟩ = ok (u, fun t => ⟨back t⟩) := by
      simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeUsizeSlice, e1, bind_tc_ok, pure]
    dsimp only at u2 u3
    rw [e2, bind_tc_ok, ← Option.map_id' (x := matrixRow _ j)]
    refine Glaze.Runs.map (matrix_row_runs t h1 u (by omega)) ?_
    rintro ⟨t', y⟩ q - ⟨a1, a2, a3⟩
    have ly : y.val.length = 257 := a2
    have bv : (back y).val = v.val.take (257 * k.val) ++ (y.val ++ v.val.drop (257 * k.val + 257)) := by
      have lt : (v.val.take (257 * k.val)).length = i.val := by rw [List.length_take]; omega
      rw [u3, Slice.setSlice!_val, show v.slice.val = v.val.take (257 * k.val) ++ v.val.drop (257 * k.val) from (List.take_append_drop ..).symm, ← lt,
        setSlice_at _ _ _ (by rw [List.length_drop]; omega), List.drop_drop, ly]
    refine (spec_ok _).2 ⟨_, rfl, a3, ?_, ?_⟩
    · show (back y).val.length = _
      rw [bv]; simp; omega
    · show ints ((back y).val.take _) = _
      rw [bv, ← List.append_assoc, List.take_left' (by simp; omega), List.flatten_append, ← h3, ← a1, lx]
      simp [ints]
  · rintro it it' ⟨t, v⟩ xs j e lx ⟨h1, h2, h3⟩
    simp only [short.matrix_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← h3, List.take_of_length_le (by dsimp only at h2 ⊢; omega)]⟩
theorem valueOf_le (w : ℕ) : |valueOf w| ≤ 190 := by
  have : (sizes.take 190).countP (· ≤ w / 2) ≤ 190 := List.countP_le_length.trans (by simp)
  unfold valueOf
  split <;> rw [abs_le] <;> omega
theorem matrixRow_good {f a y} (h : matrixRow f a = some y) : y.1.length = 257 ∧ ∀ x ∈ y.1, |x| ≤ 190 := by
  rw [matrixRow_eq] at h
  generalize 257 = n at h ⊢
  induction n generalizing y with
  | zero => cases h; simp
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append] at h
    obtain ⟨t, e1, e2⟩ := Option.bind_eq_some_iff.1 h
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at e2
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 e2
    refine ⟨by simp [(ih e1).1], fun x m => ?_⟩
    rcases List.mem_append.1 m with m | m
    exacts [(ih e1).2 x m, List.mem_singleton.1 m ▸ valueOf_le _]
theorem testMatrix_good' {H L T G} (h : testMatrix H L T = some G) : G.length = L.rows * 257 ∧ ∀ x ∈ G, |x| ≤ 190 := by
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have a := draws_all (Q := fun r : List ℤ => r.length = 257 ∧ ∀ x ∈ r, |x| ≤ 190) (fun _ _ e => matrixRow_good e) e
  refine ⟨?_, fun x m => ?_⟩
  · rw [List.length_flatten, List.map_congr_left fun r m => (a r m).1, List.map_const', List.sum_replicate, Glaze.draws_length e, smul_eq_mul]
  · obtain ⟨r, m1, m2⟩ := List.mem_flatten.1 m
    exact (a r m1).2 x m2

theorem squares_spec' (x : Slice I64) (h : Glaze.sq (ints x.val) < 2 ^ 63) : short.squares x ⦃ r => r.val = Glaze.sq (ints x.val) ⦄ := by
  unfold short.squares short.squares_loop
  have push : ∀ k (hk : k < x.val.length), Glaze.sq ((ints x.val).take (k + 1)) = Glaze.sq ((ints x.val).take k) + x.val[k].val ^ 2 := fun k hk => by
    rw [List.take_succ_eq_append_getElem (by simpa using hk)]; simp [Glaze.sq, ints]
  have pos : ∀ l, 0 ≤ Glaze.sq l := fun l => List.sum_nonneg fun y m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; positivity
  have le : ∀ k, Glaze.sq ((ints x.val).take k) ≤ Glaze.sq (ints x.val) := fun k => by
    conv_rhs => rw [← List.take_append_drop k (ints x.val)]
    have := pos ((ints x.val).drop k)
    simp only [Glaze.sq, List.map_append, List.sum_append] at this ⊢
    omega
  refine index_loop _ (fun k (r : I64) => r.val = Glaze.sq ((ints x.val).take k)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e q
    have hi : i.val < x.val.length := by simpa using hi
    simp only [short.squares_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have p := push _ hi; have p1 := pos ((ints x.val).take i.val); have p2 := le (i.val + 1); have p3 := sq_nonneg x.val[i.val].val
    have m : (core.num.I64.wrapping_mul a b).val = x.val[i.val].val ^ 2 := by
      rw [core.num.I64.wrapping_mul_val_eq, ha, hb, ← pow_two]
      show Int.bmod _ (2 ^ 64) = _
      rw [Int.bmod_eq_of_le] <;> omega
    exact ⟨_, rfl, by rw [wrap_add _ _ (by rw [m, q, abs_lt]; omega), m, q, p]⟩
  · intro it it' r e q
    simp only [short.squares_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, by rwa [List.take_of_length_le (by simp)] at q⟩

end Refine.GlazeJoined.Rel
