import Refine.GlazeSamples.Statement.Score
import Refine.GlazeJoined.Proof.Relation.Rows
/-! # The words of a row of G -/
noncomputable section
namespace Refine.GlazeSamples.Score.Sig
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (Flow Runs rounded roundedUp)
open Glaze.Argument (many)
open GlazeJoined (sizes)
open GlazeJoined.Rel (fits valueOf redraw read_part fold_kept valueOf_le runs_map)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

theorem past_spec (w : U32) : relation.signed.past w ⦃ b => b = true ↔ 2147483548 ≤ w.val / 2 ⦄ := by
  unfold relation.signed.past
  step as ⟨i, hi⟩
  step as ⟨s, hs⟩
  have : s.len.val = 191 := by rw [hs]; simp
  step as ⟨k, hk⟩
  step as ⟨x, hx⟩
  have e : ∀ k (h : k < glaze_joined.short.SIZES.val.length), k = 190 → glaze_joined.short.SIZES.val[k].val = 2147483548 := by
    rintro _ h rfl
    rw [← getElem!_pos glaze_joined.short.SIZES.val 190 h]; unfold glaze_joined.short.SIZES; decide +kernel
  rw [decide_eq_true_eq, ge_iff_le, UScalar.le_equiv, hx, e _ _ (by omega), hi, Nat.shiftRight_eq_div_pow]
theorem words_spec {f j} (s : mldsa.keccak.Stream) (hs : Gives s f j) (out : Slice U32) (ho : out.length ≤ 391) : relation.signed.words s out ⦃ s' o =>
    o.length = out.length ∧ (∀ i < out.length, o.val[i]!.val = number (read f (j + 4 * i) 4)) ∧ Gives s' f (j + 4 * out.length) ⦄ := by
  unfold relation.signed.words relation.signed.words_loop
  have ho' : out.val.length ≤ 391 := ho
  have big := @usize_big
  step as ⟨n, hn⟩
  step as ⟨b, hb, lb⟩
  simp only [lift, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, bind_tc_ok]
  step with Mldsa.squeeze_spec s b.slice hs as ⟨t, y, e2, e1, e3⟩
  have lb : b.slice.val.length = 4 * out.val.length := hn ▸ lb
  rw [lb] at e1 e2 e3
  refine spec_bind (index_loop _ (fun k (o : Slice U32) => o.val.length = out.val.length ∧ ∀ i < k, o.val[i]!.val = number (read f (j + 4 * i) 4))
    (fun o => o.val.length = out.val.length ∧ ∀ i < out.val.length, o.val[i]!.val = number (read f (j + 4 * i) 4)) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < out.val.length := by simpa using hi
    have ly : (alloc.vec.Vec.val ⟨y⟩).length = 4 * out.val.length := e2
    simp only [relation.signed.words_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i1, a1⟩
    step as ⟨x0, b0⟩
    step as ⟨i3, a3⟩
    step as ⟨i4, a4⟩
    step as ⟨x1, b1⟩
    step as ⟨i6, a6⟩
    step as ⟨i7, a7⟩
    step as ⟨x2, b2⟩
    step as ⟨i9, a9⟩
    step as ⟨i10, a10⟩
    step as ⟨x3, b3⟩
    step as ⟨w, hw⟩
    step as ⟨o', ho'⟩
    have v : w.val = number (read f (j + 4 * i.val) 4) := by
      rw [← read_part f j (4 * out.val.length) (4 * i.val) 4 (by omega), ← e1]
      show w.bv.toNat = _
      rw [hw, BitVec.toNat_cast, fromLE_toNat]
      congr 1
      refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
      have : k < 4 := by simpa using h1
      simp only [bytes, List.getElem_map, List.getElem_take, List.getElem_drop, b0, b1, b2, b3, a1, a4, a3, a7, a6, a10, a9]
      interval_cases k <;> rfl
    refine ⟨o', rfl, by simp [ho', h1], fun k hk => ?_⟩
    rw [ho', Slice.set_val_eq, List.getElem!_eq_getElem?_getD]
    by_cases c : k = i.val
    · rw [c, List.getElem?_set_self (by omega), Option.getD_some, v]
    · rw [List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, h2 k (by omega)]
  · rintro it it' o e h
    simp only [relation.signed.words_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨o, rfl, by simpa using h⟩
  rintro o ⟨h1, h2⟩
  exact (spec_ok _).2 ⟨h1, h2, e3⟩

abbrev Row := Std.Array U32 391#usize
theorem at_row (w : Row) (i : Usize) (h : i.val < 391) : Array.index_usize w i ⦃ x => x = w.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos w.val _ (by simpa using h)]
/-- A word past the table is drawn again. -/
theorem again_spec {f j} (s : mldsa.keccak.Stream) (hs : Gives s f j) (w : Row) (i : Usize) (hi : i.val < 391) (h : 2147483548 ≤ w.val[i.val]!.val / 2) :
    relation.signed.row_loop1_loop0.body i s w ⦃ r => ∃ s' w', r = cont (s', w') ∧ Gives s' f (j + 4) ∧ w'.val[i.val]!.val = number (read f j 4) ∧
      ∀ k, k ≠ i.val → w'.val[k]! = w.val[k]! ⦄ := by
  unfold relation.signed.row_loop1_loop0.body
  step with at_row w i hi as ⟨x, hx⟩
  step with past_spec x as ⟨b, hb⟩
  step as ⟨b1, h1⟩
  rw [if_pos (by rw [h1, hb, hx]; exact h)]
  step as ⟨i2, h2⟩
  step as ⟨u, back, u1, u2, u3⟩
  have lu : u.length = 1 := by scalar_tac
  step with words_spec s hs u (by omega) as ⟨s', y, l, v, g⟩
  rw [lu] at l v g
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 (show y.val.length = 1 from l)
  have lw : w.val.length = 391 := by simp
  refine ⟨s', _, rfl, g, ?_, fun k hk => ?_⟩
  · rw [u3, List.getElem!_setSlice!_middle _ _ _ _ (by rw [hz]; simp; omega), Nat.sub_self]
    simpa using v 0 (by omega)
  · rw [u3, List.getElem!_setSlice!_same _ _ _ _ (by rw [hz]; simp; omega)]
theorem kept_spec (s : mldsa.keccak.Stream) (w : Row) (i : Usize) (hi : i.val < 391) (h : w.val[i.val]!.val / 2 < 2147483548) :
    relation.signed.row_loop1_loop0.body i s w = ok (done (s, w)) := by
  have : relation.signed.row_loop1_loop0.body i s w ⦃ r => r = done (s, w) ⦄ := by
    unfold relation.signed.row_loop1_loop0.body
    step with at_row w i hi as ⟨x, hx⟩
    step with past_spec x as ⟨b, hb⟩
    step as ⟨b1, h1⟩
    rw [if_neg (by rw [h1, hb, hx]; omega)]
    simp
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this
  exact e
theorem redraw_runs {f j} (a : ℕ) (s : mldsa.keccak.Stream) (hs : Gives s f j) (w : Row) (i : Usize) (hi : i.val < 391)
    (h : w.val[i.val]!.val = number (read f (a + 4 * i.val) 4)) : Runs (relation.signed.row_loop1_loop0 s w i) (redraw f a i.val j) fun r q =>
      Gives r.1 f q.2 ∧ r.2.val[i.val]!.val = q.1 ∧ ∀ k, k ≠ i.val → r.2.val[k]! = w.val[k]! := by
  unfold relation.signed.row_loop1_loop0 redraw fits
  split
  · rw [Glaze.loop_turn]
    simp only [kept_spec s w i hi (by omega), bind_tc_ok, Option.elim]
    exact Glaze.Runs.ok ⟨hs, h, fun _ _ => rfl⟩
  let P (x : mldsa.keccak.Stream × Row) (j : ℕ) : Prop := Gives x.1 f j ∧ 2147483548 ≤ x.2.val[i.val]!.val / 2 ∧ ∀ k, k ≠ i.val → x.2.val[k]! = w.val[k]!
  simp only [Option.elim]
  unfold Glaze.firstKept
  split
  · rename_i ex
    have : ∀ n t (x : mldsa.keccak.Stream × Row), t + n = Nat.find ex → P x (j + 4 * t) →
        loop (fun (x : mldsa.keccak.Stream × Row) => relation.signed.row_loop1_loop0.body i x.1 x.2) x ⦃ r => Gives r.1 f (j + 4 * (Nat.find ex + 1)) ∧
          r.2.val[i.val]!.val = number (read f (j + 4 * Nat.find ex) 4) ∧ ∀ k, k ≠ i.val → r.2.val[k]! = w.val[k]! ⦄ := by
      intro n
      induction n with
      | zero =>
        rintro t ⟨s, x⟩ e ⟨p1, p2, p3⟩
        obtain ⟨_, q, s', w', rfl, g, v, o⟩ := spec_imp_exists (again_spec s p1 x i hi p2)
        have k := Nat.find_spec ex
        rw [← e, Nat.add_zero] at k ⊢
        rw [Glaze.loop_turn, q, bind_tc_ok]
        dsimp only
        rw [Glaze.loop_turn, kept_spec s' w' i hi (by rw [v]; by_contra c; simp [c] at k), bind_tc_ok]
        exact (spec_ok _).2 ⟨by rwa [Nat.mul_add, ← Nat.add_assoc], v, fun k c => (o k c).trans (p3 k c)⟩
      | succ n ih =>
        rintro t ⟨s, x⟩ e ⟨p1, p2, p3⟩
        obtain ⟨_, q, s', w', rfl, g, v, o⟩ := spec_imp_exists (again_spec s p1 x i hi p2)
        have k := Nat.find_min ex (show t < Nat.find ex by omega)
        rw [Glaze.loop_turn, q, bind_tc_ok]
        exact ih (t + 1) (s', w') (by omega) ⟨by rwa [Nat.mul_add, ← Nat.add_assoc], by rw [v]; by_contra c; simp [show _ < 2147483548 from not_le.1 c] at k,
          fun k c => (o k c).trans (p3 k c)⟩
    refine Glaze.Runs.some (spec_mono (this _ 0 (s, w) (Nat.zero_add _) ⟨hs, by dsimp only; omega, fun _ _ => rfl⟩) fun r ⟨a, b, c⟩ => ⟨a, ?_, c⟩)
    have k := Nat.find_spec ex
    rw [b]; dsimp only at k; split at k
    · rename_i q; simp [q]
    · simp at k
  · rename_i ex
    unfold Glaze.Runs
    refine Glaze.loop_div _ (fun x => ∃ t, P x (j + 4 * t)) ?_ (s, w) ⟨0, hs, by dsimp only; omega, fun _ _ => rfl⟩
    rintro ⟨s, x⟩ ⟨t, p1, p2, p3⟩
    refine spec_mono (again_spec s p1 x i hi p2) ?_
    rintro _ ⟨s', w', rfl, g, v, o⟩
    refine ⟨_, rfl, t + 1, by rwa [Nat.mul_add, ← Nat.add_assoc], ?_, fun k c => (o k c).trans (p3 k c)⟩
    rw [v]; by_contra c
    exact ex ⟨t, by simp [show _ < 2147483548 from not_le.1 c]⟩

theorem tested : relation.values.TESTED = ok 391#usize := by
  have : relation.values.TESTED ⦃ r => r = 391#usize ⦄ := by
    unfold relation.values.TESTED
    have : relation.values.DIM.val = 257 := by simp [relation.values.DIM]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    scalar_tac
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this
  exact e
theorem rows_val : relation.values.ROWS.val = 59 := by simp [relation.values.ROWS]
theorem matrixRow_eq (f : Flow) (a : ℕ) : matrixRow f a =
    (List.range 391).foldlM (fun t i => (redraw f a i t.2).map fun q => (t.1 ++ [valueOf q.1], q.2)) ([], a + 1564) := rfl
/-- The words of a row give its values. -/
theorem row_runs {f a} (s : mldsa.keccak.Stream) (hs : Gives s f a) (w0 : Row) :
    Runs (relation.signed.row s w0) (matrixRow f a) fun r y => Gives r.1 f y.2 ∧ y.1 = (List.range 391).map fun i => valueOf r.2.val[i]!.val := by
  unfold relation.signed.row
  have l0 (z : Row) : z.to_slice.length = 391 := by simp
  simp only [lift, Array.to_slice_mut, bind_tc_ok, tested]
  refine Glaze.Runs.step (spec_mono (words_spec s hs _ (l0 _).le) ?_)
  rintro ⟨s2, s3⟩ ⟨l, v, g⟩
  simp only [l0] at l v g
  simp only [uncurry_apply_pair]
  generalize hw : w0.from_slice s3 = w
  have v : ∀ i < 391, w.val[i]!.val = number (read f (a + 4 * i) 4) := fun i hi => by rw [← hw, Array.from_slice_val _ _ l]; exact v i hi
  have any : relation.signed.row_loop0 ⟨0#usize, 391#usize⟩ w false ⦃ b => b = false → ∀ i < 391, w.val[i]!.val / 2 < 2147483548 ⦄ := by
    unfold relation.signed.row_loop0
    refine index_loop _ (fun k b => b = false → ∀ i < k, w.val[i]!.val / 2 < 2147483548) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' b hi e q
      simp only [relation.signed.row_loop0.body, e, bind_tc_ok]
      step with at_row w i hi as ⟨x, hx⟩
      step with past_spec x as ⟨p, hp⟩
      refine ⟨_, rfl, fun z k hk => ?_⟩
      rw [Bool.or_eq_false_iff] at z
      by_cases c : k = i.val
      · rw [c, ← hx]; by_contra n; rw [hp.2 (not_lt.1 n)] at z; exact absurd z.2 (by simp)
      · exact q z.1 k (by omega)
    · intro it it' b e q
      simp only [relation.signed.row_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨b, rfl, q⟩
  refine Glaze.Runs.step (spec_mono any fun b hb => ?_)
  simp only [ct.open, bind_tc_ok]
  rw [matrixRow_eq]
  split
  · have := Glaze.Runs.index_loop (fun (x : Span × mldsa.keccak.Stream × Row) => relation.signed.row_loop1.body x.1 x.2.1 x.2.2)
      (fun (t : List ℤ × ℕ) i => (redraw f a i t.2).map fun q => (t.1 ++ [valueOf q.1], q.2))
      (fun k x t => Gives x.1 f t.2 ∧ t.1 = (List.range k).map (fun i => valueOf x.2.val[i]!.val) ∧ ∀ i, k ≤ i → x.2.val[i]! = w.val[i]!)
      (fun x t => Gives x.1 f t.2 ∧ t.1 = (List.range 391).map fun i => valueOf x.2.val[i]!.val) 0#usize 391#usize (s2, w) ([], a + 1564) (by simp)
      ⟨g, rfl, fun _ _ => rfl⟩ ?_ ?_
    · rw [show (391#usize).val = 391 from rfl, show (0#usize).val = 0 from rfl, Nat.sub_zero, ← List.range_eq_range'] at this
      exact this
    · rintro i it it' ⟨t, x⟩ ⟨y, j⟩ - hi e ⟨h1, h2, h3⟩
      simp only [relation.signed.row_loop1.body, e, bind_tc_ok]
      refine Glaze.Runs.map (redraw_runs a t h1 x i hi (by rw [h3 _ le_rfl, v _ hi])) ?_
      rintro ⟨t', x'⟩ q - ⟨a1, a2, a3⟩
      refine (spec_ok _).2 ⟨_, rfl, a1, ?_, fun k hk => (a3 k (by omega)).trans (h3 k (by omega))⟩
      dsimp only at h2 a2 a3 ⊢
      rw [List.range_succ, List.map_append, h2, ← a2]
      exact congrArg (· ++ _) (List.map_congr_left fun k m => by rw [a3 k (by have := List.mem_range.1 m; omega)])
    · rintro it it' ⟨t, x⟩ y e ⟨h1, h2, -⟩
      simp only [relation.signed.row_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  · rename_i nb
    rw [fold_kept 391 _ fun i hi => v i hi ▸ hb (by simpa using nb) i hi]
    exact Glaze.Runs.ok ⟨g, List.map_congr_left fun i m => by rw [v i (List.mem_range.1 m)]⟩
theorem matrixRow_good {f a y} (h : matrixRow f a = some y) : y.1.length = 391 ∧ ∀ x ∈ y.1, |x| ≤ 190 := by
  rw [matrixRow_eq] at h
  generalize 391 = n at h ⊢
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
theorem matrix_good {f G} (h : matrix f = some G) : G.length = 59 * 391 ∧ ∀ x ∈ G, |x| ≤ 190 := by
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have a := Glaze.Argument.draws_all (Q := fun r : List ℤ => r.length = 391 ∧ ∀ x ∈ r, |x| ≤ 190) (fun _ _ e => matrixRow_good e) e
  refine ⟨?_, fun x m => ?_⟩
  · rw [List.length_flatten, List.map_congr_left fun r m => (a r m).1, List.map_const', List.sum_replicate, Glaze.draws_length e, smul_eq_mul]
  · obtain ⟨r, m1, m2⟩ := List.mem_flatten.1 m
    exact (a r m1).2 x m2

end Refine.GlazeSamples.Score.Sig
