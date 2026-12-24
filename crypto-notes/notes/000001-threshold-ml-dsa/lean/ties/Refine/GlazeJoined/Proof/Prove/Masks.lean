import Refine.GlazeJoined.Proof.Prove.Short
/-! # The values to which a block commits, and its leaves -/
noncomputable section
namespace Refine.GlazeJoined.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval)
open glaze_proof.field (Fp)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

/-- The n words hold the values of g. -/
def Has (v : List Fp) (n : ℕ) (g : ℕ → F) : Prop := v.length = n ∧ ∀ i < n, Canon v[i]! ∧ fp v[i]! = g i
theorem Has.set {v n g} (h : Has v n g) (i : ℕ) {x : Fp} {a : F} (c : Canon x) (e : fp x = a) : Has (v.set i x) n (Function.update g i a) := by
  refine ⟨by simpa using h.1, fun j hj => ?_⟩
  by_cases k : j = i
  · subst k; rw [getElem!_pos _ j (by simpa [h.1] using hj)]; simp [c, e]
  · have := h.2 j hj
    rwa [Function.update_of_ne k, show (v.set i x)[j]! = v[j]! by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm k)]]
theorem Has.vset {v : Fps} {n g} (h : Has v.val n g) (i : Usize) {x : Fp} {a : F} (c : Canon x) (e : fp x = a) :
    Has (v.set i x).val n (Function.update g i.val a) := by rw [alloc.vec.Vec.set_val_eq]; exact h.set _ c e
theorem Has.get {v n g} (h : Has v n g) {i : ℕ} (hi : i < v.length) : Canon v[i] ∧ fp v[i] = g i := by
  have := h.2 i (h.1 ▸ hi); rwa [getElem!_pos v i hi] at this
theorem Has.congr {v n g g'} (h : Has v n g) (e : ∀ i < n, g i = g' i) : Has v n g' := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem Has.of {v V} (h : Holds v V) : Has v V.length (V.getD · 0) := ⟨h.length, fun _ hi => ⟨h.canon! (h.length ▸ hi), h.get! (h.length ▸ hi)⟩⟩
theorem Has.holds {v n g} (h : Has v n g) : Holds v ((List.range n).map g) :=
  Holds.of_get (by simpa using h.1) fun i hi => ⟨(h.2 i (h.1 ▸ hi)).1, by
    rw [(h.2 i (h.1 ▸ hi)).2, List.getD_eq_getElem _ _ (by simpa [← h.1] using hi)]; simp⟩
theorem clone_fp (x : Fp) : core.clone.Clone.clone Fp.Insts.CoreCloneClone x = ok x := rfl
theorem four_holds (a : Fours) (h : Words a.val) : Holds a.val (List.ofFn (fourOf a)) := by
  refine ⟨h, List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
  have : i < 4 := by simpa using h2
  rw [List.getElem_ofFn, List.getElem_map]; simp only [fourOf, Glaze.four]
  rw [getElem!_pos _ _ (by simpa using this), List.getElem_map]
theorem placed_append (x y : List (ℕ × F)) : placed (x ++ y) = y.foldl (fun d y => Function.update d y.1 y.2) (placed x) := List.foldl_append
theorem fold_other (x : List (ℕ × F)) (d : ℕ → F) (p : ℕ) (h : p ∉ x.map (·.1)) : x.foldl (fun d y => Function.update d y.1 y.2) d p = d p := by
  induction x generalizing d with
  | nil => rfl
  | cons a x ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2, Function.update_of_ne h.1]
theorem fold_mem (x : List (ℕ × F)) (d : ℕ → F) (n : (x.map (·.1)).Nodup) (y) (m : y ∈ x) : x.foldl (fun d y => Function.update d y.1 y.2) d y.1 = y.2 := by
  induction x generalizing d with
  | nil => cases m
  | cons a x ih =>
    rw [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.1 m with rfl | m
    · rw [List.foldl_cons, fold_other _ _ _ n.1, Function.update_self]
    · exact ih _ n.2 m
/-- At place i of a list of distinct places stands value i. -/
theorem fold_zip (P : List ℕ) (V : List F) (d : ℕ → F) (n : P.Nodup) (l : P.length = V.length) (i : ℕ) (hi : i < P.length) :
    (P.zip V).foldl (fun d y => Function.update d y.1 y.2) d P[i]! = V.getD i 0 := by
  have := fold_mem (P.zip V) d (by rwa [List.map_fst_zip l.le]) (P[i], V[i]) (by
    rw [← List.getElem_zip (h := by simp; omega)]; exact List.getElem_mem _)
  rwa [getElem!_pos P i hi, List.getD_eq_getElem _ _ (by omega)]
theorem leaf_len : leafPlaces.length = 267 := by simp [leafPlaces]
theorem leaf_nodup : leafPlaces.Nodup := by decide +kernel
theorem later_len : laterPlaces.length = 133 := by simp [laterPlaces]
theorem hat_len (h : List ℤ) : (hat h).length = 128 := by simp [hat]

theorem two_slices {α : Type} (v x y : List α) (h : x.length + y.length ≤ v.length) :
    (v.setSlice! 0 x).setSlice! x.length y = x ++ y ++ v.drop (x.length + y.length) := by
  have e : v.setSlice! 0 x = x ++ v.drop x.length := Glaze.Argument.setSlice_zero v x (by omega)
  rw [e, List.setSlice!, Nat.min_eq_left (by simp; omega), List.take_left', List.take_length, List.drop_append, List.drop_drop,
    List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
  rfl
theorem vec_slice {α : Type} (v : alloc.vec.Vec α) (i : ℕ) (x : List α) : (v.setSlice! i x).val = v.val.setSlice! i x := by
  simp [alloc.vec.Vec.setSlice!]; rfl
theorem committed_runs {b L} (h : BlockOk b L) (s) (g : Gives s (coins cshake (blockOf b).context (blockOf b).seed) 0) :
    Runs (relation.committed b s) (masks cshake L (blockOf b)) fun r y =>
      Holds r.1.val.val y.1 ∧ y.1.length = 833 ∧ Gives r.2 (coins cshake (blockOf b).context (blockOf b).seed) y.2 := by
  have t := test_facts h.1
  unfold relation.committed masks
  generalize coins cshake _ _ = f at g ⊢
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, Array.to_slice_mut]
  refine Runs.step ?_
  step with end_spec h.1 as ⟨n, en⟩
  refine Runs.step ?_
  step with alloc.vec.from_elem_spec _ _ n (clone_fp _) as ⟨v, ev, lv⟩
  refine Runs.step ?_
  step with bits_at_spec h.1 as ⟨k, ek⟩
  refine step₂ ?_
  step as ⟨s1, y, y1, y2, g1⟩
  refine step₂ ?_
  step as ⟨u, bk, u1, u2, u3⟩
  refine Runs.step ?_
  step with kappa_hat_spec b.kappa as ⟨z, z1, z2, z3⟩
  refine Runs.step ?_
  step as ⟨w, w1, w2⟩
  refine Runs.step ?_
  step as ⟨w', ew⟩
  have N : relation.at.NU.val = 128 := by simp [relation.at.NU]
  have P : relation.at.PAD.val = 132 := by simp [relation.at.PAD]
  have lv' : v.val.length = 833 := lv.trans en
  have l1 : (bk w').val.length = 833 := by rw [u3, List.length_setSlice!, lv']
  refine step₂ ?_
  step as ⟨q, bk2, q1, q2, q3⟩
  refine Runs.step ?_
  step as ⟨q', eq⟩
  have lz : (z.val.val.take 128).length = 128 := by rw [List.length_take, show z.val.val.length = 256 from z1]; rfl
  have e2 : (bk2 q').val = z.val.val.take 128 ++ b.nu.val ++ v.val.drop 132 := by
    have := two_slices v.val (z.val.val.take 128) b.nu.val (by simp only [lz, lv', b.nu.property]; decide)
    rw [lz, b.nu.property] at this
    rw [q3, eq, vec_slice, u3, ew, w1, N, to_slice_val]
    exact this
  generalize bk2 q' = v0 at e2
  have hv : Holds (z.val.val.take 128 ++ b.nu.val) (hat (blockOf b).kappa ++ List.ofFn (blockOf b).nu) :=
    Holds.append ⟨fun w m => z2 w (List.mem_of_mem_take m), z3⟩ (four_holds _ h.2)
  have l0 : (hat (blockOf b).kappa ++ List.ofFn (blockOf b).nu).length = 132 := by simp [hat_len]
  have ly : y.val.length = 27 := by simpa using y1
  have yb : bytes ((Array.repeat 27#usize 0#u8).from_slice y).val = read f 0 27 := by rw [Glaze.back_val _ _ ly]; simpa using y2
  generalize (Array.repeat 27#usize 0#u8).from_slice y = A at yb
  have lv0 : v0.len.val = 833 := by rw [vec_len_val, e2, List.length_append, hv.length, l0, List.length_drop, lv']
  unfold relation.committed_loop
  have := Runs.index_loop (fun (x : Span × mldsa.keccak.Stream × zeroize.Zeroizing Fps) => relation.committed_loop.body k ⟨A⟩ x.1 x.2.1 x.2.2)
    (fun (p : List F × ℕ) n => if L.bits ≤ n ∧ n < L.bits + 215 then some (p.1 ++ [((number (read f 0 27)).testBit (n - L.bits)).toNat.cast], p.2)
      else (Glaze.Argument.sample f p.2).map fun (x, i) => (p.1 ++ [x], i))
    (fun n s p => p.1.length = n ∧ (∃ r, s.2.val.val.length = 833 ∧ Holds s.2.val.val (p.1 ++ r)) ∧ Gives s.1 f p.2)
    (fun r y => Holds r.1.val.val y.1 ∧ y.1.length = 833 ∧ Gives r.2 f y.2) relation.at.PAD v0.len (s1, ⟨v0⟩)
    (hat (blockOf b).kappa ++ List.ofFn (blockOf b).nu, 27) (by omega)
    ⟨l0.trans P.symm, ⟨_, (vec_len_val _).symm.trans lv0, e2 ▸ hv.append (Holds.drop (show Holds v.val (.replicate n.val 0) from ev ▸ Holds.replicate _ Glaze.zero_canon Glaze.zero_fp) _)⟩, by simpa using g1⟩ ?_ ?_
  · rwa [lv0, P] at this
  · rintro i it it' ⟨c, ⟨v⟩⟩ ⟨V, j⟩ - hi e ⟨h1, ⟨r, h2, h3⟩, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    have put (x : Fp) (a : F) (c1 : Canon x) (c2 : fp x = a) : ∃ r, (v.set i x).val.length = 833 ∧ Holds (v.set i x).val (V ++ [a] ++ r) := by
      have lr := h3.length
      rw [List.length_append] at lr
      obtain ⟨y, r, rfl⟩ := List.exists_cons_of_length_pos (l := r) (by omega)
      exact ⟨r, by simpa using h2, by simpa [← h1] using h3.set i.val c1 c2⟩
    have B : relation.BITS.val = 215 := by simp [relation.BITS]
    have draw : Runs (do
        let (x, c1) ← glaze_proof.hash.sample_fp c
        let (_, bk) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Fp) v i
        ok (cont (it', c1, (⟨bk x⟩ : zeroize.Zeroizing Fps))) : Result (ControlFlow _ (zeroize.Zeroizing Fps × mldsa.keccak.Stream)))
        ((Glaze.Argument.sample f j).map fun (x, i) => (V ++ [x], i)) fun r t' => ∃ s', r = cont (it', s') ∧ t'.1.length = i.val + 1 ∧
          (∃ r, s'.2.val.val.length = 833 ∧ Holds s'.2.val.val (t'.1 ++ r)) ∧ Gives s'.1 f t'.2 := by
      refine Runs.map (Glaze.Argument.sample_fp_runs c h4) ?_
      rintro ⟨x, c1⟩ ⟨a, j1⟩ - ⟨p1, p2, p3⟩
      step as ⟨_, bk, _, eb⟩
      exact ⟨_, rfl, by simp [h1], eb ▸ put x a p1 p2, p3⟩
    simp only [relation.committed_loop.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    split
    · refine Runs.step ?_
      step as ⟨m, em⟩
      split
      · rw [if_pos (by scalar_tac)]
        refine Runs.some ?_
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        step as ⟨x, c1, c2⟩
        step as ⟨_, bk, _, eb⟩
        refine ⟨_, rfl, by simp [h1], eb ▸ put x _ c1 (c2.trans (congrArg _ ?_)), h4⟩
        rw [← yb, Glaze.Argument.number_bit, ← ek, ← e1, ← e2, ← e4, bytes_getD (by scalar_tac), ← e3, UScalar.cast_val_eq, and_low (k := 1) rfl, e5,
          Nat.shiftRight_eq_div_pow, pow_one, Glaze.Argument.bit_eq]
        cases i3.val.testBit i4.val <;> rfl
      · rw [if_neg (by scalar_tac)]; simpa only [alloc.vec.Vec.index_mut_slice_index] using draw
    · rw [if_neg (by scalar_tac)]; simpa only [alloc.vec.Vec.index_mut_slice_index] using draw
  · rintro it it' ⟨c, v⟩ ⟨V, j⟩ e ⟨h1, ⟨r, h2, h3⟩, h4⟩
    simp only [relation.committed_loop.body, e, bind_tc_ok]
    have lr := h3.length
    rw [List.length_append] at lr
    obtain rfl : r = [] := List.eq_nil_of_length_eq_zero (by dsimp only at *; omega)
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h3, h1.trans lv0, h4⟩

theorem entries_spec (x : relation.Pre) (h : LeafOk x) : relation.entries x ⦃ r => Holds r.val.val (leafOf x).entries ∧ r.val.val.length = 267 ⦄ := by
  have D := dim_val
  have big := usize_big
  unfold relation.entries
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  have loop (v : Fps) (hv : v.val = []) : relation.entries_loop ⟨0#usize, short.DIM⟩ x ⟨v⟩ ⦃ p r => p = x ∧ Holds r.val.val (residues (ints x.a.val)) ⦄ := by
    unfold relation.entries_loop
    refine index_loop _ (fun k (r : zeroize.Zeroizing Fps) => Holds r.val.val (residues ((ints x.a.val).take k))) _ _ _ _ (by simp) (hv ▸ Holds.nil) ?_ ?_
    · rintro i it it' ⟨r⟩ hi e a
      have l : r.val.length ≤ 257 := by rw [a.length]; simp [residues]
      simp only [relation.entries_loop.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, eu⟩
      have := bnd32 u
      step with Glaze.from_i64_spec _ (show |(IScalar.cast .I64 u).val| < _ by rw [cast64, abs_lt]; omega) as ⟨y, c1, c2⟩
      step as ⟨r', er⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), residues, List.map_append]
      exact er ▸ a.push c1 (by rw [c2, cast64, eu]; simp [ints])
    · rintro it it' r e a
      simp only [relation.entries_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [D])] at a⟩
  step with loop _ (with_capacity_val _) as ⟨p, r, hp, a⟩
  subst hp
  have l : r.val.val.length = 257 := by rw [a.length]; simp [residues]
  step as ⟨j0, e0⟩
  step as ⟨f0, c0, v0⟩
  step as ⟨r1, er1⟩
  have l1 : r1.val.length = 258 := by simp [er1, l]
  step as ⟨j1, e1⟩
  step as ⟨f1, c1, v1⟩
  step as ⟨r2, er2⟩
  step with extend_spec' _ clone_fp r2 p.e.to_slice (by simp [er2, er1, l]; omega) as ⟨r3, er3⟩
  step with extend_spec' _ clone_fp r3 p.mu.to_slice (by simp [er3, er2, er1, l]; omega) as ⟨r4, er4⟩
  refine ⟨?_, by simp [er4, er3, er2, er1, l]⟩
  rw [er4, er3, er2, er1, List.append_assoc _ [f0], to_slice_val, to_slice_val]
  refine ((a.append (Holds.append (.single c0 ?_) (.single c1 ?_))).append (four_holds _ fun w m => h w (List.mem_append_left _ m))).append
    (four_holds _ fun w m => h w (List.mem_append_right _ m))
  · rw [v0, e0]; simp [leafOf]
  · rw [v1, e1]; simp [leafOf]

theorem salt_spec (b : relation.Block) (a : U64) : relation.salt b a ⦃ r => bytes r.val.val = salt cshake (blockOf b) a.val ⦄ := by
  unfold relation.salt
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  step with Glaze.fed_labelled "glaze-joined/leaf-salt" as ⟨x, h0⟩
  · decide
  · decide
  · decide
  step with Glaze.fed_string h0 b.context.to_slice (by simp) as ⟨x1, h1⟩
  step with Glaze.fed_string h1 b.seed.to_slice (by simp) as ⟨x2, h2⟩
  step with Glaze.fed_string h2 (core.num.U64.to_le_bytes a).to_slice (by simp) as ⟨x3, h3⟩
  step with Mldsa.digest32_spec x3 h3.1 as ⟨y, ey⟩
  rw [ey, Mldsa.labelled_eq _ _ h3.2]
  simp only [to_slice_val, u64_to_le]
  rfl

end Refine.GlazeJoined.Prover
