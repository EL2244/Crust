import Refine.GlazeLasting.Proof.Relation.Places
import Refine.GlazeLasting.Proof.Strings
import Refine.GlazeJoined.Proof.Arg.Draws
/-! # The tossed coefficients and positions -/
noncomputable section
namespace Refine.GlazeLasting.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset ControlFlow
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open glaze_proof.field (Fp)
open Glaze.Argument hiding bits Checks climb combined digest Digest distinct entry HashersIs laterPlaces layer LayoutIs leafDigest leafPlaces leafValues offsets Opens part Placed point SetupIs Shaped ShapeIs turned verify
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Rel Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs

theorem p_numbers : relation.tossed.P.width.val = 26 ∧ relation.tossed.P.points.val = 5 ∧ relation.tossed.P.layers.val = 3 ∧
    relation.tossed.P.tests.val = 12 ∧ relation.tossed.P.positions.val = 11 ∧ relation.tossed.P.log_leaves.val = 13 ∧ relation.tossed.WORDS.val = 64 := by
  unfold relation.tossed.P relation.TOSSED relation.PLAIN relation.tossed.WORDS
  exact ⟨rfl, narrow_is.block.points, rfl, rfl, rfl, rfl, rfl⟩
theorem coefficients_runs (e : Digest) (c : Slice U8) (hc : c.length < 2 ^ 32) :
    Runs (relation.tossed.coefficients e c) (coefficients cshake (bytes e.val) (bytes c.val)) fun r y => Coefficients r.val y := by
  unfold relation.tossed.coefficients coefficients glaze_joined.form.Params.layer
  obtain ⟨n1, n2, n3, n4, -⟩ := p_numbers
  refine Runs.step ?_
  step as ⟨s, hs⟩
  refine Runs.step (spec_mono (labelled_after s "glaze-lasting/coefficients" (by rw [hs]; decide) (by decide) (by rw [hs]; simp)) fun x hx => ?_)
  refine Runs.step ?_
  step as ⟨s1, h1⟩
  refine Runs.step (spec_mono (after_string x s1 hx (by rw [h1]; simp)) fun x1 t1 => ?_)
  refine Runs.step (spec_mono (after_string x1 c t1 hc) fun x2 t2 => ?_)
  rw [h1, to_slice_val, List.nil_append, ← strings_two] at t2
  refine Runs.step (spec_mono (after_finish x2 t2) fun s2 g => ?_)
  refine Runs.step ?_
  step as ⟨i, hi⟩
  have : relation.tossed.P.layers.val * i.val = 93 := by rw [n3, hi, n1, n2]
  refine Runs.step ?_
  step as ⟨i1, hi1⟩
  have k := sample_rows_runs s2 g relation.tossed.P.tests i1
  rw [n4, hi1, this] at k
  rw [← Option.map_id' (x := Glaze.Argument.matrix _ _ _)]
  refine Runs.map k ?_
  rintro ⟨v, _⟩ y e h
  exact (spec_ok _).2 ⟨h, matrix_sized e⟩

/-- The first eleven distinct values, one value after the other. -/
theorem first_succ (l : List ℕ) (x : ℕ) : ((l ++ [x]).eraseDups).take 11 =
    if (l.eraseDups.take 11).length < 11 ∧ x ∉ l.eraseDups.take 11 then l.eraseDups.take 11 ++ [x] else l.eraseDups.take 11 := by
  have e : (l ++ [x]).eraseDups = if x ∈ l then l.eraseDups else l.eraseDups ++ [x] := by
    rw [List.eraseDups_append]
    split <;> rename_i h <;> simp [List.removeAll, h, List.eraseDups_cons]
  rw [e]
  by_cases c : l.eraseDups.length < 11
  · rw [List.take_of_length_le c.le]
    by_cases m : x ∈ l
    · rw [if_pos m, if_neg (by simp [m]), List.take_of_length_le c.le]
    · rw [if_neg m, if_pos ⟨c, by simpa using m⟩, List.take_of_length_le (by simp; omega)]
  · rw [if_neg (c := _ ∧ _) (by simp; omega)]
    split
    · rfl
    · exact List.take_append_of_le_length (by omega)
theorem first_nodup (l : List ℕ) : (l.eraseDups.take 11).Nodup := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [first_succ]
    split <;> rename_i h
    · exact List.nodup_append.2 ⟨ih, by simp, fun a m b n e => h.2 (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩
    · exact ih
theorem distinct_spec (w64 : Words64) (b : Slice U8) (hb : b.length = 104) : relation.tossed.distinct b ⦃ r =>
    let first := (((List.range 64).map fun i => number (bytes b.val) / 2 ^ (13 * i) % 2 ^ 13).eraseDups).take 11
    r.map (nats ·.val) = (if first.length = 11 then some ((List.range (2 ^ 13)).filter (· ∈ first)) else none) ∧ ∀ P ∈ r, Rising (nats P.val) ⦄ := by
  unfold relation.tossed.distinct relation.tossed.distinct_loop
  obtain ⟨-, -, -, -, n5, n6, n7⟩ := p_numbers
  have big := @usize_big
  step with unpack_bits_spec w64 b relation.tossed.P.log_leaves (by omega) relation.tossed.WORDS (by rw [n6, n7]; decide) (by omega) as ⟨o, ho⟩
  have lb : (bytes b.val).length = 104 := by simpa using hb
  rw [n6, n7, Glaze.unpack, if_pos ⟨lb, (number_lt _).trans_le (by rw [lb]; decide +kernel)⟩] at ho
  obtain ⟨w, rfl, hw⟩ := Option.map_eq_some_iff.1 ho
  generalize hX : (List.range 64).map (fun i => number (bytes b.val) / 2 ^ (13 * i) % 2 ^ 13) = X at hw ⊢
  have lX : X.length = 64 := by simp [← hX]
  have sX : ∀ x ∈ X, x < 2 ^ 13 := fun x m => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 (hX ▸ m); exact Nat.mod_lt _ (by norm_num)
  have lw : w.val.length = 64 := by rw [← lX, ← hw, nats_length]
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = ((X.take k).eraseDups).take 11)
    (fun v => nats v.val = X.eraseDups.take 11) _ _ _ (by simp) rfl ?_ ?_) fun v hv => ?_
  · intro i it it' v hi e h
    have hi : i.val < 64 := n7 ▸ hi
    have lv : v.val.length = (((X.take i.val).eraseDups).take 11).length := by rw [← h, nats_length]
    have wx (y : U32) (ey : y = w.val[i.val]'(by omega)) : (UScalar.cast .Usize y).val = X[i.val] := by
      rw [U32.cast_Usize_val_eq, ey]; simp only [← hw, nats, List.getElem_map]
    simp only [relation.tossed.distinct_loop.body, e, bind_tc_ok, lift]
    rw [List.take_succ_eq_append_getElem (l := X) (by omega), first_succ, ← h, nats_length]
    split <;> rename_i c
    · have c : v.val.length < 11 := by scalar_tac
      step as ⟨y, ey⟩
      step with contains_usize' v.deref (UScalar.cast .Usize y) as ⟨t, ht⟩
      rw [deref_val, wx y ey] at ht
      split <;> rename_i d
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun a => a.2 (ht.1 d)]⟩
      · step as ⟨y', ey'⟩
        step as ⟨v', ev⟩
        exact ⟨_, rfl, by rw [if_pos ⟨c, fun m => d (ht.2 m)⟩, ev, nats_append, ← wx y' ey']; rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun a => c (by have := a.1; scalar_tac)]⟩
  · intro it it' v e h
    simp only [relation.tossed.distinct_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by rwa [List.take_of_length_le (l := X) (by omega)] at h⟩
  have nd := first_nodup X
  have sm : ∀ x ∈ X.eraseDups.take 11, x < 2 ^ 13 := fun x m => sX x (by simpa using List.mem_of_mem_take m)
  have le : (X.eraseDups.take 11).length ≤ 11 := List.length_take_le ..
  generalize X.eraseDups.take 11 = D at hv nd sm le ⊢
  have lv : v.val.length = D.length := by rw [← hv, nats_length]
  split <;> rename_i c
  · exact (spec_ok _).2 ⟨by rw [if_neg (by scalar_tac)]; rfl, nofun⟩
  have l11 : D.length = 11 := by scalar_tac
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  have ls : (Array.repeat 11#usize 0#usize).to_slice.length = v.deref.length := by
    rw [Slice.length, Slice.length, deref_val, to_slice_val, Array.repeat_val, List.length_replicate, lv, l11]; rfl
  step as ⟨s2, e2⟩
  have a2 : ((Array.repeat 11#usize 0#usize).from_slice s2).val = v.val := by
    rw [Array.from_slice_val _ _ (by rw [e2, deref_val, lv, l11]; rfl), e2, deref_val]
  generalize (Array.repeat 11#usize 0#usize).from_slice s2 = A at a2 ⊢
  obtain ⟨m, e, hm⟩ := sorted_usize_eq A.to_slice.val
  replace hm : nats m.val = (List.range (2 ^ 13)).filter (· ∈ D) := by rw [hm, to_slice_val, a2, hv, sort_filter nd sm]
  have lm : m.val.length = 11 := by rw [m.property]; simp
  simp only [core.slice.Slice.sort_unstable, e, bind_tc_ok]
  have a3 : nats (A.from_slice (.from m.val (by rw [m.property]; exact A.to_slice.property))).val = (List.range (2 ^ 13)).filter (· ∈ D) := by
    rw [Array.from_slice_val _ _ (by rw [Slice.from_val]; exact lm), Slice.from_val, hm]
  refine (spec_ok _).2 ⟨by rw [if_pos l11, Option.map_some, a3], ?_⟩
  rintro P ⟨⟩
  rw [a3]
  exact ⟨by rw [← hm, nats_length, lm], List.pairwise_lt_range.filter _, fun p hp => List.mem_range.1 (List.mem_filter.1 hp).1⟩
theorem positions_spec (w64 : Words64) (sid : Digest) (b : Usize) (view : Digest) (x : Slice U8) (j : Usize) (hx : x.length < 2 ^ 32) :
    relation.tossed.positions sid b view x j ⦃ r =>
      r.map (nats ·.val) = Merged.positions cshake (bytes sid.val) b.val (bytes view.val) (bytes x.val) j.val ∧ ∀ P ∈ r, Rising (nats P.val) ⦄ := by
  unfold relation.tossed.positions Merged.positions
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (Glaze.draw_new_spec (Strings.named "glaze-lasting/positions" (by simp)) _ (by simp; scalar_tac)) fun d hd => ?_
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, four_bytes, Glaze.two_bytes] at hd
  step with Glaze.fill_spec d _ hd as ⟨d', y, y1, y2, _⟩
  have ly : y.val.length = 104 := by simpa using y1
  have yb : bytes ((Array.repeat 104#usize 0#u8).from_slice y).to_slice.val = read (stream cshake "glaze-lasting/positions"
      [bytes sid.val, le 4 b.val, bytes view.val, bytes x.val, two j.val]) 0 104 := by
    rw [to_slice_val, Glaze.back_val _ _ ly]; simpa using y2
  exact yb ▸ distinct_spec w64 _ (by simp)

end Refine.GlazeLasting.Rel
