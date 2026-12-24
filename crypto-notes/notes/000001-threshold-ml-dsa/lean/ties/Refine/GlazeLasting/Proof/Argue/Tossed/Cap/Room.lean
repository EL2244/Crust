import Refine.GlazeLasting.Proof.Argue.Tossed.Cap.Climb
import Refine.GlazeLasting.Proof.Argue.Tossed.Sizes
import Refine.GlazeProof.Proof.Setup
/-! # The nodes of the cap, coset by coset -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed.Tree
open GlazeJoined GlazeJoined.Tree
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa Mldsa.Sponge Finset
open Glaze (cshake label F Holds Canon fp)
open Glaze.Argument (Fps Rows eval elements)
open glaze_proof.field (Fp)

theorem grown_congr (S : Sizes) (f g : ℕ → Bytes) (h a b : ℕ) (e : ∀ t < 2 ^ h, f (a * 2 ^ h + t) = g (b * 2 ^ h + t)) :
    grown cshake S f h a = grown cshake S g h b := by
  induction h generalizing a b with
  | zero => simpa [grown] using e 0 (by simp)
  | succ h ih =>
    rw [grown, grown, ih (2 * a) (2 * b) fun t ht => ?_, ih (2 * a + 1) (2 * b + 1) fun t ht => ?_]
    · have := e (2 ^ h + t) (by rw [pow_succ]; omega)
      rwa [show a * 2 ^ (h + 1) + (2 ^ h + t) = (2 * a + 1) * 2 ^ h + t by ring, show b * 2 ^ (h + 1) + (2 ^ h + t) = (2 * b + 1) * 2 ^ h + t by ring] at this
    · have := e t (by rw [pow_succ]; omega)
      rwa [show a * 2 ^ (h + 1) = 2 * a * 2 ^ h by ring, show b * 2 ^ (h + 1) = 2 * b * 2 ^ h by ring] at this
theorem grown_length (S : Sizes) (f : ℕ → Bytes) (h a : ℕ) : (grown cshake S f (h + 1) a).length = S.hash := by
  simp [grown, treeNode, short, Mldsa.read]
abbrev root13 : F := 148483674554 ^ 16
theorem coset_point (j r : ℕ) (hj : j < 128) : point 13 (positionOf j r) = shift0 * root13 ^ j * (148483674554 ^ 2 ^ 11) ^ rev 6 r := by
  have := rev_lt 6 r
  rw [point, shift0, show 2 ^ (17 - 13) = 16 from rfl,
    show positionOf j r % 32 * 2 ^ (13 - 5) + positionOf j r / 32 = j + 128 * rev 6 r by unfold positionOf; omega, pow_add, pow_mul, mul_assoc, ← pow_mul _ 16 128]
  rfl
attribute [local irreducible] shift0

/-- What stays true of the room from coset to coset. -/
structure Stays (room : tree.Room) (S : Sizes) (c : Bytes) (W : ℕ) : Prop where
  (words : S.hash = 8 * room.four.words.val ∧ room.four.words.val ≤ 8) (x : ∃ g, Flat room.x.val.val W g)
  (room' : room.words.val.length = 64 * (W + 1)) (leaf : st room.leaf = taken 136 24 (leafHead c) ∧ (leafHead c).length % 136 = 4)
  (node : Sits (st room.node, 0) (cshakeHead [] (label "glaze-joined/tree-node"))) (powers : Fn room.powers.val 32 (((148483674554 : F) ^ 2 ^ 11) ^ ·))
theorem nodes_spec (w64 : Glaze.Words64) (room : tree.Room) (S : Sizes) (c : Bytes) (polys : Slice Fps) (len j cosets : Usize) (s : Fp) (Q : List (List F))
    (h : Stays room S c polys.length) (hW : 0 < polys.length ∧ polys.length ≤ 256) (hq : Rows polys.val Q) (hs : Glaze.Argument.Sized Q polys.length len.val)
    (hl : len.val ≤ 64) (hj : j.val < 128) (hc : cosets.val = 128) (cs : Canon s) (es : fp s = shift0 * root13 ^ j.val) :
    let leaf := fun i => treeLeaf cshake S c i (Q.map (eval · (point 13 i)))
    room.nodes polys len j cosets s ⦃ two room' => Stays room' S c polys.length ∧ Padded two.val[0]! (grown cshake S leaf 5 j.val) ∧
      Padded two.val[1]! (grown cshake S leaf 5 (j.val + 128)) ⦄ := by
  intro leaf
  unfold tree.Room.nodes
  obtain ⟨g, hg⟩ := h.x
  have w : (Slice.len polys).val = polys.length := rfl
  generalize Slice.len polys = n at w
  generalize polys.length = W at *
  subst w
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok,
    alloc.vec.Vec.deref_mut]
  refine spec_bind (fold_spec _ polys len s cs n.val hW hl _ (Grid.of_rows hq hs) g hg) fun x1 h1 => ?_
  refine spec_bind (transform_spec n hW _ _ (by rw [deref_val]; exact h.powers) (by decide +kernel) _ _ h1) fun x2 h2 => ?_
  have h2' := h2
  rw [← show (alloc.vec.Vec.deref ⟨x2⟩).val = x2.val from deref_val _] at h2'
  simp only [bind_tc_ok]
  refine spec_bind (lay_spec w64 _ _ n j cosets hW hj hc h.room' _ h2') ?_
  rintro y ⟨y1, y2⟩
  replace y1 : y.val.length = 64 * (n.val + 1) := y1.trans h.room'
  step as ⟨m, hm⟩
  step with plant_spec room.four room.leaf (alloc.vec.Vec.deref ⟨y⟩) m room.level h.words.2 (by rw [Slice.length, deref_val, hm]; exact y1)
    as ⟨f1, lv, p1, p2⟩
  have low : Lv lv.val f1.words.val 64 fun q => leaf (if q < 32 then j.val * 32 + q else (j.val + 128) * 32 + (q - 32)) := fun q hq => by
    obtain ⟨r, hr, rfl⟩ := onto q hq
    obtain ⟨a1, a2⟩ := y2 r hr
    have pos : (if placeOf r < 32 then j.val * 32 + placeOf r else (j.val + 128) * 32 + (placeOf r - 32)) = positionOf j.val r := by
      have := rev_lt 6 r; unfold placeOf positionOf; split <;> omega
    have p3 := p2 _ hq
    rw [deref_val, hm, show alloc.vec.Vec.val ⟨y⟩ = y.val from rfl] at p3
    beta_reduce
    rw [p1, p3, pos, seg, List.range_succ_eq_map, List.map_cons, squeezed, List.foldl_cons, h.leaf.1, Nat.add_zero,
      ((sits_leaf _ h.leaf.2 _ _ a1).fold _).read _ h.words.2, leafHead, List.append_assoc, List.append_assoc, cshake_eq rfl (by decide), ← h.words.1]
    simp only [leaf, treeLeaf, short, named, List.append_assoc]
    congr 6
    rw [wordsB, elements, List.map_map, List.flatMap_map, List.flatMap_map, ← range_getD' Q, List.flatMap_map, hs.1]
    refine List.flatMap_congr fun i hi => congrArg (le 8) ?_
    have hi' := List.mem_range.1 hi
    have lq : (Q.getD i []).length = len.val := by rw [List.getD_eq_getElem _ _ (hs.1 ▸ hi')]; exact hs.2 _ (List.getElem_mem _)
    rw [Function.comp, Nat.succ_eq_add_one, Nat.add_comm i, a2 i hi', coset_point _ _ hj, ← es, eval, lq]
    exact congrArg ZMod.val (short_sum _ _ _ _ _ hl)
  rw [← p1]
  step with climb_spec S f1 room.node lv room.up (p1 ▸ h.words.2) (p1 ▸ h.words.1) h.node _ low as ⟨f2, z, up, c1, c2⟩
  have k := p1 ▸ h.words.2
  step as ⟨t, ht, ht'⟩
  step with digest_spec t (by omega) as ⟨d0, hd0⟩
  step as ⟨i, hi⟩
  step as ⟨u, hu, hu'⟩
  step with digest_spec u (by omega) as ⟨d1, hd1⟩
  have e0 : seg t.val 0 t.length = seg z.val (0 * f1.words.val) f1.words.val := by
    rw [ht', ht]; exact List.map_congr_left fun a ha => by simp [V, List.slice, List.getElem!_eq_getElem?_getD, List.mem_range.1 ha]
  have e1 : seg u.val 0 u.length = seg z.val (1 * f1.words.val) f1.words.val := by
    rw [hu', hu, hi, show 2 * f1.words.val - f1.words.val = f1.words.val by omega]
    exact List.map_congr_left fun a ha => by
      have := List.mem_range.1 ha
      simp [V, List.slice, List.getElem!_eq_getElem?_getD, show a < 2 * f1.words.val - f1.words.val by omega]
  rw [e0, c2 0 (by omega), grown_congr S _ leaf 5 0 j.val fun t ht => by rw [if_pos (by omega)]; exact congrArg leaf (by omega)] at hd0
  rw [e1, c2 1 (by omega), grown_congr S _ leaf 5 1 (j.val + 128) fun t ht => by rw [if_neg (by omega)]; exact congrArg leaf (by omega)] at hd1
  exact ⟨⟨(c1.trans p1) ▸ h.words, ⟨_, h2⟩, y1, h.leaf, h.node, h.powers⟩, hd0, hd1⟩

theorem cap_run (w64 : Glaze.Words64) {p S} (f : Fine S) (h : SizesAre p S) (c : Slice U8) (hc : c.length ≤ 130) (polys : Slice Fps) (Q : List (List F))
    (hq : Rows polys.val Q) (hs : Glaze.Argument.Sized Q (S.lines + S.tests) S.span) : tree.cap p c polys ⦃ r => r.length = 256 ∧
      ∀ i < 256, Padded r.val[i]! (grown cshake S (fun i => treeLeaf cshake S (bytes c.val) i (Q.map (eval · (point 13 i)))) 5 i) ⦄ := by
  unfold tree.cap
  have sz : 0 < S.lines + S.tests ∧ S.lines + S.tests ≤ 256 ∧ S.span ≤ 64 ∧ S.hash % 8 = 0 ∧ S.hash ≤ 64 := by
    rcases f with rfl <;> decide
  have lw : polys.length = S.lines + S.tests := hq.length_eq.trans hs.1
  have cs := coset
  have cap : glaze_proof.pcs.CAP.val = 5 := by simp [glaze_proof.pcs.CAP]
  have lg := h.leaves
  have dg := h.hash
  have w : (Slice.len polys).val = polys.length := rfl
  generalize Slice.len polys = n at w
  have nodes := nodes_spec w64 (S := S) (c := bytes c.val) (polys := polys) (Q := Q)
  dsimp only at nodes
  generalize (fun i => treeLeaf cshake S (bytes c.val) i (Q.map (eval · (point 13 i)))) = leaf at nodes ⊢
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step with Glaze.Argument.shift_one i1 7 (by omega) (by omega) as ⟨cosets, hk⟩
  step as ⟨i2, h2⟩
  step with sponges_new i2 as ⟨four, h4⟩
  first | (step as ⟨i3, h3⟩; · (rw [cs]; scalar_tac)) | step as ⟨i3, h3⟩
  step with alloc.vec.from_elem_spec glaze_proof.field.Fp.Insts.CoreCloneClone Fp.ZERO i3 rfl as ⟨v, hv, _⟩
  step as ⟨z, hz⟩
  step as ⟨i4, h4'⟩
  first | (step as ⟨i5, h5⟩; · (rw [cs]; scalar_tac)) | step as ⟨i5, h5⟩
  step as ⟨v1, _, hv1⟩
  step as ⟨z1, hz1⟩
  step with leaf_state_spec c hc as ⟨a2, l1, l2⟩
  step with node_state_spec as ⟨a3, l3⟩
  step with powers_spec as ⟨pw, l4⟩
  step as ⟨i6, h6⟩
  have arr (x : Digest) : core.array.CloneArray.clone core.clone.CloneU8 x = ok x := by
    obtain ⟨y, e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 x fun _ _ => rfl)
    rw [e, h]
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) (Array.repeat 64#usize 0#u8) i6 (arr _) as ⟨out, _, ho⟩
  step with shift_spec as ⟨s, cs', es⟩
  step with Glaze.Argument.shift_one p.log_leaves 13 lg (by omega) as ⟨i7, h7⟩
  step with root_spec i7 13 ⟨by omega, h7⟩ as ⟨st, ct, et, _⟩
  unfold tree.cap_loop
  refine index_loop _ (fun k (q : tree.Room × alloc.vec.Vec Digest × Fp) => Stays q.1 S (bytes c.val) polys.length ∧ q.2.1.length = 256 ∧
    (∀ j < k, Padded q.2.1.val[j]! (grown cshake S leaf 5 j) ∧ Padded q.2.1.val[j + 128]! (grown cshake S leaf 5 (j + 128))) ∧
    Canon q.2.2 ∧ fp q.2.2 = shift0 * root13 ^ k) _ _ _ _ (by simp)
    ⟨⟨⟨by simp only [h4]; omega, by simp only [h4]; omega⟩, ⟨0, ?_⟩, by simp only [hz1]; rw [hv1, h5, cs, h4', w], ⟨l1, l2⟩, l3, l4⟩, by dsimp only; omega,
      fun j h => by simp at h, cs', by simp [es]⟩ ?_ ?_
  · simp only [hz, hv, h3, cs, w]; exact Fn.zero _
  · rintro j it it' ⟨room, o, x⟩ hj e ⟨r1, r2, r3, r4, r5⟩
    dsimp only at r1 r2 r3 r4 r5
    simp only [tree.cap_loop.body, e, bind_tc_ok]
    step with test_length_spec f h as ⟨len, hl⟩
    step with nodes room len j cosets x r1 (by omega) hq (by rw [lw, hl]; exact hs) (by omega) (by omega) hk r4 r5 as ⟨two, room', t1, t2, t3⟩
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    have lj : j.val < 128 := by omega
    step as ⟨_, b1, _, eb1⟩
    step as ⟨k, ek⟩
    have lo : (b1 a1).length = 256 := by rw [eb1]; simpa using r2
    step as ⟨_, b2, _, eb2⟩
    step as ⟨x', cx, ex⟩
    refine ⟨_, rfl, t1, by rw [eb2]; simpa using lo, fun q hq => ?_, cx, by rw [ex, r5, et, pow_succ, mul_assoc]; rfl⟩
    have l1 : j.val < o.val.length := by have : o.val.length = 256 := r2; omega
    have l2 : k.val < o.val.length := by have : o.val.length = 256 := r2; omega
    simp only [eb2, eb1, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set, l1, l2, if_true]
    by_cases d : q = j.val
    · rw [if_neg (by omega), if_pos d.symm, if_pos (by omega), d, e1, e2]
      exact ⟨by rwa [getElem!_pos two.val 0 (by simp)] at t2, by rwa [getElem!_pos two.val 1 (by simp)] at t3⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simpa only [List.getElem!_eq_getElem?_getD] using r3 q (by omega)
  · rintro it it' ⟨room, o, x⟩ e ⟨_, r2, r3, _⟩
    simp only [tree.cap_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨o, rfl, r2, fun i l3 => ?_⟩
    by_cases d : i < 128
    · exact (r3 i (by omega)).1
    · simpa only [Nat.sub_add_cancel (Nat.not_lt.1 d)] using (r3 (i - 128) (by omega)).2

end Refine.GlazeLasting.Argue.Tossed.Tree
