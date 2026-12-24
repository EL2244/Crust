import Refine.GlazeJoined.Proof.Commit.Leaves
import Refine.GlazeJoined.Proof.Commit.Tree
import Refine.GlazeJoined.Proof.Cap
/-! # The cap, the root and the degree test -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (Reads many sample part Sized sample_fp_runs sample_fps_runs Rows.push reads_map)
attribute [local irreducible] Glaze.Runs
attribute [local simp] zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut

theorem flat_list {α : Type} (n L : ℕ) (T : ℕ → ℕ → α) :
    (List.range n).flatMap (fun k => (List.range L).map (T k)) = (List.range (n * L)).map fun p => T (p / L) (p % L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, add_one_mul, List.range_add, List.map_append, List.map_map, List.flatMap_singleton]
    congr 1
    exact List.map_congr_left fun r hr => by simp [split_at n r (List.mem_range.1 hr)]
theorem Flat.holds {l N L G} (h : Flat l N L G) : Holds l ((List.range N).flatMap fun k => (List.range L).map (G k)) := flat_list N L G ▸ h
theorem Flat.push {l N L G y} (h : Flat l N L G) (hy : Fn y L (G N)) : Flat (l ++ y) (N + 1) L G := by
  unfold Flat; rw [add_one_mul]
  exact Fn.append h (hy.congr fun r hr => by rw [(split_at N r hr).1, (split_at N r hr).2])
theorem polys_sized {S : Sizes} {x : Sealed} (h : x.Sized S) : Sized (x.polys S) (S.lines + S.tests) S.span :=
  ⟨by simp [Sealed.polys, h.hide.1], fun y m => by
    rcases List.mem_append.1 m with m | m
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; simp [Sealed.line, coeffs]
    · exact h.hide.2 y m⟩
/-- Coefficient t of test k, with the first i lines. -/
def partTest (S : Sizes) (Q γ : List (List F)) (k i t : ℕ) : F :=
  (Q.getD (S.lines + k) []).getD t 0 + ∑ j ∈ range i, (γ.getD k []).getD j 0 * (Q.getD j []).getD t 0
theorem test_eq (S : Sizes) (x : Sealed) (γ) : x.test S γ =
    (List.range S.tests).flatMap fun k => (List.range S.span).map (partTest S (x.polys S) γ k S.lines) := by
  refine List.flatMap_congr fun k _ => List.map_congr_left fun t _ => ?_
  simp only [partTest, Sealed.polys, getD_halves, List.length_map, List.length_range]
  rw [if_neg (by omega), Nat.add_sub_cancel_left]
  exact congrArg _ (sum_congr rfl fun j hj => by
    rw [if_pos (mem_range.1 hj), List.getD_eq_getElem ((List.range _).map _) _ (by simpa using hj), List.getElem_map, List.getElem_range])
theorem test_size {S : Sizes} (x : Sealed) (γ) : (x.test S γ).length = S.tests * S.span := by rw [test_eq, flat_list]; simp

variable {su S pairs} (h : SetupIs su S pairs) {Q γ : List (List F)}
include h
theorem tested_spec (rows gamma : Slice Fps) (hq : Rows rows.val Q ∧ Sized Q (S.lines + S.tests) S.span) (hg : Rows gamma.val γ ∧ Sized γ S.tests S.lines) :
    argument.tested su rows gamma ⦃ r => Flat r.val.val S.tests S.span fun k => partTest S Q γ k S.lines ⦄ := by
  unfold argument.tested argument.tested_loop0
  have fs := h.fine.facts
  have := usize_big
  have := fs.across; have := fs.lines; have := fs.tests; have := fs.span; have := fs.positions
  have vn := h.shape.nr; have vt := h.p.tests
  have gq := Grid.of_rows hq.1 hq.2
  have gg := Grid.of_rows hg.1 hg.2
  have := gq.1; have := gg.1
  step with test_length_spec h.fine h.p as ⟨len, vl⟩
  have : su.p.tests.val * len.val ≤ 19 * 63 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i, _⟩
  step as ⟨z, ez⟩
  refine index_loop _ (fun k (x : Z Fps) => Flat x.val.val k S.span fun k => partTest S Q γ k S.lines) _ _ _ _ (by simp)
    (by rw [ez]; exact Fn.of (by simp) nofun) ?_ ?_
  · rintro k it it' ⟨x⟩ hk e hx
    have lx := hx.length
    have : (k.val + 1) * S.span ≤ 19 * 63 := Nat.mul_le_mul (by omega) (by omega)
    rw [add_one_mul] at this
    dsimp only at hx lx
    simp only [argument.tested_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨j, ej⟩
    step as ⟨y, ey⟩
    have hy := gq.2 j.val (by omega)
    rw [← ey, ej, vn] at hy
    have := hy.length
    step with extend_fps x y.deref (by simp; omega) as ⟨x1, e1⟩
    let G (i t' : ℕ) (g t : ℕ) := partTest S Q γ g (if g < k.val then S.lines else if t < t' then i + 1 else i) t
    have h0 : Flat x1.val (k.val + 1) S.span (G 0 0) := by
      rw [e1, deref_val]
      exact Flat.push (hx.congr fun g hg _ _ => by simp [G, hg]) (hy.congr fun _ _ => by simp [G, partTest])
    refine spec_bind (Pₘ := fun r : Z Fps => Flat r.val.val (k.val + 1) S.span (G S.lines 0)) ?_ fun r hr => (spec_ok _).2 ⟨r, rfl,
      hr.congr fun g _ t _ => by simp [G]⟩
    unfold argument.tested_loop0_loop0
    refine index_loop _ (fun i (x : Z Fps) => Flat x.val.val (k.val + 1) S.span (G i 0)) _ _ _ _ (by simp) h0 ?_ ?_
    · intro i it it' x hi e hx
      simp only [argument.tested_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (Pₘ := fun r : Z Fps => Flat r.val.val (k.val + 1) S.span (G (i.val + 1) 0)) ?_ fun r hr => (spec_ok _).2 ⟨r, rfl, hr⟩
      unfold argument.tested_loop0_loop0_loop0
      refine index_loop _ (fun t (x : Z Fps) => Flat x.val.val (k.val + 1) S.span (G i.val t)) _ _ _ _ (by simp) hx ?_ ?_
      · rintro t it it' ⟨x⟩ ht e hx
        have lx := hx.length
        rw [add_one_mul] at lx
        dsimp only at hx lx
        simp only [argument.tested_loop0_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
        step as ⟨a, ea⟩
        rw [vl] at ea
        step as ⟨b, eb⟩
        step as ⟨u, back, eu, ebk⟩
        obtain ⟨c0, d0⟩ := hx.get (g := k.val) (r := t.val) (p := b.val) (by omega) (by omega) (by omega)
        rw [← eu] at c0 d0
        step as ⟨v1, ev1⟩
        have f1 := gg.2 k.val (by omega)
        rw [← ev1] at f1
        have := f1.length
        step as ⟨w1, ew1⟩
        step as ⟨v2, ev2⟩
        have f2 := gq.2 i.val (by omega)
        rw [← ev2] at f2
        have := f2.length
        step as ⟨w2, ew2⟩
        obtain ⟨c1, d1⟩ := f1.get (i := i.val) (by omega)
        obtain ⟨c2, d2⟩ := f2.get (i := t.val) (by omega)
        rw [← ew1] at c1 d1
        rw [← ew2] at c2 d2
        step as ⟨m, c3, d3⟩
        step as ⟨s, c4, d4⟩
        refine ⟨_, rfl, ?_⟩
        simp only [ebk, alloc.vec.Vec.set_val_eq]
        refine (hx.set (g := k.val) (r := t.val) (by omega) (by omega) c4).congr fun g _ r _ => ?_
        split
        · rename_i q
          rw [q.1, q.2, d4, d0, d3, d1, d2]
          simp [G, partTest, sum_range_succ, add_assoc]
        · simp only [G]
          congr 1
          split_ifs <;> omega
      · intro it it' x e hx
        simp only [argument.tested_loop0_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hx.congr fun g _ t ht => by simp [G, vl, ht]⟩
    · intro it it' x e hx
      simp only [argument.tested_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, vn ▸ hx⟩
  · intro it it' x e hx
    simp only [argument.tested_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, vt ▸ hx⟩
theorem set_test_spec (b : glaze_proof.pcs.Batch) (gamma : Slice Fps) (hq : Rows b.polys.val Q ∧ Sized Q (S.lines + S.tests) S.span)
    (hg : Rows gamma.val γ ∧ Sized γ S.tests S.lines) : b.set_test su.shape gamma ⦃ r => ∃ t : Fps, r = { b with test := t } ∧
      Flat t.val S.tests S.span fun k => partTest S Q γ k S.lines ⦄ := by
  unfold glaze_proof.pcs.Batch.set_test glaze_proof.pcs.Batch.set_test_loop0
  have fs := h.fine.facts
  have := usize_big
  have := fs.across; have := fs.lines; have := fs.tests; have := fs.span; have := fs.positions
  have vn := h.shape.nr; have vt := h.shape.eta; have := h.shape.nc; have := h.shape.queries
  have gq := Grid.of_rows hq.1 hq.2
  have gg := Grid.of_rows hg.1 hg.2
  have := gq.1; have := gg.1
  step as ⟨len, vl⟩
  have vl : len.val = S.span := by omega
  have : su.shape.eta.val * len.val ≤ 19 * 63 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i, _⟩
  refine spec_bind (Pₘ := fun r : glaze_proof.pcs.Batch × Fps => r.1 = b ∧ Flat r.2.val S.tests S.span fun k => partTest S Q γ k S.lines) ?_
    (by rintro ⟨_, t⟩ ⟨rfl, ht⟩; exact (spec_ok _).2 ⟨t, rfl, ht⟩)
  refine index_loop _ (fun k (x : Fps) => Flat x.val k S.span fun k => partTest S Q γ k S.lines) _ _ _ _ (by simp) (Fn.of (by simp) nofun) ?_ ?_
  · rintro k it it' x hk e hx
    have lx := hx.length
    have : (k.val + 1) * S.span ≤ 19 * 63 := Nat.mul_le_mul (by omega) (by omega)
    rw [add_one_mul] at this
    simp only [glaze_proof.pcs.Batch.set_test_loop0.body, e, bind_tc_ok]
    step as ⟨j, ej⟩
    step as ⟨y, ey⟩
    have hy := gq.2 j.val (by omega)
    rw [← ey, ej, vn] at hy
    rw [fps_clone, bind_tc_ok]
    refine spec_bind (Pₘ := fun r : Fps => Fn r.val S.span (partTest S Q γ k.val S.lines)) ?_ fun r hr => ?_
    · unfold glaze_proof.pcs.Batch.set_test_loop0_loop0
      refine index_loop _ (fun i (x : Fps) => Fn x.val S.span (partTest S Q γ k.val i)) _ _ _ _ (by simp) (hy.congr fun _ _ => by simp [partTest]) ?_ ?_
      · intro i it it' x hi e hx
        simp only [glaze_proof.pcs.Batch.set_test_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨v1, ev1⟩
        have f1 := gg.2 k.val (by omega)
        rw [← ev1] at f1
        have := f1.length
        step as ⟨w1, ew1⟩
        obtain ⟨c1, d1⟩ := f1.get (i := i.val) (by omega)
        rw [← ew1] at c1 d1
        refine spec_bind (Pₘ := fun r : Fps => Fn r.val S.span (partTest S Q γ k.val (i.val + 1))) ?_ fun r hr => (spec_ok _).2 ⟨r, rfl, hr⟩
        unfold glaze_proof.pcs.Batch.set_test_loop0_loop0_loop0
        refine index_loop _ (fun t' (x : Fps) => Fn x.val S.span fun t => partTest S Q γ k.val (if t < t' then i.val + 1 else i.val) t) _ _ _ _
          (by simp) (hx.congr fun _ _ => by simp) ?_ ?_
        · rintro t it it' x ht e hx
          have lx := hx.length
          simp only [glaze_proof.pcs.Batch.set_test_loop0_loop0_loop0.body, e, bind_tc_ok]
          step as ⟨u, back, eu, ebk⟩
          obtain ⟨c0, d0⟩ := hx.get (i := t.val) (by omega)
          rw [← eu] at c0 d0
          step as ⟨v2, ev2⟩
          have f2 := gq.2 i.val (by omega)
          rw [← ev2] at f2
          have := f2.length
          step as ⟨w2, ew2⟩
          obtain ⟨c2, d2⟩ := f2.get (i := t.val) (by omega)
          rw [← ew2] at c2 d2
          step as ⟨m, c3, d3⟩
          step as ⟨s, c4, d4⟩
          refine ⟨_, rfl, ?_⟩
          simp only [ebk, alloc.vec.Vec.set_val_eq]
          refine (hx.set t.val c4 rfl).congr fun r _ => ?_
          by_cases q : r = t.val
          · rw [q, Function.update_self, d4, d0, d3, d1, d2]
            simp [partTest, sum_range_succ, add_assoc]
          · rw [Function.update_of_ne q, if_congr (show r < t.val ↔ r < t.val + 1 by omega) rfl rfl]
        · intro it it' x e hx
          simp only [glaze_proof.pcs.Batch.set_test_loop0_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, hx.congr fun t ht => by simp [vl, ht]⟩
      · intro it it' x e hx
        simp only [glaze_proof.pcs.Batch.set_test_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, vn ▸ hx⟩
    · have := hr.length
      step with extend_fps x r.deref (by simp; omega) as ⟨x1, e1⟩
      simp only [wipe_fps, bind_tc_ok, spec_ok]
      exact ⟨x1, rfl, by rw [e1, deref_val]; exact hx.push hr⟩
  · intro it it' x e hx
    simp only [glaze_proof.pcs.Batch.set_test_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, vt ▸ hx⟩
theorem planted_spec (w64 : Words64) (c : Slice U8) (hc : c.length ≤ 130) (rows : Slice Fps) (hq : Rows rows.val Q ∧ Sized Q (S.lines + S.tests) S.span) :
    let g := grown cshake S (fun i => treeLeaf cshake S (bytes c.val) i (Q.map (eval · (point i)))) 5
    let root := grown cshake S ((cut S.hash 512 ((List.range 512).flatMap g))[·]!) 9 0
    argument.planted su c rows ⦃ d cap => (Padded d root ∧ root.length = S.hash) ∧ text cap = (List.range 512).flatMap g ∧
      ((List.range 512).flatMap g).length = 512 * S.hash ⦄ := by
  intro g root
  unfold argument.planted argument.planted_loop
  have := usize_big
  have := h.fine.facts.hash
  have vd := h.p.hash
  have lg (i : ℕ) : (g i).length = S.hash := short_size ..
  step with cap_spec w64 h.fine h.p c hc rows Q hq.1 hq.2 as ⟨nodes, hn⟩
  have hn := Nodes.of (S := S) hn fun i _ => lg i
  have ln := hn.1
  step with cap_bytes_spec h.fine h.p as ⟨i, _⟩
  refine spec_bind (Pₘ := fun r : form.Params × alloc.vec.Vec U8 => r.1 = su.p ∧ text r.2 = (List.range 512).flatMap g) ?_ ?_
  · refine index_loop _ (fun k (x : alloc.vec.Vec U8) => bytes x.val = (List.range k).flatMap g) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' x hk e hx
      have hk : k.val < 512 := by simpa [ln] using hk
      have lx : x.val.length = k.val * S.hash := by rw [← (cut_flat g k.val fun i _ => lg i).1, ← hx]; simp
      have : k.val * S.hash ≤ 512 * 64 := Nat.mul_le_mul (by omega) (by omega)
      simp only [argument.planted_loop.body, e, bind_tc_ok]
      step as ⟨a, ea⟩
      step as ⟨s, es, ls⟩
      step as ⟨x1, e1⟩
      obtain ⟨p1, p2⟩ := hn.2 k.val (by omega)
      refine ⟨x1, rfl, ?_⟩
      rw [e1, bytes_append, hx, Glaze.Argument.head_of es, vd, ea, p1.cut p2, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    · intro it it' x e hx
      simp only [argument.planted_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [vec_len_val, ln] at hx; exact hx⟩
  · rintro ⟨_, cap⟩ ⟨rfl, hx⟩
    dsimp only at hx ⊢
    obtain ⟨f1, f2⟩ := cut_flat g 512 fun i _ => lg i
    step with hashers_spec h.fine h.p c (by omega) as ⟨hs, hh⟩
    step with build_spec h.fine hh nodes 9 (by omega) _ (hn.congr (g' := ((cut S.hash 512 ((List.range 512).flatMap g))[·]!))
      fun i hi => by rw [cut_get _ _ _ _ hi, f2 i hi]) as ⟨t, ht⟩
    step with root_spec' ht as ⟨d, hd, hl⟩
    exact ⟨hd, hl, hx, f1⟩

end Refine.GlazeJoined
