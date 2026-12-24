import Refine.GlazeJoined.Proof.Commit.Write
import Refine.GlazeLasting.Proof.Argue.Tossed.Commit.Open
import Refine.GlazeJoined.Proof.Writer
import Refine.GlazeLasting.Proof.Argue.Tossed.Arg.Check
/-! # The opening and what the prover writes -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (Sized)
open glaze_proof.pcs
open Fips204 (integerToBits bytesToBits)

theorem write_nodes_spec {S : Sizes} (fs : S.Facts) (nodes : Slice Digest) {n g} (hn : Nodes S nodes.val n g) (size : Usize) (hs : size.val = S.hash)
    (out : argument.Writer) (b : List Bool) (hb : Wrote out b) (hl : b.length + 512 * n < 2 ^ 33) :
    argument.write_nodes nodes size out ⦃ w => Wrote w (b ++ bytesToBits ((List.range n).flatMap g)) ⦄ := by
  unfold argument.write_nodes argument.write_nodes_loop
  have := fs.hash
  have l := hn.1
  refine index_loop _ (fun k w => Wrote w (b ++ bytesToBits ((List.range k).flatMap g)) ∧ (bytesToBits ((List.range k).flatMap g)).length ≤ 512 * k)
    _ _ _ _ (by simp) ⟨by simpa [bytesToBits] using hb, by simp [bytesToBits]⟩ ?_ ?_
  · rintro i it it' w hi e ⟨h1, h2⟩
    have hi : i.val < n := by simpa [l] using hi
    simp only [argument.write_nodes_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨s, es, ls⟩
    obtain ⟨p1, p2⟩ := hn.2 i.val (by omega)
    have x : bytes s.val = g i.val := by rw [Glaze.Argument.head_of es, hs, ea, p1.cut p2]
    step with writer_bytes w h1 s (by simp only [List.length_append]; omega) as ⟨w', hw⟩
    rw [x] at hw
    refine ⟨w', rfl, ?_⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, bytesToBits_append, ← List.append_assoc, List.length_append]
    have : (bytesToBits (g i.val)).length = 8 * S.hash := by rw [← p2]; simp [bytesToBits, integerToBits, List.length_flatMap, mul_comm]
    exact ⟨hw, by omega⟩
  · intro it it' w e h
    simp only [argument.write_nodes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [l] using h.1⟩
variable {su S pairs} (h : SetupIs su S pairs)
include h
theorem write_values_spec (v : Slice Fp) (G : ℕ → ℕ → F) (hv : Flat v.val S.points S.columns G) (out : argument.Writer) (b : List Bool)
    (hb : Wrote out b) (hl : b.length < 2 ^ 33) :
    argument.write_values su v out ⦃ w => Wrote w (b ++ bitsF ((List.range S.points).flatMap fun i => S.sent.map (G i))) ⦄ := by
  unfold argument.write_values argument.write_values_loop
  have fs := h.fine.facts
  have := usize_big
  have l := hv.length
  have : S.points * S.columns ≤ 6 * 128 := Nat.mul_le_mul fs.points.2 (fs.fit.1.trans fs.fit.2)
  let kept (k : ℕ) := ((List.range k).filter fun p => decide (p % S.columns ∈ S.sent)).map fun p => G (p / S.columns) (p % S.columns)
  refine index_loop _ (fun k w => Wrote w (b ++ bitsF (kept k))) _ _ _ _ (by simp) (by simpa [kept, bitsF] using hb) ?_ ?_
  · intro i it it' w hi e hw
    have hi : i.val < S.points * S.columns := by simpa [l] using hi
    simp only [argument.write_values_loop.body, e, bind_tc_ok]
    step with is_solved_spec h i hi as ⟨s, hs⟩
    split
    · rename_i q
      exact (spec_ok _).2 ⟨w, rfl, by simpa [kept, List.range_succ, List.filter_append, hs.1 q] using hw⟩
    · rename_i q
      have q : i.val % S.columns ∈ S.sent := by_contra fun z => q (hs.2 z)
      step as ⟨j, ej⟩
      step as ⟨x, ex, _⟩
      have hx : Fn x.val 1 fun c => G ((i.val + c) / S.columns) ((i.val + c) % S.columns) := by
        rw [ex, List.slice, ej, Nat.add_sub_cancel_left]; exact Fn.slice hv _ _ (by omega)
      have : (kept i.val).length ≤ i.val := by simpa [kept] using List.length_filter_le _ (List.range i.val)
      step with writer_fps w hw x _ hx (by simp [bitsF_length]; omega) as ⟨w', hw'⟩
      exact ⟨w', rfl, by simpa [kept, List.range_succ, List.filter_append, q, bitsF_append] using hw'⟩
  · intro it it' w e hw
    simp only [argument.write_values_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have s : (List.range S.columns).filter (fun c => decide (c ∈ S.sent)) = S.sent :=
      List.filter_congr fun c hc => by simp [Sizes.sent, List.mem_range.1 hc]
    simp only [kept, Slice.len_val, Slice.length, l] at hw
    rwa [filter_flat S.points S.columns (fun c => decide (c ∈ S.sent)), s] at hw
theorem open_spec {hs' ctx} (hh : HashersIs hs' S ctx) (b : Batch) {Q : List (List F)} (hq : Rows b.polys.val Q ∧ Q.length = S.lines + S.tests)
    (ht : b.table.val = [] ∧ b.salts.val = []) (positions : Slice Usize)
    (hp : positions.length ≤ 64 ∧ (nats positions.val).Pairwise (· < ·) ∧ ∀ p ∈ positions.val, p.val < 2 ^ 13)
    (cap : alloc.vec.Vec Digest) (e : b.tree = .Cap cap) {top} (hc : Nodes S cap.val 256 top) : b.open su.shape positions hs' ⦃ cols _ nodes =>
      Holds cols.val ((nats positions.val).flatMap fun p => (List.range S.layers).flatMap fun k => (List.range 26).map fun r =>
        eval (Q.getD (k * S.layer + r) []) (point 13 p)) ∧ Nodes S nodes.val (wanted 13 (nats positions.val)).length fun n =>
      nodeAt S (fun p => treeLeaf cshake S ctx p (Q.map (eval · (point 13 p)))) top ((wanted 13 (nats positions.val)).getD n (0, 0)) ⦄ := by
  unfold Batch.open Batch.open_loop0
  have fs := h.fine.facts
  have := usize_big
  have := fs.layer; have := fs.points; have := fs.layers; have := fs.lines
  have vm := h.shape.mu; have := h.shape.lp; have vb := h.shape.beta
  have lp : positions.val.length ≤ 64 := hp.1
  step as ⟨layer, vl⟩
  have vl : layer.val = S.layer := by omega
  have lq : positions.len.val ≤ 64 := by simpa using lp
  have m1 : positions.len.val * su.shape.beta.val ≤ 64 * 3 := Nat.mul_le_mul lq (by omega)
  step as ⟨c1, e1⟩
  have m2 : c1.val * su.shape.mu.val ≤ 192 * 26 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨c2, _⟩
  have m3 : positions.len.val * hs'.salt.val = 0 := by rw [hh.salt, Nat.mul_zero]
  step as ⟨c3, _⟩
  simp only [alloc.vec.Vec.with_capacity]
  generalize hV : (fun p => (List.range S.layers).flatMap fun k => (List.range 26).map fun r => eval (Q.getD (k * S.layer + r) []) (point 13 p)) = V
  refine spec_bind (Pₘ := fun r : Batch × Fps × alloc.vec.Vec U8 => r.1 = b ∧ Holds r.2.1.val ((nats positions.val).flatMap V)) ?_ ?_
  · refine index_loop _ (fun n (x : Fps × alloc.vec.Vec U8) => Holds x.1.val (((nats positions.val).take n).flatMap V) ∧ x.1.val.length ≤ 78 * n ∧
      x.2.val = []) _ _ _ _ (by simp) ⟨.nil, by simp, rfl⟩ ?_ ?_
    · rintro n it it' ⟨cols, salts⟩ hn e ⟨h1, h2, h3⟩
      have hn : n.val < positions.val.length := by simpa using hn
      dsimp only at *
      simp only [Batch.open_loop0.body, e, bind_tc_ok]
      step as ⟨p, ep⟩
      have small := hp.2.2 p (ep ▸ List.getElem_mem _)
      step with values_at_spec h b hq ht.1 p small as ⟨v, hv⟩
      have lv := hv.length
      generalize hO : ((nats positions.val).take n.val).flatMap V = O at h1
      let part (k : ℕ) := (List.range k).flatMap fun k => (List.range 26).map fun r => eval (Q.getD (k * S.layer + r) []) (point 13 p.val)
      refine spec_bind (Pₘ := fun x : Fps => Holds x.val (O ++ part S.layers) ∧ x.val.length ≤ cols.val.length + 78) ?_ fun x hx => ?_
      · unfold Batch.open_loop0_loop0
        refine index_loop _ (fun k (x : Fps) => Holds x.val (O ++ part k) ∧ x.val.length = cols.val.length + 26 * k) _ _ _ _ (by simp)
          ⟨by simpa [part] using h1, rfl⟩ ?_ ?_
        · rintro k it it' x hk e ⟨a1, a2⟩
          have up : k.val * S.layer + S.layer ≤ S.layers * S.layer := by rw [← add_one_mul]; exact Nat.mul_le_mul_right _ (by omega)
          simp only [Batch.open_loop0_loop0.body, e, bind_tc_ok]
          refine spec_bind (Pₘ := fun y : Fps => Holds y.val (O ++ part (k.val + 1)) ∧ y.val.length = cols.val.length + 26 * (k.val + 1)) ?_
            fun y hy => (spec_ok _).2 ⟨y, rfl, hy⟩
          unfold Batch.open_loop0_loop0_loop0
          refine index_loop _ (fun r (y : Fps) => Holds y.val (O ++ part k.val ++ (List.range r).map fun r =>
            eval (Q.getD (k.val * S.layer + r) []) (point 13 p.val)) ∧ y.val.length = x.val.length + r) _ _ _ _ (by simp) ⟨by simpa using a1, rfl⟩ ?_ ?_
          · rintro r it it' y hr e ⟨b1, b2⟩
            simp only [Batch.open_loop0_loop0_loop0.body, e, bind_tc_ok]
            step as ⟨i, ei⟩
            rw [vl] at ei
            step as ⟨i1, e1⟩
            step as ⟨f, ef⟩
            step as ⟨y', ey⟩
            obtain ⟨c, d⟩ := hv.get (i := i1.val) (by omega)
            exact ⟨y', rfl, by rw [ey, List.range_succ, List.map_append, ← List.append_assoc]; exact b1.push (ef ▸ c) (by rw [ef, d, e1, ei]),
              by simp [ey, b2]; omega⟩
          · rintro it it' y e ⟨b1, b2⟩
            simp only [Batch.open_loop0_loop0_loop0.body, e, bind_tc_ok]
            rw [vm] at b1 b2
            exact (spec_ok _).2 ⟨_, rfl, by simpa only [part, List.range_succ (n := k.val), List.flatMap_append, List.flatMap_singleton,
              List.append_assoc] using b1, by omega⟩
        · rintro it it' x e ⟨a1, a2⟩
          simp only [Batch.open_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, vb ▸ a1, by omega⟩
      simp only [wipe_fps, bind_tc_ok]
      refine no_salt b.salts ht.2 p hs'.salt (by omega) hh.salt _ _ fun s hs => ?_
      step as ⟨s1, e1⟩
      refine ⟨(x, s1), rfl, ?_, by dsimp only; omega, by simp [e1, h3, hs]⟩
      rw [List.take_succ_eq_append_getElem (by simpa using hn), List.flatMap_append, hO, List.flatMap_singleton, ← hV]
      simpa only [nats, List.getElem_map, ← ep] using hx.1
    · rintro it it' ⟨cols, salts⟩ e ⟨h1, -⟩
      simp only [Batch.open_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp)] at h1⟩
  · rintro ⟨b1, cols, salts⟩ ⟨e1, hcols⟩
    dsimp only at e1 hcols ⊢
    subst b1
    simp only [uncurry, e]
    step with under_cap_spec h hh b hq ht positions hp cap.deref (by simpa using hc) as ⟨nodes, hn⟩
    exact ⟨hcols, hn⟩

end Refine.GlazeLasting.Argue.Tossed
